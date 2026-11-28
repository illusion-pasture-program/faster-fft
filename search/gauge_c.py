"""Local search over COMPLEX scale factors of conjugate-pair split radix.

Every stored complex value v carries a free nonzero complex factor gamma_v
(true value = stored * gamma_v). Johnson-Frigo use real positive factors;
Sergeev (2017) uses mostly unit-modulus ones (phases). Here both are free.

Cost of multiplying a complex value by a constant c (real operations):
    c in {+-1, +-i}                 0
    c real or purely imaginary      2
    |Re c| = |Im c|                 2 adds (+2 mults unless |Re c| = 1)
    |Re c| = 1 or |Im c| = 1        4
    otherwise                       6
Additions are the same for every choice, so only these costs are minimised.

Start: Johnson-Frigo's factors (reproduces their count). Every result is
rebuilt as an explicit circuit, counted, and checked against numpy.

usage: python gauge_c.py N [seconds] [seed] [out.json]
"""
import cmath
import json
import math
import random
import sys
import time

import fftgen
from fftgen import Builder, omega, s as jf_s

TOL = 1e-9


def near(x, y):
    return abs(x - y) < TOL * max(1.0, abs(x), abs(y))


def cclass(c):
    re, im = abs(c.real), abs(c.imag)
    z_re, z_im = re < TOL * max(1.0, im), im < TOL * max(1.0, re)
    if z_re or z_im:
        return 0 if near(re + im, 1.0) else 2
    if near(re, im):
        return 2 if near(re, 1.0) else 4
    if near(re, 1.0) or near(im, 1.0):
        return 4
    return 6


class Net:
    def __init__(self):
        self.gam = []          # complex gauge per variable
        self.fixed = []
        self.terms = []        # (x, y, K): cost cclass(K * gam[x] / gam[y])

    def var(self, fixed=False):
        self.gam.append(1 + 0j)
        self.fixed.append(fixed)
        return len(self.gam) - 1

    def term(self, x, y, K=1 + 0j, w=1):
        self.terms.append((x, y, K, w))


class Node:
    def __init__(self, net, n, root=False):
        self.n = n
        if n == 1:
            self.G = [net.var(True)]
            return
        self.G = [net.var(root) for _ in range(n)]
        if n == 2:
            self.one = net.var(True)
            self.e = net.var()
            net.term(self.one, self.e, w=2)        # both inputs
            net.term(self.e, self.G[0])
            net.term(self.e, self.G[1])
            return
        q = n // 4
        self.u = Node(net, n // 2)
        self.z = Node(net, q)
        self.zp = Node(net, q)
        self.ga, self.e02, self.e13 = [], [], []
        for k in range(q):
            ga = net.var()
            self.ga.append(ga)
            net.term(self.z.G[k], ga, omega(n, k))
            net.term(self.zp.G[k], ga, omega(n, -k))
            e0, e1 = net.var(), net.var()
            self.e02.append(e0)
            self.e13.append(e1)
            net.term(self.u.G[k], e0)
            net.term(ga, e0)
            net.term(e0, self.G[k])
            net.term(e0, self.G[k + 2 * q])
            net.term(self.u.G[k + q], e1)
            net.term(ga, e1)
            net.term(e1, self.G[k + q])
            net.term(e1, self.G[k + 3 * q])


def jf_init(node, kind, gam):
    n = node.n
    def og(k):
        return {'N': 1.0, 'S': jf_s(n, k), 'S2': jf_s(2 * n, k), 'S4': jf_s(4 * n, k)}[kind]
    if n == 1:
        return
    for k in range(n):
        gam[node.G[k]] = complex(og(k))
    if n == 2:
        gam[node.e] = 1 + 0j
        return
    q = n // 4
    for k in range(q):
        if kind == 'N':
            e0 = e1 = 1.0
        elif kind == 'S2':
            e0, e1 = jf_s(2 * n, k), jf_s(2 * n, k + q)
        else:
            e0 = e1 = jf_s(n, k)
        # a = t z computed in tangent form at scale s_{n,k}, except kind N (direct)
        gam[node.ga[k]] = complex(1.0 if kind == 'N' else jf_s(n, k))
        gam[node.e02[k]] = complex(e0)
        gam[node.e13[k]] = complex(e1)
    jf_init(node.u, {'N': 'N', 'S': 'S2', 'S2': 'S4', 'S4': 'S2'}[kind], gam)
    jf_init(node.z, 'S', gam)
    jf_init(node.zp, 'S', gam)


def emit(B, node, x, gam):
    n = node.n
    if n == 1:
        return [x[0]]
    G = [gam[i] for i in node.G]
    if n == 2:
        e = gam[node.e]
        a, b = B.cmul(1 / e, x[0]), B.cmul(1 / e, x[1])
        return [B.cmul(e / G[0], B.cadd(a, b)), B.cmul(e / G[1], B.csub(a, b))]
    q = n // 4
    ev, z1, z3 = fftgen.split3(x, n)
    u = emit(B, node.u, ev, gam)
    z = emit(B, node.z, z1, gam)
    zp = emit(B, node.zp, z3, gam)
    y = [None] * n
    for k in range(q):
        ga = gam[node.ga[k]]
        a = B.cmul(omega(n, k) * gam[node.z.G[k]] / ga, z[k])
        b = B.cmul(omega(n, -k) * gam[node.zp.G[k]] / ga, zp[k])
        p = B.cadd(a, b)
        im = B.muli(B.csub(a, b))
        e = gam[node.e02[k]]
        uu, pp = B.cmul(gam[node.u.G[k]] / e, u[k]), B.cmul(ga / e, p)
        y[k] = B.cmul(e / G[k], B.cadd(uu, pp))
        y[k + 2 * q] = B.cmul(e / G[k + 2 * q], B.csub(uu, pp))
        e = gam[node.e13[k]]
        uu, mm = B.cmul(gam[node.u.G[k + q]] / e, u[k + q]), B.cmul(ga / e, im)
        y[k + q] = B.cmul(e / G[k + q], B.csub(uu, mm))
        y[k + 3 * q] = B.cmul(e / G[k + 3 * q], B.cadd(uu, mm))
    return y


def build_and_check(root, N, gam):
    B = Builder(2 * N)
    x = [((2 * i, 1), (2 * i + 1, 1)) for i in range(N)]
    old = fftgen.EPS
    fftgen.EPS = 1e-8
    y = emit(B, root, x, gam)
    err = fftgen.check(B, y, N)
    fftgen.EPS = old
    return B, err


UNITS = (1, 1j, -1, -1j)
DIAG = tuple(cmath.exp(1j * math.pi * (2 * j + 1) / 4) * math.sqrt(2) for j in range(4))


def targets(c, rnd):
    """cheap values the constant c could be moved to"""
    kind = rnd.random()
    if kind < 0.3:
        return rnd.choice(UNITS)
    if kind < 0.4:
        return rnd.choice(DIAG)
    if kind < 0.75:
        # keep the phase, change the modulus: tangent form or unit modulus
        opts = [c / abs(c)]
        if abs(c.real) > TOL:
            opts.append(c / abs(c.real))
        if abs(c.imag) > TOL:
            opts.append(c / abs(c.imag))
        return rnd.choice(opts)
    # keep the modulus, snap the phase to a multiple of pi/4
    ph = round(cmath.phase(c) / (math.pi / 4)) + rnd.choice((0, 0, 1, -1))
    return abs(c) * cmath.exp(1j * ph * math.pi / 4)


def main():
    N = int(sys.argv[1])
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    out = sys.argv[4] if len(sys.argv) > 4 else None
    sys.setrecursionlimit(100000)
    rnd = random.Random(seed)
    from opcount import jf
    net = Net()
    root = Node(net, N, root=True)
    gam = net.gam
    if 'sr' not in sys.argv:
        jf_init(root, 'N', gam)
    terms = net.terms
    nv = len(gam)
    inc = [[] for _ in range(nv)]
    for ti, (x, y, K, w) in enumerate(terms):
        inc[x].append(ti)
        inc[y].append(ti)
    free = [v for v in range(nv) if not net.fixed[v]]

    def tcost(ti):
        x, y, K, w = terms[ti]
        return w * cclass(K * gam[x] / gam[y])

    cost = sum(tcost(ti) for ti in range(len(terms)))
    B, err = build_and_check(root, N, gam)
    base_adds = B.cost - cost
    print(f"N={N}: {nv} factors, {len(terms)} terms")
    print(f"JF start: model={cost}  circuit total={B.cost} (adds {B.adds}, muls {B.muls}) "
          f"err={err:.1e}  JF formula {jf(N)}", flush=True)
    best, bestg = cost, list(gam)
    t0 = time.time()
    it = 0
    T0, T1 = 2.0, 0.08
    last_report = t0
    while True:
        now = time.time()
        el = now - t0
        if el > secs:
            break
        if now - last_report > 60:
            last_report = now
            print(f"  t={el:.0f}s cur={cost} best={best} (total {best + base_adds})", flush=True)
        T = T0 * (T1 / T0) ** (el / secs)
        for _ in range(1000):
            it += 1
            v = rnd.choice(free)
            ti = rnd.choice(inc[v])
            x, y, K, w = terms[ti]
            c = K * gam[x] / gam[y]
            ct = targets(c, rnd)
            # c scales with gam[x] and inversely with gam[y]
            delta = (ct / c) if v == x else (c / ct)
            if abs(delta - 1) < TOL:
                continue
            if rnd.random() < 0.5:
                cluster = [v]
            else:
                limit = rnd.choice((3, 8, 30, 200, 5000))
                seen = {v}
                stack = [v]
                ok = True
                while stack and ok:
                    a = stack.pop()
                    for tj in inc[a]:
                        if tj == ti or tcost(tj) != 0:
                            continue
                        xx, yy, _, _ = terms[tj]
                        o = yy if xx == a else xx
                        if o in seen:
                            continue
                        if net.fixed[o] or len(seen) >= limit:
                            ok = False
                            break
                        seen.add(o)
                        stack.append(o)
                if not ok:
                    continue
                cluster = list(seen)
            touched = set()
            for a in cluster:
                touched.update(inc[a])
            before = sum(tcost(tj) for tj in touched)
            for a in cluster:
                gam[a] *= delta
            after = sum(tcost(tj) for tj in touched)
            d = after - before
            if d <= 0 or rnd.random() < math.exp(-d / T):
                cost += d
                if cost < best:
                    best, bestg = cost, list(gam)
            else:
                for a in cluster:
                    gam[a] /= delta
    B, err = build_and_check(root, N, bestg)
    print(f"after {it} moves: model={best}  circuit total={B.cost} (adds {B.adds}, muls {B.muls}) "
          f"err={err:.1e}   JF={jf(N)}  diff={B.cost - jf(N)}", flush=True)
    if out and err < 1e-9:
        with open(out, "w") as fh:
            json.dump(dict(N=N, total=B.cost, adds=B.adds, muls=B.muls,
                           gam=[[g.real, g.imag] for g in bestg]), fh)


if __name__ == "__main__":
    main()
