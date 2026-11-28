"""Local search (simulated annealing) over the real-level scale factors of
gauge_real.py, started from Johnson-Frigo's scale factors.

Same model as gauge_real.py, but instead of a MILP it walks over assignments
of log-scales, so it scales to N in the hundreds or thousands. Every result
is rebuilt as an explicit circuit, counted and checked against numpy.

usage: python gauge_ls.py N [seconds] [seed]
"""
import math
import random
import sys
import time

import numpy as np

import fftgen
import gauge_real
from fftgen import Builder, s as jf_s

TOL = 1e-9


class Rec:
    """Stands in for the MILP model: records variables and cost terms."""
    def __init__(self):
        self.nv = 0
        self.fixed = []
        self.terms = []        # ('neq', x, y, w) | ('rot', o, a, b, lca, lcb, w)

    def cont(self, lo=None, hi=None):
        self.nv += 1
        self.fixed.append(lo == 0 and hi == 0)
        return self.nv - 1

    def binary(self, cost=0.0):
        return -1

    def neq(self, x, y, cost):
        self.terms.append(('neq', x, y, cost))

    def rot_term(self, o, a, b, lca, lcb, w):
        self.terms.append(('rot', o, a, b, lca, lcb, w))

    def eq_if(self, *a):
        pass

    def row(self, *a):
        pass


def eq(a, b):
    return abs(a - b) < TOL


def term_cost(t, g):
    if t[0] == 'neq':
        return 0 if eq(g[t[1]], g[t[2]]) else t[3]
    _, o, a, b, lca, lcb, w = t
    ka = eq(g[o] - g[a], lca)
    kb = eq(g[o] - g[b], lcb)
    rho = eq(g[b] - g[a], lca - lcb)
    return w * (2 - (1 if (ka or kb or rho) else 0) - (1 if (ka and kb) else 0))


def term_vars(t):
    return (t[1], t[2]) if t[0] == 'neq' else (t[1], t[2], t[3])


def sat_edges(t, g):
    """pairs of variables currently tied by a satisfied equality of this term"""
    if t[0] == 'neq':
        return [(t[1], t[2])] if eq(g[t[1]], g[t[2]]) else []
    _, o, a, b, lca, lcb, w = t
    out = []
    if eq(g[o] - g[a], lca):
        out.append((o, a))
    if eq(g[o] - g[b], lcb):
        out.append((o, b))
    if eq(g[b] - g[a], lca - lcb):
        out.append((a, b))
    return out


def candidates(t, v, g):
    """values of g[v] that satisfy one equality of term t"""
    if t[0] == 'neq':
        other = t[2] if v == t[1] else t[1]
        return [g[other]]
    _, o, a, b, lca, lcb, w = t
    if v == o:
        return [g[a] + lca, g[b] + lcb]
    if v == a:
        return [g[o] - lca, g[b] - (lca - lcb)]
    return [g[o] - lcb, g[a] + (lca - lcb)]


def jf_init(node, kind, g):
    """Fill g with Johnson-Frigo's scale factors. kind in 'N','S','S2','S4'."""
    n = node.n
    ls = lambda N, k: math.log(jf_s(N, k))
    def out_gauge(k):
        return {'N': 0.0, 'S': ls(n, k), 'S2': ls(2 * n, k), 'S4': ls(4 * n, k)}[kind]
    for k in range(n):
        for comp in (0, 1):
            g[node.G[k][comp]] = out_gauge(k) if n > 1 else 0.0
    if n == 1:
        return
    if n == 2:
        for comp in (0, 1):
            g[node.e[comp]] = 0.0
        return
    q = n // 4
    for k in range(q):
        # scale at which the butterflies are done
        if kind == 'N':
            e02 = e13 = 0.0
        elif kind == 'S':
            e02 = e13 = ls(n, k)
        elif kind == 'S2':
            e02, e13 = ls(2 * n, k), ls(2 * n, k + q)
        else:
            e02 = e13 = ls(n, k)
        gR1, gR2, gI1, gI2 = node.rot[k]
        g[gR1] = g[gI1] = e02
        g[gR2] = g[gI2] = e13
        e = node.es[k]
        g[e[0]] = g[e[1]] = e02
        g[e[2]] = g[e[3]] = e13
    child = {'N': 'N', 'S': 'S2', 'S2': 'S4', 'S4': 'S2'}[kind]
    jf_init(node.u, child, g)
    jf_init(node.P, 'S', g)
    jf_init(node.M, 'S', g)


def build_and_check(root, N, g):
    B = Builder(2 * N)
    x = [((2 * i, 1), (2 * i + 1, 1)) for i in range(N)]
    old = fftgen.EPS
    fftgen.EPS = 1e-8
    y = gauge_real.emit(B, root, x, g)
    err = fftgen.check(B, y, N)
    fftgen.EPS = old
    return B, err


def main():
    N = int(sys.argv[1])
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    sys.setrecursionlimit(100000)
    rnd = random.Random(seed)
    from opcount import jf
    rec = Rec()
    root = gauge_real.Node(rec, N, 1, root=True)
    g = [0.0] * rec.nv
    jf_init(root, 'N', g)
    terms = rec.terms
    inc = [[] for _ in range(rec.nv)]
    for ti, t in enumerate(terms):
        for v in set(term_vars(t)):
            inc[v].append(ti)
    free = [v for v in range(rec.nv) if not rec.fixed[v] and inc[v]]
    cost = sum(term_cost(t, g) for t in terms)
    B, err = build_and_check(root, N, g)
    print(f"N={N}: {rec.nv} scales, {len(terms)} terms")
    print(f"JF start: model mults={cost}  circuit adds={B.adds} muls={B.muls} total={B.cost} "
          f"err={err:.1e}  (JF formula {jf(N)})", flush=True)
    best, bestg = cost, list(g)
    t0 = time.time()
    it = 0
    T0, T1 = 1.5, 0.05
    while True:
        el = time.time() - t0
        if el > secs:
            break
        T = T0 * (T1 / T0) ** (el / secs)
        for _ in range(2000):
            it += 1
            v = rnd.choice(free)
            t = terms[rnd.choice(inc[v])]
            cands = candidates(t, v, g)
            target = rnd.choice(cands)
            delta = target - g[v]
            if abs(delta) < TOL:
                continue
            if rnd.random() < 0.5:
                cluster = [v]
            else:
                # shift the whole cluster tied to v by satisfied equalities
                seen = {v}
                stack = [v]
                ok = True
                limit = rnd.choice((4, 16, 64, 256, 4096))
                while stack and ok:
                    a = stack.pop()
                    for ti in inc[a]:
                        for (p, r) in sat_edges(terms[ti], g):
                            o = r if p == a else (p if r == a else None)
                            if o is None or o in seen:
                                continue
                            if rec.fixed[o] or len(seen) >= limit:
                                ok = False
                                break
                            seen.add(o)
                            stack.append(o)
                        if not ok:
                            break
                if not ok:
                    continue
                cluster = list(seen)
            touched = set()
            for a in cluster:
                touched.update(inc[a])
            before = sum(term_cost(terms[ti], g) for ti in touched)
            for a in cluster:
                g[a] += delta
            after = sum(term_cost(terms[ti], g) for ti in touched)
            d = after - before
            if d <= 0 or rnd.random() < math.exp(-d / T):
                cost += d
                if cost < best:
                    best, bestg = cost, list(g)
            else:
                for a in cluster:
                    g[a] -= delta
    B, err = build_and_check(root, N, bestg)
    print(f"after {it} moves: model mults={best}  circuit adds={B.adds} muls={B.muls} "
          f"total={B.cost} err={err:.1e}   JF={jf(N)}  diff={B.cost - jf(N)}", flush=True)


if __name__ == "__main__":
    main()
