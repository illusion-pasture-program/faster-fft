"""Scale-factor optimisation on the REAL rotation network of split radix.

Rewrites conjugate-pair split radix as (Alman-Rao form)
    P = FFT(x[4m+1] + x[4m-1]),  M = FFT(x[4m+1] - x[4m-1]),  u = FFT(x[2m])
    R1 = c Pr + s Mi   R2 = s Pr - c Mi      (c, s = cos, sin of 2 pi k / n)
    I1 = c Pi - s Mr   I2 = s Pi + c Mr
    y[k]      = u[k]   + (R1 + i I1)     y[k+n/2]  = u[k]   - (R1 + i I1)
    y[k+n/4]  = u[k+q] - (R2 + i I2)     y[k+3n/4] = u[k+q] + (R2 + i I2)
so the whole transform is +- butterflies and plane rotations on real numbers.

Every stored REAL value gets its own free log-scale (real and imaginary parts
separately, P and M sub-transforms separately). A MILP chooses all scales to
minimise real multiplications. The result is rebuilt as an explicit circuit,
counted and checked numerically; the MILP itself is not trusted.

usage: python gauge_real.py N [time_limit_seconds]
"""
import math
import sys
import time

import numpy as np

import fftgen
from fftgen import Builder
from gauge_milp import Model, L


class Node:
    def __init__(self, mdl, n, weight, root=False):
        self.n, self.w = n, weight
        self.const = 0
        mk = (lambda: mdl.cont(0, 0)) if (root or n == 1) else (lambda: mdl.cont())
        self.G = [(mk(), mk()) for _ in range(n)]          # (re, im) gauges
        if n == 1:
            return
        if n == 2:
            self.zero = mdl.cont(0, 0)
            self.e = []
            for comp in (0, 1):
                e = mdl.cont()
                self.e.append(e)
                mdl.neq(e, self.zero, 2 * weight)
                mdl.neq(self.G[0][comp], e, weight)
                mdl.neq(self.G[1][comp], e, weight)
            return
        q = n // 4
        self.u = Node(mdl, n // 2, weight)
        self.P = Node(mdl, q, weight)
        self.M = Node(mdl, q, weight)
        self.rot = []       # per k: gauges of (R1, R2, I1, I2)
        self.es = []        # per k: e for the four butterfly pairs
        for k in range(q):
            th = 2 * math.pi * k / n
            c, s = math.cos(th), math.sin(th)
            gR1, gR2, gI1, gI2 = (mdl.cont() for _ in range(4))
            self.rot.append((gR1, gR2, gI1, gI2))
            # (alpha, beta) -> (c a + s b, s a - c b) on (Pr, Mi); and on (Pi, Mr)
            for (a, b, o1, o2) in ((self.P.G[k][0], self.M.G[k][1], gR1, gR2),
                                   (self.P.G[k][1], self.M.G[k][0], gI1, gI2)):
                if k == 0:
                    # o1 = alpha, o2 = -+ beta : pure rescales
                    mdl.neq(a, o1, weight)
                    mdl.neq(b, o2, weight)
                    continue
                for (o, ca, cb) in ((o1, c, s), (o2, s, c)):
                    # o*e^{g} = ca e^{a} alpha + cb e^{b} beta
                    if hasattr(mdl, 'rot_term'):
                        mdl.rot_term(o, a, b, math.log(ca), math.log(cb), weight)
                    ka = mdl.binary(); kb = mdl.binary(); rho = mdl.binary()
                    mdl.eq_if(ka, o, a, math.log(ca))            # ca e^{a-g} = 1
                    mdl.eq_if(kb, o, b, math.log(cb))            # cb e^{b-g} = 1
                    mdl.eq_if(rho, b, a, math.log(ca / cb))      # equal magnitudes
                    any_ = mdl.binary(-weight)
                    all_ = mdl.binary(-weight)
                    mdl.row({any_: 1, ka: -1, kb: -1, rho: -1}, -np.inf, 0)
                    mdl.row({all_: 1, ka: -1}, -np.inf, 0)
                    mdl.row({all_: 1, kb: -1}, -np.inf, 0)
                    self.const += 2 * weight
            es = []
            for (ui, comp, g, outs) in ((k, 0, gR1, (k, k + 2 * q)), (k, 1, gI1, (k, k + 2 * q)),
                                        (k + q, 0, gR2, (k + q, k + 3 * q)),
                                        (k + q, 1, gI2, (k + q, k + 3 * q))):
                e = mdl.cont()
                es.append(e)
                mdl.neq(self.u.G[ui][comp], e, weight)
                mdl.neq(g, e, weight)
                for o in outs:
                    mdl.neq(self.G[o][comp], e, weight)
            self.es.append(es)

    def consts(self):
        if self.n <= 2:
            return 0
        return self.const + self.u.consts() + self.P.consts() + self.M.consts()


def sc(B, g_from, g_to, v):
    return B.mul(math.exp(g_from - g_to), v)


def lincomb(B, x, a, y, b):
    """x*a + y*b with the fewest multiplications"""
    ux, uy = abs(abs(x) - 1) < fftgen.EPS, abs(abs(y) - 1) < fftgen.EPS
    if ux or uy or abs(abs(x) - abs(y)) > fftgen.EPS * max(1, abs(x)):
        return B.add(B.mul(x, a), B.mul(y, b))
    sx = 1 if x > 0 else -1
    sy = 1 if y > 0 else -1
    return B.mul(abs(x), B.add((a[0], a[1] * sx), (b[0], b[1] * sy)))


def emit(B, node, x, sol):
    n = node.n
    G = [(sol[r], sol[i]) for r, i in node.G]
    if n == 1:
        return [x[0]]
    if n == 2:
        out = [[None, None], [None, None]]
        for comp in (0, 1):
            e = sol[node.e[comp]]
            a, b = sc(B, 0.0, e, x[0][comp]), sc(B, 0.0, e, x[1][comp])
            out[0][comp] = sc(B, e, G[0][comp], B.add(a, b))
            out[1][comp] = sc(B, e, G[1][comp], B.sub(a, b))
        return [tuple(out[0]), tuple(out[1])]
    q = n // 4
    ev, z1, z3 = fftgen.split3(x, n)
    u = emit(B, node.u, ev, sol)
    P = emit(B, node.P, [B.cadd(a, b) for a, b in zip(z1, z3)], sol)
    Mv = emit(B, node.M, [B.csub(a, b) for a, b in zip(z1, z3)], sol)
    Gu = [(sol[r], sol[i]) for r, i in node.u.G]
    GP = [(sol[r], sol[i]) for r, i in node.P.G]
    GM = [(sol[r], sol[i]) for r, i in node.M.G]
    y = [[None, None] for _ in range(n)]
    for k in range(q):
        th = 2 * math.pi * k / n
        c, s = math.cos(th), math.sin(th)
        gR1, gR2, gI1, gI2 = (sol[i] for i in node.rot[k])
        Pr, Pi = P[k]
        Mr, Mi = Mv[k]
        aPr, aPi = GP[k]
        aMr, aMi = GM[k]
        if k == 0:
            R1 = sc(B, aPr, gR1, Pr)
            R2 = B.neg(sc(B, aMi, gR2, Mi))
            I1 = sc(B, aPi, gI1, Pi)
            I2 = sc(B, aMr, gI2, Mr)
        else:
            R1 = lincomb(B, c * math.exp(aPr - gR1), Pr, s * math.exp(aMi - gR1), Mi)
            R2 = lincomb(B, s * math.exp(aPr - gR2), Pr, -c * math.exp(aMi - gR2), Mi)
            I1 = lincomb(B, c * math.exp(aPi - gI1), Pi, -s * math.exp(aMr - gI1), Mr)
            I2 = lincomb(B, s * math.exp(aPi - gI2), Pi, c * math.exp(aMr - gI2), Mr)
        e = [sol[i] for i in node.es[k]]
        # (ui, comp, value, gauge, e, sign for first output)
        for (ui, comp, val, g, ee, first_plus, o_first, o_second) in (
                (k, 0, R1, gR1, e[0], True, k, k + 2 * q),
                (k, 1, I1, gI1, e[1], True, k, k + 2 * q),
                (k + q, 0, R2, gR2, e[2], False, k + q, k + 3 * q),
                (k + q, 1, I2, gI2, e[3], False, k + q, k + 3 * q)):
            uu = sc(B, Gu[ui][comp], ee, u[ui][comp])
            vv = sc(B, g, ee, val)
            plus, minus = B.add(uu, vv), B.sub(uu, vv)
            a, b = (plus, minus) if first_plus else (minus, plus)
            y[o_first][comp] = sc(B, ee, G[o_first][comp], a)
            y[o_second][comp] = sc(B, ee, G[o_second][comp], b)
    return [tuple(v) for v in y]


def main():
    N = int(sys.argv[1])
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 120
    sys.setrecursionlimit(10000)
    from opcount import jf
    mdl = Model()
    root = Node(mdl, N, 1, root=True)
    print(f"N={N}: {len(mdl.lb)} vars ({sum(mdl.integ)} binary), {len(mdl.rows)} rows", flush=True)
    t0 = time.time()
    res = mdl.solve(tl)
    print(f"status={res.status} ({res.message}) t={time.time()-t0:.1f}s", flush=True)
    if res.x is None:
        return
    print(f"MILP multiplications: {res.fun + root.consts():.1f}")
    B = Builder(2 * N)
    x = [((2 * i, 1), (2 * i + 1, 1)) for i in range(N)]
    fftgen.EPS = 1e-7
    sol = np.where(np.abs(res.x) < 1e-6, 0.0, res.x)
    y = emit(B, root, x, sol)
    err = fftgen.check(B, y, N)
    print(f"explicit circuit: adds={B.adds} muls={B.muls} total={B.cost}  err={err:.1e}")
    print(f"Johnson-Frigo: {jf(N)}   split radix: {4*N*(N.bit_length()-1) - 6*N + 8}")


if __name__ == "__main__":
    main()
