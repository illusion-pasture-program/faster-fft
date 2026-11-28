"""Exact optimisation of the scale factors ("gauge") of conjugate-pair split radix.

Johnson-Frigo's 2007 algorithm is split radix where every sub-transform output
X_k is stored divided by a cleverly chosen real factor, so that many twiddle
multiplications get a part equal to +-1. Here every stored value gets its own
free log-scale g, and a MILP picks all of them to minimise the number of real
multiplications. Additions are the same for every choice.

Symmetric restriction: the two quarter-size sub-transforms (z, z') of a node
use the same scales. Otherwise every call node is independent.

The MILP is not trusted: the solution is turned back into an explicit circuit
(fftgen.Builder), which is counted and checked numerically against numpy.

usage: python gauge_milp.py N [time_limit_seconds]
"""
import math
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

import fftgen
from fftgen import Builder, omega

L = 40.0          # bound on |log-scale|
M = 2 * L


class Model:
    def __init__(self):
        self.lb, self.ub, self.integ, self.obj = [], [], [], []
        self.rows = []          # (coeffs dict, lo, hi)

    def cont(self, lo=-L, hi=L):
        self.lb.append(lo); self.ub.append(hi); self.integ.append(0); self.obj.append(0.0)
        return len(self.lb) - 1

    def binary(self, cost=0.0):
        self.lb.append(0); self.ub.append(1); self.integ.append(1); self.obj.append(cost)
        return len(self.lb) - 1

    def row(self, coeffs, lo, hi):
        self.rows.append((coeffs, lo, hi))

    def neq(self, x, y, cost):
        """binary d with cost; d = 0 forces x == y"""
        d = self.binary(cost)
        self.row({x: 1, y: -1, d: -M}, -np.inf, 0)
        self.row({y: 1, x: -1, d: -M}, -np.inf, 0)
        return d

    def eq_if(self, b, x, y, off):
        """b = 1 forces x - y == off"""
        self.row({x: 1, y: -1, b: M}, -np.inf, off + M)
        self.row({x: -1, y: 1, b: M}, -np.inf, -off + M)

    def solve(self, time_limit):
        n = len(self.lb)
        A = lil_matrix((len(self.rows), n))
        lo = np.empty(len(self.rows)); hi = np.empty(len(self.rows))
        for r, (c, l, h) in enumerate(self.rows):
            for k, v in c.items():
                A[r, k] += v
            lo[r], hi[r] = l, h
        res = milp(c=np.array(self.obj), constraints=LinearConstraint(A.tocsr(), lo, hi),
                   integrality=np.array(self.integ), bounds=Bounds(self.lb, self.ub),
                   options=dict(time_limit=time_limit, disp=False, mip_rel_gap=0))
        return res


class Node:
    def __init__(self, mdl, n, weight, root=False):
        self.n = n
        self.w = weight
        if n == 1:
            self.G = [mdl.cont(0, 0)]
            return
        self.G = [mdl.cont(0, 0) if root else mdl.cont() for _ in range(n)]
        if n == 2:
            self.zero = mdl.cont(0, 0)
            self.e = mdl.cont()
            mdl.neq(self.e, self.zero, 4 * weight)
            mdl.neq(self.G[0], self.e, 2 * weight)
            mdl.neq(self.G[1], self.e, 2 * weight)
            return
        q = n // 4
        self.u = Node(mdl, n // 2, weight)
        self.z = Node(mdl, q, 2 * weight)
        self.gp, self.e02, self.e13 = [], [], []
        for k in range(q):
            gp = mdl.cont()
            self.gp.append(gp)
            th = 2 * math.pi * k / n
            # two multiplications (z and z'), symmetric
            if k == 0:
                tc = mdl.binary(-4 * 2 * weight / 2)     # 4 real mults total if scaled, else 0
                mdl.eq_if(tc, gp, self.z.G[k], 0.0)
                self.const = getattr(self, 'const', 0) + 4 * weight
            elif 8 * k == n:
                tc = mdl.binary(-4 * weight)             # 4 mults total unless lambda = sqrt 2
                mdl.eq_if(tc, gp, self.z.G[k], math.log(math.cos(th)))
                self.const = getattr(self, 'const', 0) + 4 * weight
            else:
                tc = mdl.binary(-4 * weight)             # 8 generic, 4 in tangent form
                ts = mdl.binary(-4 * weight)
                mdl.eq_if(tc, gp, self.z.G[k], math.log(math.cos(th)))
                mdl.eq_if(ts, gp, self.z.G[k], math.log(math.sin(th)))
                mdl.row({tc: 1, ts: 1}, 0, 1)
                self.const = getattr(self, 'const', 0) + 8 * weight
            for (ui, outs, store) in ((k, (k, k + 2 * q), self.e02), (k + q, (k + q, k + 3 * q), self.e13)):
                e = mdl.cont()
                store.append(e)
                mdl.neq(self.u.G[ui], e, 2 * weight)
                mdl.neq(gp, e, 2 * weight)
                for o in outs:
                    mdl.neq(self.G[o], e, 2 * weight)

    def consts(self):
        if self.n <= 2:
            return 0
        return getattr(self, 'const', 0) + self.u.consts() + self.z.consts()


def sc(B, g_from, g_to, v):
    """value stored at log-scale g_from (true = stored * exp(g_from)) -> scale g_to"""
    return B.cscale(math.exp(g_from - g_to), v)


def emit(B, node, x, sol):
    """returns stored outputs: true X_k = stored_k * exp(G_k)"""
    n = node.n
    G = [sol[i] for i in node.G]
    if n == 1:
        return [x[0]]
    if n == 2:
        e = sol[node.e]
        a, b = sc(B, 0.0, e, x[0]), sc(B, 0.0, e, x[1])
        return [sc(B, e, G[0], B.cadd(a, b)), sc(B, e, G[1], B.csub(a, b))]
    q = n // 4
    ev, z1, z3 = fftgen.split3(x, n)
    u = emit(B, node.u, ev, sol)
    z = emit(B, node.z, z1, sol)
    zp = emit(B, node.z, z3, sol)
    Gu = [sol[i] for i in node.u.G]
    Gz = [sol[i] for i in node.z.G]
    y = [None] * n
    for k in range(q):
        gp = sol[node.gp[k]]
        w = omega(n, k) * math.exp(Gz[k] - gp)
        a = B.cmul(w, z[k])
        b = B.cmul(w.conjugate(), zp[k])
        p = B.cadd(a, b)
        m = B.muli(B.csub(a, b))
        e = sol[node.e02[k]]
        uu, pp = sc(B, Gu[k], e, u[k]), sc(B, gp, e, p)
        y[k] = sc(B, e, G[k], B.cadd(uu, pp))
        y[k + 2 * q] = sc(B, e, G[k + 2 * q], B.csub(uu, pp))
        e = sol[node.e13[k]]
        uu, mm = sc(B, Gu[k + q], e, u[k + q]), sc(B, gp, e, m)
        y[k + q] = sc(B, e, G[k + q], B.csub(uu, mm))
        y[k + 3 * q] = sc(B, e, G[k + 3 * q], B.cadd(uu, mm))
    return y


def snap(sol, tol=1e-6):
    """Clean solver noise: cluster nearly equal values is not safe in general;
    we only round tiny values to zero. Equalities are re-derived by the Builder
    with its own tolerance."""
    return np.where(np.abs(sol) < tol, 0.0, sol)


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
    mults = res.fun + root.consts()
    print(f"MILP multiplications: {mults:.1f}  (dual bound {getattr(res, 'mip_dual_bound', float('nan')) + root.consts():.1f})")
    B = Builder(2 * N)
    x = [((2 * i, 1), (2 * i + 1, 1)) for i in range(N)]
    fftgen.EPS = 1e-7
    y = emit(B, root, x, snap(res.x))
    err = fftgen.check(B, y, N)
    print(f"explicit circuit: adds={B.adds} muls={B.muls} total={B.cost}  err={err:.1e}")
    print(f"Johnson-Frigo: {jf(N)}   split radix: {4*N*(N.bit_length()-1) - 6*N + 8}")


if __name__ == "__main__":
    main()
