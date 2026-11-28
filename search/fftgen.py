"""Explicit real-arithmetic circuits for power-of-two complex DFTs.

Builds the whole transform as a straight-line program over the reals, so the
operation count is obtained by counting generated operations (not from a
formula) and correctness is checked numerically against numpy.

Algorithms:
  split_radix : conjugate-pair split radix (Yavne count 4N lgN - 6N + 8)
  newfft      : Johnson & Frigo 2007 modified split radix (their Algorithm 2,
                subroutines newfft / newfftS / newfftS2 / newfftS4, scale
                factors s_{N,k} of Eq. (7), t_{N,k} of Eq. (8))

Cost model: real add/sub = 1, real multiply by a constant other than +-1 = 1.
Negation and multiplication by +-1, +-i are free.
"""
import cmath
import math
import sys
from functools import lru_cache

import numpy as np

EPS = 1e-12


class Builder:
    def __init__(self, n_real_inputs):
        self.ops = []                    # ('add'|'sub', i, j) | ('mul', c, i)
        self.n_in = n_real_inputs
        self.adds = 0
        self.muls = 0
        self.cache = {}

    def _new(self, op):
        if op in self.cache:
            return self.cache[op]
        self.ops.append(op)
        idx = self.n_in + len(self.ops) - 1
        self.cache[op] = idx
        if op[0] == 'mul':
            self.muls += 1
        else:
            self.adds += 1
        return idx

    # real refs are (index, sign)
    def add(self, a, b):
        (ia, sa), (ib, sb) = a, b
        if sa == sb:
            if ia > ib:
                ia, ib = ib, ia
            return (self._new(('add', ia, ib)), sa)
        return (self._new(('sub', ia, ib)), sa)

    def sub(self, a, b):
        return self.add(a, (b[0], -b[1]))

    def mul(self, c, a):
        s = 1 if c > 0 else -1
        m = abs(c)
        if abs(m - 1) < EPS:
            return (a[0], a[1] * s)
        return (self._new(('mul', round(m, 15), a[0])), a[1] * s)

    # complex values are (re, im)
    def cadd(self, x, y):
        return (self.add(x[0], y[0]), self.add(x[1], y[1]))

    def csub(self, x, y):
        return (self.sub(x[0], y[0]), self.sub(x[1], y[1]))

    @staticmethod
    def neg(a):
        return (a[0], -a[1])

    def muli(self, z):       # i * z
        return (self.neg(z[1]), z[0])

    def cscale(self, c, z):  # real c
        return (self.mul(c, z[0]), self.mul(c, z[1]))

    def cmul(self, t, z):
        a, b = t.real, t.imag
        zr, zi = z
        if abs(b) < EPS:
            return self.cscale(a, z)
        if abs(a) < EPS:
            return (self.mul(-b, zi), self.mul(b, zr))
        if abs(abs(a) - abs(b)) < EPS:
            c = abs(a)
            sa = 1 if a > 0 else -1
            sb = 1 if b > 0 else -1
            re = self.add((zr[0], zr[1] * sa), (zi[0], -zi[1] * sb))
            im = self.add((zi[0], zi[1] * sa), (zr[0], zr[1] * sb))
            return (self.mul(c, re), self.mul(c, im))
        re = self.add(self.mul(a, zr), self.mul(-b, zi))
        im = self.add(self.mul(a, zi), self.mul(b, zr))
        return (re, im)

    @property
    def cost(self):
        return self.adds + self.muls

    def evaluate(self, xin):
        v = np.zeros(self.n_in + len(self.ops))
        v[:self.n_in] = xin
        for k, op in enumerate(self.ops):
            if op[0] == 'add':
                v[self.n_in + k] = v[op[1]] + v[op[2]]
            elif op[0] == 'sub':
                v[self.n_in + k] = v[op[1]] - v[op[2]]
            else:
                v[self.n_in + k] = op[1] * v[op[2]]
        return v


def omega(N, k):
    return cmath.exp(-2j * math.pi * k / N)


@lru_cache(None)
def s(N, k):
    """Johnson-Frigo Eq. (7)."""
    if N <= 4:
        return 1.0
    k4 = k % (N // 4)
    if k4 <= N // 8:
        return s(N // 4, k4) * math.cos(2 * math.pi * k4 / N)
    return s(N // 4, k4) * math.sin(2 * math.pi * k4 / N)


def butterflies(B, N, u, z, zp, tw, post=None):
    """y_k = u_k + (w z_k + w* z'_k), y_{k+N/2} = u_k - (...),
    y_{k+N/4} = u_{k+N/4} - i (w z_k - w* z'_k), y_{k+3N/4} = u_{k+N/4} + i (...).
    tw(k) gives w. post(k, which) optionally gives real factors:
      which = 'pm': (r_p, r_m) applied to the sum and the difference
      which = 'out': (r0, r1, r2, r3) applied to the four outputs."""
    y = [None] * N
    q = N // 4
    for k in range(q):
        w = tw(k)
        a = B.cmul(w, z[k])
        b = B.cmul(w.conjugate(), zp[k])
        p = B.cadd(a, b)
        m = B.csub(a, b)
        if post and post[0] == 'pm':
            rp, rm = post[1](k)
            p = B.cscale(rp, p)
            m = B.cscale(rm, m)
        im = B.muli(m)
        o0 = B.cadd(u[k], p)
        o2 = B.csub(u[k], p)
        o1 = B.csub(u[k + q], im)
        o3 = B.cadd(u[k + q], im)
        if post and post[0] == 'out':
            r = post[1](k)
            o0, o1, o2, o3 = (B.cscale(r[0], o0), B.cscale(r[1], o1),
                              B.cscale(r[2], o2), B.cscale(r[3], o3))
        y[k], y[k + q], y[k + 2 * q], y[k + 3 * q] = o0, o1, o2, o3
    return y


def split3(x, N):
    ev = [x[2 * n] for n in range(N // 2)]
    z1 = [x[(4 * n + 1) % N] for n in range(N // 4)]
    z3 = [x[(4 * n - 1) % N] for n in range(N // 4)]
    return ev, z1, z3


def base(B, x, N):
    if N == 1:
        return [x[0]]
    return [B.cadd(x[0], x[1]), B.csub(x[0], x[1])]


def split_radix(B, x, N):
    if N <= 2:
        return base(B, x, N)
    ev, z1, z3 = split3(x, N)
    u = split_radix(B, ev, N // 2)
    z = split_radix(B, z1, N // 4)
    zp = split_radix(B, z3, N // 4)
    return butterflies(B, N, u, z, zp, lambda k: omega(N, k))


def t(N, k):
    return omega(N, k) * s(N // 4, k) / s(N, k)


def newfft(B, x, N):
    if N <= 2:
        return base(B, x, N)
    ev, z1, z3 = split3(x, N)
    u = newfft(B, ev, N // 2)
    z = newfftS(B, z1, N // 4)
    zp = newfftS(B, z3, N // 4)
    return butterflies(B, N, u, z, zp, lambda k: omega(N, k) * s(N // 4, k))


def newfftS(B, x, N):
    """returns X_k / s_{N,k}"""
    if N <= 2:
        return base(B, x, N)
    ev, z1, z3 = split3(x, N)
    u = newfftS2(B, ev, N // 2)
    z = newfftS(B, z1, N // 4)
    zp = newfftS(B, z3, N // 4)
    return butterflies(B, N, u, z, zp, lambda k: t(N, k))


def newfftS2(B, x, N):
    """returns X_k / s_{2N,k}"""
    if N <= 2:
        return base(B, x, N)
    ev, z1, z3 = split3(x, N)
    u = newfftS4(B, ev, N // 2)
    z = newfftS(B, z1, N // 4)
    zp = newfftS(B, z3, N // 4)
    q = N // 4
    return butterflies(B, N, u, z, zp, lambda k: t(N, k),
                       ('pm', lambda k: (s(N, k) / s(2 * N, k), s(N, k) / s(2 * N, k + q))))


def newfftS4(B, x, N):
    """returns X_k / s_{4N,k}"""
    if N == 1:
        return [x[0]]
    if N == 2:
        y = base(B, x, N)
        return [B.cscale(1 / s(8, 0), y[0]), B.cscale(1 / s(8, 1), y[1])]
    ev, z1, z3 = split3(x, N)
    u = newfftS2(B, ev, N // 2)
    z = newfftS(B, z1, N // 4)
    zp = newfftS(B, z3, N // 4)
    q = N // 4
    return butterflies(B, N, u, z, zp, lambda k: t(N, k),
                       ('out', lambda k: tuple(s(N, k) / s(4 * N, k + j * q) for j in range(4))))


def build(alg, N):
    B = Builder(2 * N)
    x = [((2 * n, 1), (2 * n + 1, 1)) for n in range(N)]
    y = alg(B, x, N)
    return B, y


def check(B, y, N, seed=0):
    rng = np.random.default_rng(seed)
    xin = rng.standard_normal(2 * N)
    v = B.evaluate(xin)
    got = np.array([v[r[0]] * r[1] + 1j * v[i[0]] * i[1] for r, i in y])
    want = np.fft.fft(xin[0::2] + 1j * xin[1::2])
    return float(np.max(np.abs(got - want)) / np.max(np.abs(want)))


def main():
    sys.setrecursionlimit(10000)
    from opcount import jf, split_radix as sr_formula
    print(f"{'N':>6} {'split-radix':>12} {'formula':>9} {'newfft':>9} {'JF Eq.1':>9} {'err':>9}")
    for m in range(1, 13):
        N = 1 << m
        B1, y1 = build(split_radix, N)
        B2, y2 = build(newfft, N)
        e = max(check(B1, y1, N), check(B2, y2, N))
        print(f"{N:>6} {B1.cost:>12} {sr_formula(N):>9} {B2.cost:>9} {jf(N):>9} {e:>9.1e}")


if __name__ == "__main__":
    main()
