"""Exact version of whufft.py for N = 64 (any N dividing 64 works).

All constants are kept exactly, as elements of the real field Q(eta) with
eta = 2 cos(2 pi / 64), written as polynomials of degree < 16 in eta.
eta is a root of C16(x) = (((x^2-2)^2-2)^2-2)^2-2, i.e.
    eta^16 = 16 eta^14 - 104 eta^12 + 352 eta^10 - 660 eta^8
             + 672 eta^6 - 336 eta^4 + 64 eta^2 - 2.

Output: the program as JSON and as a Lean file, plus a Python replay of the
exact check that Lean will perform.

usage: python exact_gen.py [N] [--lean path]
"""
import json
import math
import sys
from fractions import Fraction

import numpy as np

import fftgen
from whufft import H8HALF, H8HALF_OUT, Lazy, merge

ETA = 2 * math.cos(2 * math.pi / 64)
# eta^16 = sum RED[j] eta^j
RED = [-2, 0, 64, 0, -336, 0, 672, 0, -660, 0, 352, 0, -104, 0, 16, 0]


class K:
    __slots__ = ('c',)
    _inv = {}

    def __init__(self, c):
        self.c = tuple(Fraction(x) for x in c)

    @staticmethod
    def const(q):
        return K([q] + [0] * 15)

    def __add__(self, o):
        return K([a + b for a, b in zip(self.c, o.c)])

    def __sub__(self, o):
        return K([a - b for a, b in zip(self.c, o.c)])

    def __neg__(self):
        return K([-a for a in self.c])

    def mulx(self):
        t = self.c[15]
        return K([t * RED[0]] + [self.c[j - 1] + t * RED[j] for j in range(1, 16)])

    def __mul__(self, o):
        if not isinstance(o, K):
            return K([a * o for a in self.c])
        acc = K([0] * 16)
        for j in range(15, -1, -1):
            acc = acc.mulx() + K([o.c[j] * a for a in self.c])
        return acc

    def inv(self):
        if self.c in K._inv:
            return K._inv[self.c]
        # solve self * y = 1 by Gaussian elimination
        cols = []
        v = K.const(1)
        for j in range(16):
            cols.append((self * v).c)
            v = v.mulx()
        A = [[cols[j][i] for j in range(16)] + [Fraction(int(i == 0))] for i in range(16)]
        for i in range(16):
            p = next(r for r in range(i, 16) if A[r][i] != 0)
            A[i], A[p] = A[p], A[i]
            d = A[i][i]
            A[i] = [x / d for x in A[i]]
            for r in range(16):
                if r != i and A[r][i] != 0:
                    f = A[r][i]
                    A[r] = [x - f * y for x, y in zip(A[r], A[i])]
        y = K([A[i][16] for i in range(16)])
        assert (self * y).c == K.const(1).c
        K._inv[self.c] = y
        return y

    def __truediv__(self, o):
        return self * o.inv()

    def __eq__(self, o):
        return self.c == o.c

    def __hash__(self):
        return hash(self.c)

    def __float__(self):
        return float(sum(float(a) * ETA ** j for j, a in enumerate(self.c)))

    def is_pm_one(self):
        return self.c[1:] == (0,) * 15 and abs(self.c[0]) == 1

    def dyadic(self):
        """(e, ints) with self = sum ints[j] eta^j / 2^e"""
        e = 0
        for a in self.c:
            d = a.denominator
            assert d & (d - 1) == 0, "non-dyadic coefficient"
            e = max(e, d.bit_length() - 1)
        ints = [int(a * (1 << e)) for a in self.c]
        return e, ints


ONE = K.const(1)
_cheb = [K.const(2), K([0, 1] + [0] * 14)]
for _m in range(2, 65):
    _cheb.append(_cheb[-1].mulx() - _cheb[-2])


def COS(n, k):
    """cos(2 pi k / n), n | 64"""
    return _cheb[(k * (64 // n)) % 64] * Fraction(1, 2)


def SIN(n, k):
    return _cheb[(k * (64 // n) + 48) % 64] * Fraction(1, 2)


_s = {}


def S(N, k):
    """Johnson-Frigo scale factor s_{N,k}, exact"""
    if N <= 4:
        return ONE
    k4 = k % (N // 4)
    key = (N, k4)
    if key not in _s:
        trig = COS(N, k4) if k4 <= N // 8 else SIN(N, k4)
        _s[key] = S(N // 4, k4) * trig
    return _s[key]


class XBuilder:
    """like fftgen.Builder but with exact constants"""
    def __init__(self, n_in):
        self.n_in = n_in
        self.ops = []
        self.cache = {}
        self.adds = self.muls = 0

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

    def add(self, a, b):
        (ia, sa), (ib, sb) = a, b
        if sa == sb:
            if ia > ib:
                ia, ib = ib, ia
            return (self._new(('add', ia, ib)), sa)
        return (self._new(('sub', ia, ib)), sa)

    def sub(self, a, b):
        return self.add(a, (b[0], -b[1]))

    @staticmethod
    def neg(a):
        return (a[0], -a[1])

    def mul(self, c, a):
        s = 1 if float(c) > 0 else -1
        if c.is_pm_one():
            return (a[0], a[1] * s)
        m = c if s > 0 else -c
        return (self._new(('mul', m, a[0])), a[1] * s)

    def cadd(self, x, y):
        return (self.add(x[0], y[0]), self.add(x[1], y[1]))

    def csub(self, x, y):
        return (self.sub(x[0], y[0]), self.sub(x[1], y[1]))

    def cscale(self, c, z):
        return (self.mul(c, z[0]), self.mul(c, z[1]))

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
                v[self.n_in + k] = float(op[1]) * v[op[2]]
        return v


def lincomb(B, x, a, y, b):
    if x.is_pm_one() or y.is_pm_one() or not (x == y or x == -y):
        return B.add(B.mul(x, a), B.mul(y, b))
    sx = 1 if float(x) > 0 else -1
    sy = 1 if float(y) > 0 else -1
    return B.mul(x if sx > 0 else -x, B.add((a[0], a[1] * sx), (b[0], b[1] * sy)))


class Gen:
    def __init__(self, N, policy):
        self.N = N
        self.B = XBuilder(2 * N)
        self.policy = policy
        self.memo = {}

    def block(self, L):
        B = self.B
        b = len(L).bit_length() - 1
        t = self.policy(b)
        arr = list(L)
        bit = 0
        half = K.const(Fraction(1, 2))
        for _ in range(t):
            m = 7 << bit
            for base in range(len(arr)):
                if base & m:
                    continue
                st = [arr[base | (i << bit)] for i in range(8)]
                for op in H8HALF:
                    if op[0] == 'add':
                        st.append(B.cadd(st[op[1]], st[op[2]]))
                    elif op[0] == 'sub':
                        st.append(B.csub(st[op[1]], st[op[2]]))
                    else:
                        st.append(B.cscale(half, st[op[1]]))
                for x in range(8):
                    arr[base | (x << bit)] = st[H8HALF_OUT[x]]
            bit += 3
        while bit < b:
            h = 1 << bit
            for base in range(len(arr)):
                if base & h:
                    continue
                a, c = arr[base], arr[base | h]
                arr[base], arr[base | h] = B.cadd(a, c), B.csub(a, c)
            bit += 1
        return arr, K.const(1 << t)

    def mat(self, lz):
        if lz.L not in self.memo:
            self.memo[lz.L] = self.block(lz.L)
        arr, g = self.memo[lz.L]
        return arr[lz.j], g

    def fft(self, kind, x, n, T=None):
        B = self.B
        if n <= 2:
            if n == 1:
                vals = [self.mat(x[0])]
            else:
                p, m = merge(x[0], x[1])
                vals = [self.mat(p), self.mat(m)]
            if kind == 'N':
                T = [ONE] * n
            if T is None:
                return [v for v, _ in vals], [g for _, g in vals]
            return [B.cscale(g / T[k], v) for k, (v, g) in enumerate(vals)], list(T[:n])
        q = n // 4
        ev, z1, z3 = fftgen.split3(x, n)
        pm = [merge(a, c) for a, c in zip(z1, z3)]
        Pv, gP = self.fft('S', [p for p, _ in pm], q)
        Mv, gM = self.fft('S', [m for _, m in pm], q)
        assert gP == gM
        nat = [gP[k] * S(n, k) / S(q, k) for k in range(q)]
        if kind == 'N':
            g1 = g2 = [ONE] * q
            u, gu = self.fft('N', ev, n // 2)
            out = [ONE] * n
        elif kind == 'S':
            g1 = g2 = nat
            u, gu = self.fft('S2', ev, n // 2, [nat[j % q] for j in range(n // 2)])
            out = [nat[k % q] for k in range(n)]
        elif kind == 'S2':
            g1, g2 = T[:q], T[q:2 * q]
            u, gu = self.fft('S4', ev, n // 2, T[:n // 2])
            out = list(T)
        else:
            g1 = g2 = nat
            u, gu = self.fft('S2', ev, n // 2, [nat[j % q] for j in range(n // 2)])
            out = list(T)
        y = [[None, None] for _ in range(n)]
        for k in range(q):
            c, s = COS(n, k), SIN(n, k)
            (Pr, Pi), (Mr, Mi) = Pv[k], Mv[k]
            a = gP[k]
            if k == 0:
                R1, I1 = B.mul(a / g1[k], Pr), B.mul(a / g1[k], Pi)
                R2, I2 = B.neg(B.mul(a / g2[k], Mi)), B.mul(a / g2[k], Mr)
            else:
                R1 = lincomb(B, c * a / g1[k], Pr, s * a / g1[k], Mi)
                I1 = lincomb(B, c * a / g1[k], Pi, -(s * a / g1[k]), Mr)
                R2 = lincomb(B, s * a / g2[k], Pr, -(c * a / g2[k]), Mi)
                I2 = lincomb(B, s * a / g2[k], Pi, c * a / g2[k], Mr)
            for (ui, val, e, first_plus, oa, ob) in ((k, (R1, I1), g1[k], True, k, k + 2 * q),
                                                    (k + q, (R2, I2), g2[k], False, k + q, k + 3 * q)):
                for comp in (0, 1):
                    uu = B.mul(gu[ui] / e, u[ui][comp])
                    plus, minus = B.add(uu, val[comp]), B.sub(uu, val[comp])
                    fa, fb = (plus, minus) if first_plus else (minus, plus)
                    y[oa][comp] = B.mul(e / out[oa], fa)
                    y[ob][comp] = B.mul(e / out[ob], fb)
        return [tuple(v) for v in y], out


# ---- exact replay of the check Lean performs --------------------------------

def k_mulx(v):
    t = v[15]
    return [t * RED[0]] + [v[j - 1] + t * RED[j] for j in range(1, 16)]


def k_horner(cs, a):
    acc = [0] * 16
    for x in reversed(cs):
        acc = k_mulx(acc)
        acc = [p + x * q for p, q in zip(acc, a)]
    return acc


def replay(B, y, N):
    """forms: per node (E, list of 2N K16 int-vectors); 2^E * value = sum eval(form_j) in_j"""
    Z = [0] * 16
    st = []
    for j in range(2 * N):
        f = [Z] * (2 * N)
        f[j] = [1] + [0] * 15
        st.append((0, f))
    nprod = 0
    for op in B.ops:
        if op[0] in ('add', 'sub'):
            (E1, f1), (E2, f2) = st[op[1]], st[op[2]]
            E = max(E1, E2)
            s1, s2 = 1 << (E - E1), 1 << (E - E2)
            sg = 1 if op[0] == 'add' else -1
            st.append((E, [a if (a is Z and b is Z) else [s1 * p + sg * s2 * q for p, q in zip(a, b)]
                           for a, b in zip(f1, f2)]))
        else:
            e, ints = op[1].dyadic()
            while ints and ints[-1] == 0:
                ints.pop()
            E1, f1 = st[op[2]]
            out = []
            for a in f1:
                if a is Z or not any(a):
                    out.append(Z)
                else:
                    nprod += 1
                    out.append(k_horner(ints, a))
            st.append((E1 + e, out))
    cheb = [c.dyadic() for c in _cheb[:64]]
    assert all(e == 0 for e, _ in cheb)
    cheb = [ints for _, ints in cheb]
    ok = True
    maxbits = 0
    for k in range(N):
        for comp in (0, 1):
            idx, sign = y[k][comp]
            E, f = st[idx]
            for j in range(N):
                m = (j * k * (64 // N)) % 64
                cosv, sinv = cheb[m], cheb[(m + 48) % 64]
                if comp == 0:
                    want = (cosv, sinv)
                else:
                    want = ([-v for v in sinv], cosv)
                for part in (0, 1):
                    lhs = [2 * sign * v for v in f[2 * j + part]]
                    rhs = [(1 << E) * v for v in want[part]]
                    maxbits = max(maxbits, max(abs(v) for v in lhs).bit_length())
                    if lhs != rhs:
                        ok = False
    return ok, nprod, maxbits


def lean_int(v):
    return str(v) if v >= 0 else f"({v})"


def emit_lean(B, y, N, path, name):
    lines = []
    lines.append("import FasterFft.RealSlp")
    lines.append("")
    lines.append("/-!")
    lines.append(f"# Generated: {B.cost}-operation real program for the {N}-point complex DFT")
    lines.append("")
    lines.append("Generated by `search/exact_gen.py`. Do not edit by hand.")
    lines.append(f"Additions/subtractions: {B.adds}. Multiplications by a constant: {B.muls}.")
    lines.append("-/")
    lines.append("")
    lines.append("namespace FasterFft")
    lines.append("")
    lines.append("set_option maxRecDepth 100000 in")
    lines.append(f"/-- The program. Inputs are `Re x 0, Im x 0, Re x 1, Im x 1, …`. -/")
    lines.append(f"def {name} : RProg :=")
    out = []
    for op in B.ops:
        if op[0] == 'add':
            out.append(f".add {op[1]} {op[2]}")
        elif op[0] == 'sub':
            out.append(f".sub {op[1]} {op[2]}")
        else:
            e, ints = op[1].dyadic()
            while ints and ints[-1] == 0:
                ints.pop()
            out.append(f".mul {e} [{', '.join(str(v) for v in ints)}] {op[2]}")
    body = []
    for i in range(0, len(out), 4):
        body.append("    " + ", ".join(out[i:i + 4]))
    lines.append("  [\n" + ",\n".join(body) + " ]")
    lines.append("")
    # No output is negated (the program has no negation at all); the Lean
    # statement relies on that, so refuse to emit otherwise.
    assert all(y[k][c][1] > 0 for k in range(N) for c in (0, 1)), "an output is negated"
    lines.append(f"/-- Where the outputs are: for each `k`, the positions of `Re X k` and "
                 f"`Im X k` among the program's values. -/")
    lines.append(f"def {name}Outs : List (ℕ × ℕ) :=")
    o = [f"({y[k][0][0]}, {y[k][1][0]})" for k in range(N)]
    body = []
    for i in range(0, len(o), 6):
        body.append("    " + ", ".join(o[i:i + 6]))
    lines.append("  [\n" + ",\n".join(body) + " ]")
    lines.append("")
    lines.append("end FasterFft")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


def main():
    sys.setrecursionlimit(100000)
    N = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 64
    G = Gen(N, lambda b: 1 if b >= 3 else 0)
    x = [Lazy((((2 * i, 1), (2 * i + 1, 1)),), 0) for i in range(N)]
    y, out = G.fft('N', x, N)
    B = G.B
    rng = np.random.default_rng(0)
    xin = rng.standard_normal(2 * N)
    v = B.evaluate(xin)
    got = np.array([v[r[0]] * r[1] + 1j * v[i[0]] * i[1] for r, i in y])
    want = np.fft.fft(xin[0::2] + 1j * xin[1::2])
    err = float(np.max(np.abs(got - want)) / np.max(np.abs(want)))
    consts = {op[1] for op in B.ops if op[0] == 'mul'}
    print(f"N={N}: adds={B.adds} muls={B.muls} total={B.cost}  numeric err={err:.1e}  "
          f"distinct constants={len(consts)}  max exponent={max(c.dyadic()[0] for c in consts)}")
    ok, nprod, maxbits = replay(B, y, N)
    print(f"exact replay: {'PASS' if ok else 'FAIL'}  field products={nprod}  largest integer={maxbits} bits")
    if '--lean' in sys.argv:
        path = sys.argv[sys.argv.index('--lean') + 1]
        emit_lean(B, y, N, path, f"fft{N}")
        print("wrote", path)


if __name__ == "__main__":
    main()
