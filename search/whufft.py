"""Modified split radix (Johnson-Frigo scale factors) in Alman-Rao form, with
the input-side additions grouped into Walsh-Hadamard blocks that are computed
by layers of the 20-operation 8-point step (outputs halved per layer).

The halving is never undone explicitly: a block's outputs simply carry an
extra factor 2^t in their scale factor, and the Johnson-Frigo node types
absorb it wherever they already multiply.

Everything is emitted as an explicit real circuit (fftgen.Builder), counted
mechanically and checked numerically against numpy.

usage: python whufft.py [max_lgN] [min_block_bits]
"""
import math
import sys

import fftgen
from fftgen import Builder, s as jf_s

# 20-operation circuit for (1/2) H_8 (see FasterFft/Wht8.lean, h8half)
H8HALF = [('add', 0, 7), ('add', 1, 6), ('sub', 2, 5), ('sub', 3, 4), ('sub', 8, 9),
          ('add', 10, 11), ('sub', 12, 13), ('half', 14), ('sub', 15, 7), ('sub', 15, 5),
          ('add', 16, 6), ('sub', 17, 4), ('add', 18, 11), ('add', 17, 3), ('sub', 12, 21),
          ('add', 18, 10), ('add', 19, 9), ('add', 16, 1), ('add', 25, 13), ('sub', 8, 19)]
H8HALF_OUT = [27, 23, 25, 21, 26, 22, 24, 20]


class Lazy:
    """value = sum_i (-1)^popcount(i & j) L[i]"""
    __slots__ = ('L', 'j')

    def __init__(self, L, j):
        self.L, self.j = L, j


def merge(a, c):
    assert a.j == c.j and len(a.L) == len(c.L)
    L = a.L + c.L
    return Lazy(L, a.j), Lazy(L, a.j | len(a.L))


class Gen:
    def __init__(self, N, policy):
        self.N = N
        self.B = Builder(2 * N)
        self.policy = policy            # bits -> number of 20-op layers
        self.memo = {}
        self.blocks = {}

    def block(self, L):
        B = self.B
        b = len(L).bit_length() - 1
        t = self.policy(b)
        arr = list(L)
        bit = 0
        for _ in range(t):
            m = (1 << bit) | (1 << (bit + 1)) | (1 << (bit + 2))
            for base in range(len(arr)):
                if base & m:
                    continue
                st = [arr[base | (((i >> 0) & 1) << bit) | (((i >> 1) & 1) << (bit + 1))
                          | (((i >> 2) & 1) << (bit + 2))] for i in range(8)]
                for op in H8HALF:
                    if op[0] == 'add':
                        st.append(B.cadd(st[op[1]], st[op[2]]))
                    elif op[0] == 'sub':
                        st.append(B.csub(st[op[1]], st[op[2]]))
                    else:
                        st.append(B.cscale(0.5, st[op[1]]))
                for x in range(8):
                    arr[base | (((x >> 0) & 1) << bit) | (((x >> 1) & 1) << (bit + 1))
                        | (((x >> 2) & 1) << (bit + 2))] = st[H8HALF_OUT[x]]
            bit += 3
        while bit < b:
            h = 1 << bit
            for base in range(len(arr)):
                if base & h:
                    continue
                a, c = arr[base], arr[base | h]
                arr[base], arr[base | h] = B.cadd(a, c), B.csub(a, c)
            bit += 1
        self.blocks[b] = self.blocks.get(b, 0) + 1
        return arr, float(1 << t)

    def mat(self, lz):
        if lz.L not in self.memo:
            self.memo[lz.L] = self.block(lz.L)
        arr, g = self.memo[lz.L]
        return arr[lz.j], g

    def fft(self, kind, x, n, T=None):
        """returns (stored values, scale factors): true X_k = stored_k * g_k"""
        B = self.B
        if n <= 2:
            if n == 1:
                vals = [self.mat(x[0])]
            else:
                p, m = merge(x[0], x[1])
                vals = [self.mat(p), self.mat(m)]
            if kind == 'N':
                T = [1.0] * n
            if T is None:
                return [v for v, _ in vals], [g for _, g in vals]
            return [B.cscale(g / T[k], v) for k, (v, g) in enumerate(vals)], list(T[:n])
        q = n // 4
        ev, z1, z3 = fftgen.split3(x, n)
        pm = [merge(a, c) for a, c in zip(z1, z3)]
        Pv, gP = self.fft('S', [p for p, _ in pm], q)
        Mv, gM = self.fft('S', [m for _, m in pm], q)
        assert all(abs(a - b) < 1e-12 * abs(a) for a, b in zip(gP, gM))
        nat = [gP[k] * jf_s(n, k) / jf_s(q, k) for k in range(q)]
        if kind == 'N':
            g1 = g2 = [1.0] * q
            u, gu = self.fft('N', ev, n // 2)
            out = [1.0] * n
        elif kind == 'S':
            g1 = g2 = nat
            u, gu = self.fft('S2', ev, n // 2, [nat[j % q] for j in range(n // 2)])
            out = [nat[k % q] for k in range(n)]
        elif kind == 'S2':
            g1, g2 = T[:q], T[q:2 * q]
            u, gu = self.fft('S4', ev, n // 2, T[:n // 2])
            out = list(T)
        else:  # S4
            g1 = g2 = nat
            u, gu = self.fft('S2', ev, n // 2, [nat[j % q] for j in range(n // 2)])
            out = list(T)
        y = [[None, None] for _ in range(n)]
        for k in range(q):
            th = 2 * math.pi * k / n
            c, s = math.cos(th), math.sin(th)
            (Pr, Pi), (Mr, Mi) = Pv[k], Mv[k]
            a = gP[k]
            if k == 0:
                R1, I1 = B.mul(a / g1[k], Pr), B.mul(a / g1[k], Pi)
                R2, I2 = B.neg(B.mul(a / g2[k], Mi)), B.mul(a / g2[k], Mr)
            else:
                lc = lambda x_, v_, y_, w_: lincomb(B, x_, v_, y_, w_)
                R1 = lc(c * a / g1[k], Pr, s * a / g1[k], Mi)
                I1 = lc(c * a / g1[k], Pi, -s * a / g1[k], Mr)
                R2 = lc(s * a / g2[k], Pr, -c * a / g2[k], Mi)
                I2 = lc(s * a / g2[k], Pi, c * a / g2[k], Mr)
            for (ui, val, e, first_plus, oa, ob) in ((k, (R1, I1), g1[k], True, k, k + 2 * q),
                                                    (k + q, (R2, I2), g2[k], False, k + q, k + 3 * q)):
                for comp in (0, 1):
                    uu = B.mul(gu[ui] / e, u[ui][comp])
                    plus, minus = B.add(uu, val[comp]), B.sub(uu, val[comp])
                    fa, fb = (plus, minus) if first_plus else (minus, plus)
                    y[oa][comp] = B.mul(e / out[oa], fa)
                    y[ob][comp] = B.mul(e / out[ob], fb)
        return [tuple(v) for v in y], out


def lincomb(B, x, a, y, b):
    ux, uy = abs(abs(x) - 1) < fftgen.EPS, abs(abs(y) - 1) < fftgen.EPS
    if ux or uy or abs(abs(x) - abs(y)) > fftgen.EPS * max(1, abs(x)):
        return B.add(B.mul(x, a), B.mul(y, b))
    sx = 1 if x > 0 else -1
    sy = 1 if y > 0 else -1
    return B.mul(abs(x), B.add((a[0], a[1] * sx), (b[0], b[1] * sy)))


def run(N, policy, check=True):
    G = Gen(N, policy)
    x = [Lazy((((2 * i, 1), (2 * i + 1, 1)),), 0) for i in range(N)]
    y, out = G.fft('N', x, N)
    err = fftgen.check(G.B, y, N) if check else float('nan')
    return G, err


def main():
    sys.setrecursionlimit(100000)
    from opcount import jf
    maxm = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    print(f"{'lgN':>4} {'JF 2007':>10} {'no layers':>10} " +
          " ".join(f"{'min bits ' + str(mb):>12}" for mb in (3, 4, 5, 6)) + "   err   blocks(bits:count)")
    for m in range(2, maxm + 1):
        N = 1 << m
        G0, e0 = run(N, lambda b: 0, check=(m <= 12))
        row = []
        errs = [e0]
        for mb in (3, 4, 5, 6):
            G, e = run(N, lambda b, mb=mb: (b // 3) if b >= mb else 0, check=(m <= 12))
            row.append(G.B.cost)
            errs.append(e)
        print(f"{m:>4} {jf(N):>10} {G0.B.cost:>10} " + " ".join(f"{c:>12}" for c in row) +
              f"   {max(errs):.0e}   {dict(sorted(G0.blocks.items()))}", flush=True)


if __name__ == "__main__":
    main()
