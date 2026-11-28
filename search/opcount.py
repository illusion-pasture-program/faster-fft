"""Exact real-operation counts for power-of-two complex DFT algorithms.

Sources for the formulas:
  JF  = Johnson & Frigo, "A modified split-radix FFT with fewer arithmetic
        operations" (2007), Eq. (1) and Table I.
  AR  = Alman & Rao, arXiv 2211.06459v2: FFT = TW . H', where H' is a permuted
        direct sum of Walsh-Hadamard transforms. F(N1, N2) = number of copies of
        H_{N2} inside H'_{N1}  (their Lemma 7.x recurrence).

Total = T_TW(N) + sum_j F(N, 2^j) * 2 * T_H(2^j)   (complex data: x2)
where T_TW(N) := JF(N) - (H' done the folklore way), exact by AR Lemma A.2.

Cost model: every real add, sub, multiply (including by a power of two) is 1.
"""
from fractions import Fraction
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)


def jf(N):
    """Johnson-Frigo Eq. (1), N = 2^m > 1."""
    m = N.bit_length() - 1
    s = -1 if m & 1 else 1
    v = (Fraction(34, 9) * N * m - Fraction(124, 27) * N - 2 * m
         - Fraction(2, 9) * s * m + Fraction(16, 27) * s + 8)
    assert v.denominator == 1
    return int(v)


def split_radix(N):
    m = N.bit_length() - 1
    return 4 * N * m - 6 * N + 8


@lru_cache(None)
def F(N1, N2):
    if N2 < 1 or N2 > N1:
        return 0
    if N1 == 1:
        return 1 if N2 == 1 else 0
    if N1 == 2:
        return 2 if N2 == 1 else 0
    return F(N1 // 2, N2) + (F(N1 // 4, N2 // 2) if N2 >= 2 else 0)


def blocks(N):
    out = {}
    n = 1
    while n <= N:
        c = F(N, n)
        if c:
            out[n] = c
        n *= 2
    return out


# ---- WHT costs in field operations on a length-n block -------------------

def wht_folklore(n):
    return n * (n.bit_length() - 1)


def wht_ar(n):
    """Alman-Rao Thm 6.2 exact count."""
    k = n.bit_length() - 1
    if n <= 4:
        return n * k
    return Fraction(23 * n * k, 24) + Fraction(n, 24) * (k % 3) + n - 1


def wht_layers(n, step8, final_scale=True):
    """t layers of an 8-point step costing `step8` ops (outputs off by a common
    factor), remaining bits folklore, plus n final scalings if any layer used.
    Returns the best over t."""
    k = n.bit_length() - 1
    best = n * k
    for t in range(1, k // 3 + 1):
        c = Fraction(t * step8 * n, 8) + (k - 3 * t) * n + (n if final_scale else 0)
        best = min(best, c)
    return best


def total(N, wht):
    tw = jf(N) - sum(c * 2 * wht_folklore(n) for n, c in blocks(N).items())
    return tw + sum(c * 2 * min(wht(n), wht_folklore(n)) for n, c in blocks(N).items())


def main():
    # self-checks against JF Table I
    table = {64: 1152, 128: 2792, 256: 6552, 512: 15048, 1024: 33968,
             2048: 75688, 4096: 166856, 8192: 364680, 16384: 791264}
    for N, v in table.items():
        assert jf(N) == v, (N, jf(N), v)
        assert total(N, wht_folklore) == v
    for N in (4, 8, 16, 32, 64, 128):
        assert sum(n * c for n, c in blocks(N).items()) == N
    print("self-checks OK (JF Table I reproduced)\n")
    hdr = f"{'lgN':>4} {'JF 2007':>22} {'AR blocks':>10} {'20-op step':>22} {'saved':>12} {'20-op, free scale':>22} {'max block':>10}"
    print(hdr)
    for m in list(range(6, 31, 2)) + [36, 40, 48, 60]:
        N = 1 << m
        a = jf(N)
        ar = total(N, wht_ar)
        s20 = total(N, lambda n: wht_layers(n, 20))
        s20f = total(N, lambda n: wht_layers(n, 20, final_scale=False))
        print(f"{m:>4} {a:>22} {'=' if ar == a else float(ar - a):>10} {str(s20):>22} "
              f"{str(a - s20):>12} {str(s20f):>22} {max(blocks(N)):>10}")
    print("\nleading constant (count / N lg N):")
    for m in (20, 40, 80, 160, 400):
        N = 1 << m
        print(f"  lgN={m:>6}: JF {float(Fraction(jf(N), N * m)):.5f}   "
              f"20-op {float(Fraction(total(N, lambda n: wht_layers(n, 20)), N * m)):.5f}")


if __name__ == "__main__":
    main()
