"""Try every per-block-size choice of how many 20-operation layers to use, and
report the best explicit circuit for each N. Each candidate is counted
mechanically; the winner is checked numerically against numpy.

usage: python whufft_best.py [min_lgN] [max_lgN]
"""
import itertools
import json
import sys

import whufft
from opcount import jf


def main():
    sys.setrecursionlimit(100000)
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    results = {}
    print(f"{'lgN':>4} {'N':>7} {'JF 2007':>10} {'best':>10} {'saved':>8} {'%':>6}  layers by block bits   err")
    for m in range(lo, hi + 1):
        N = 1 << m
        G0, _ = whufft.run(N, lambda b: 0, check=False)
        assert G0.B.cost == jf(N)
        sizes = sorted(b for b in G0.blocks if b >= 3)
        best = (G0.B.cost, {})
        for combo in itertools.product(*[range(b // 3 + 1) for b in sizes]):
            pol = dict(zip(sizes, combo))
            G, _ = whufft.run(N, lambda b: pol.get(b, 0), check=False)
            if G.B.cost < best[0]:
                best = (G.B.cost, pol)
        G, err = whufft.run(N, lambda b: best[1].get(b, 0), check=True)
        assert G.B.cost == best[0] and err < 1e-12
        results[N] = dict(jf=jf(N), best=best[0], adds=G.B.adds, muls=G.B.muls, layers=best[1])
        print(f"{m:>4} {N:>7} {jf(N):>10} {best[0]:>10} {jf(N) - best[0]:>8} "
              f"{100 * (jf(N) - best[0]) / jf(N):>6.2f}  {best[1]}   {err:.0e}", flush=True)
    with open("results/whufft_best.json", "w") as fh:
        json.dump(results, fh, indent=1)


if __name__ == "__main__":
    main()
