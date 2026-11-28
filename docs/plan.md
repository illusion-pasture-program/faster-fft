# faster-fft: plan

> **Update 2026-11-28: the bar below is out of date.** A deeper literature check found
> unreviewed, AI-assisted work from autumn 2026 that goes past Alman–Rao:
>
> - **WHT at 5/6·N log₂ N + N** (N = 8^j), from a 20-operation circuit for H₈/2
>   (19 add/sub + 1 halving): <https://github.com/jacobalansussman/wht-fewer-operations>,
>   stated as Lean-proved. Plugged into Alman–Rao's Lemma 1.1 this would give a DFT
>   constant of (2/3)(5/6) + 28/9 = **11/3 ≈ 3.667**; we found nobody claiming that explicitly.
>   Its open target: a 16-point step, up to a common factor, in ≤ 53 ops (best known 56).
> - **Below N log N in order**: OpenAI "family 130" (openai/math, Sep 2026) claims
>   O(n (log n)^(1−δ)) for the exact DFT; follow-ups raise δ to about 0.003
>   (arXiv 2611.01257). Constants are astronomically large.
>
> The sections below still describe the method, but the targets need re-aiming.

## Findings so far (2026-11-28)

**Lean (all pass `scripts/proof-debt.ps1`):**
- `FasterFft/Slp.lean`: straight-line programs (`add`/`sub`/`half`), `Prog.cost`, and
  `Prog.run_sound`: a kernel-checkable integer computation implies correctness over any ℚ-module.
- `FasterFft/Wht8.lean`: Alman–Rao's 23-op step (`aro23_computes`) and the 20-op step
  (`h8half_computes`, `h8half_correct`), both checked by `decide`.

**Exact counts (`python search/opcount.py`), every real op charged:**
- The counter reproduces Johnson–Frigo's Table I exactly (N = 64 … 16384).
- Inside a size-N DFT the Walsh–Hadamard blocks are small: the largest is 2^⌊lg N / 2⌋ ≈ √N.
- Alman–Rao's own algorithm equals Johnson–Frigo's count at every size below about 2^48.
- Swapping in the 20-op step first beats Johnson–Frigo at **N = 2^18** (16,621,328 vs
  16,621,840) and at every larger size checked. The leading constant tends to 11/3 slowly
  (3.661 at lg N = 400).
- If the final power-of-two rescaling of each block could be absorbed for free, the win
  would start at **N = 64** (1144 vs 1152). It cannot be absorbed naively: at small sizes
  the neighbouring twiddle multiplications are by 1, and the tangent form needs the two
  branches of each butterfly at the same scale.

**Search (`search/slp_sat.py`):** no 7-op 4-point circuit exists (scaled or exact, within the
coefficient bounds). 8-point SAT instances at 22–23 ops did not finish in ~30 minutes;
plain SAT is too slow there and needs a better encoding or a different method.

**Next:** treat the scale exponent of every node of the modified split-radix tree as a
variable (Johnson–Frigo's scale factors times a free power of two) and optimise the total
count exactly per size, with the 20-op block as one option. That is the "search the twiddle
part" step, and it decides whether records at small N (64 … 4096) are reachable.

## What "faster" means here

Lean cannot reason about wall-clock time, caches or SIMD. What it *can* check
exactly is a **real-arithmetic operation count** of a straight-line program,
the cost model every FFT record since 1968 has used:

- complex add = 2 real ops, complex × complex = 6 (4 if one factor has a part equal to 1),
  real × complex = 2;
- multiplying by 0, 1, −1 is free; multiplying/dividing by powers of 2 **is counted**
  (Alman–Rao count it, so we do too).
- N = 2^k.

"Faster" = a program, proved in Lean to equal `dft`, whose op count is proved
to be below the best published leading constant.

## State of the art (power-of-two DFT, real ops, leading constant of N log₂ N)

| Year | Algorithm | Constant |
|---|---|---|
| 1965 | radix-2 Cooley–Tukey | 5 |
| 1968 | split-radix (Yavne) | 4 |
| 2004/07 | Van Buskirk; Johnson–Frigo modified split-radix (tangent FFT) | 34/9 ≈ 3.7778 |
| 2017 | Sergeev (optimised Van Buskirk) | 3.76875 |
| 2023 | **Alman–Rao, STOC'23** ([arXiv 2211.06459](https://arxiv.org/abs/2211.06459)) | **15/4 = 3.75** |

No later improvement found (searched Nov 2026).

### How Alman–Rao get 15/4 (the lever we pull)

1. Modified split-radix = `TW ∘ H'`, where `H'` is all the ±1 butterflies and is a
   permuted direct sum of Walsh–Hadamard transforms (WHTs) of size ≤ N/8, and
   `TW` is the twiddle stage costing 28/9 N log N.
2. **Lemma 1.1:** if the WHT costs `c·N log N + O(N)` ops, the DFT costs
   `((2/3)c + 28/9)·N log N + O(N)`. Folklore WHT has c = 1 → 34/9.
3. They compute H₈ in **23** ops instead of 24 (rank-2 + sparse decomposition,
   sharing sums, pushing the ×2 into the inputs), and recurse by Kronecker
   powers: c = 23/24 → 15/4.
4. They report that "despite some effort" an H₁₆ decomposition gave no further gain.

For an H_m base case costing b_m ops (possibly computing a power-of-2 multiple of H_m):

```
c = b_m / (m · log₂ m)          DFT constant = (2/3)·c + 28/9
```

Every op saved in an H₈-sized base lowers the DFT constant by 1/36.

| Base case found | c | DFT constant | vs SOTA |
|---|---|---|---|
| H₈ in 23 (Alman–Rao) | 23/24 | 3.7500 | = |
| H₁₆ in ≤ 61 | ≤ 61/64 | ≤ 3.7465 | beats |
| H₃₂ in ≤ 153 | ≤ 153/160 | ≤ 3.7486 | beats |
| H₈ in 22 | 22/24 | 3.7222 | beats |

## The crazy part

The H_m base case is a **fixed linear straight-line program** with small
rational constants. That makes it ideal for:

- **machine search** (SAT/SMT over program shapes, stochastic superoptimisation,
  rank+sparse decomposition search) — nobody needs to understand why it works;
- **trivial Lean verification**: correctness is equality of two 16×16 (or 32×32)
  rational matrices, checkable by `decide`/`norm_num`; the op count is a
  `List.length`-style computation on the program. No `native_decide`.

The hard Lean work is everything around it, done once.

## Phases

**A. Lean foundations (SOTA reproduced and verified)**
- `Slp` DSL: straight-line programs over a field, with semantics and a `cost` function
  under the cost model above.
- Folklore FWHT and the Alman–Rao 23-op H₈ program, proved correct with `decide`.
- Kronecker recursion theorem: from a base H_m program of cost b, build H_{m^k}
  with proved cost `k·m^(k-1)·b` (+ the scaling bookkeeping).

**B. Search for a better base case** (Python/Rust, outside Lean; output = a program file)
- Targets in order: H₁₆ ≤ 61, H₃₂ ≤ 153, H₈ ≤ 22 (also try to *prove* H₈ ≥ 23 in
  restricted models, to know when to stop).
- Every candidate is emitted as Lean and must pass `lake build`; the search is
  untrusted.

**C. The DFT reduction in Lean**
- Generic Cooley–Tukey / split-radix over a `CommRing` with a primitive root (covers NTT too).
- Modified split-radix as `TW ∘ H'`, `H'` as a permuted direct sum of WHTs.
- Lemma 1.1 as a cost theorem, then the headline: for N = 2^k, a program equal to
  `dft` with cost ≤ ((2/3)c + 28/9)·N log N + O(N), explicit O(N).

**D. (optional) real code**: generate C/Rust from the verified program and
benchmark. Op count savings of ~0.1% will not show up in wall-clock time;
that is not the point of the record.

## Honest risks

- The H₁₆ search space is large; Alman–Rao tried by hand and failed. A SAT
  formulation of "≤ 61 linear ops over {±1, ±2, ±½}" is the first thing to measure.
- Phase C is a substantial formalisation (weeks, not days), but it is the part
  that makes the claim "provably below 15/4" rather than "a nice H₁₆ circuit".
- If B finds nothing, A + C is still new: as far as we know no FFT record
  algorithm has a machine-checked op count.
