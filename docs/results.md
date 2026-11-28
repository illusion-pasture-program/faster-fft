# Results

## 2026-11-28: explicit FFT circuits below Johnson–Frigo at N = 64 … 4096

**Claim.** For every N = 2^m with 6 ≤ m ≤ 12 we have an explicit real straight-line
program for the complex DFT of size N with fewer real operations than the Johnson–Frigo
2007 count, which is the lowest exact count we found in print for these sizes.

| N | Johnson–Frigo 2007 | ours | saved | % |
|---|---|---|---|---|
| 32 | 456 | 456 | 0 | 0.00 |
| 64 | 1,152 | **1,140** | 12 | 1.04 |
| 128 | 2,792 | **2,736** | 56 | 2.01 |
| 256 | 6,552 | **6,384** | 168 | 2.56 |
| 512 | 15,048 | **14,644** | 404 | 2.68 |
| 1024 | 33,968 | **33,068** | 900 | 2.65 |
| 2048 | 75,688 | **73,784** | 1,904 | 2.52 |
| 4096 | 166,856 | **162,920** | 3,936 | 2.36 |

Reproduce: `cd search && python whufft_best.py 5 12`.

**Cost model.** Real additions, subtractions and multiplications by a constant each cost 1,
*including* multiplications by 1/2. Negation and multiplication by ±1, ±i are free. This is
Johnson–Frigo's model; it is stricter than "shifts are free".

**How it is checked.** The program is generated as an explicit list of real operations
(`fftgen.Builder`); the count is the length of that list. It is run on random input and
compared with `numpy.fft.fft` (relative error ≤ 1e-15). With the new ingredient switched off
the same generator reproduces Johnson–Frigo's table exactly, which checks the counting.
**Not yet proved in Lean.**

**The construction.**
1. Write Johnson–Frigo's modified split radix in Alman–Rao's form: the input-side additions
   `x[4m+1] ± x[4m−1]` of all recursion levels come first and form Walsh–Hadamard blocks;
   the rest is plane rotations and butterflies. We also merge the size-2 base transform into
   the block, which doubles those blocks.
2. Compute each block of 8 or more points with one layer of the 20-operation step for
   (1/2)·H₈ (github.com/jacobalansussman/wht-fewer-operations, verified here in
   `FasterFft/Wht8.lean`) and ordinary butterflies for the remaining bits.
3. Never undo the halving. A block's outputs just carry an extra factor 2 in their
   Johnson–Frigo scale factor. Three of the four Johnson–Frigo node types (the top chain,
   S2, S4) already multiply every value they touch by a general constant, so they absorb
   the factor for free; the fourth (S) only needs its two quarter-size children to agree,
   which they do by symmetry. The only extra cost is at the few places where the original
   multiplication was by exactly 1.

Step 3 is the new part. Alman–Rao charge N operations per block to restore the scale, which
is why their algorithm only wins beyond about 2^48 points, and why a naive use of the
20-operation step only wins from 2^18.

**Caveats.**
- "Lowest in print" rests on a limited literature search (see docs/plan.md). Sergeev's 2017
  algorithm has a better leading constant than Johnson–Frigo but gives no exact counts.
- The asymptotic constant of this construction is 11/3 ≈ 3.667 (from Alman–Rao's Lemma 1.1
  with c = 5/6). The claimed o(N log N) results of autumn 2026 beat any constant in the
  limit, at sizes nobody can name.
- One layer per block was best in every case tried, even for 64-point blocks; two layers
  lose slightly to scale mismatches. Per-block (rather than per-size) choices are untried.

## Negative results

- **Scale factors alone do not help at small sizes.** A MILP over all real scale factors of
  conjugate-pair split radix (`gauge_milp.py`, proven optimal within the model) gives exactly
  the known counts at N = 8, 16, 32 (56, 168, 456).
- Local search over real per-component scale factors (`gauge_ls.py`) and complex scale
  factors (`gauge_c.py`), started from Johnson–Frigo, found nothing better at N = 64 or 256.
  The search is weak (from plain split radix it does not even rediscover Johnson–Frigo), so
  this is not evidence of optimality.
- SAT search for 8-point Walsh–Hadamard circuits (`slp_sat.py`) is too slow beyond 4 points.
