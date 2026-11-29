# faster-fft

This project generates fast Fourier transform (FFT) circuits for the complex discrete Fourier transform (DFT) and counts their real arithmetic operations. Its 64-point circuit computes the DFT in **1,140 operations**, 12 fewer than the Johnson–Frigo modified split-radix FFT. Lean proves both the count and correctness for every complex input at this size. For powers of two from 128 through 4,096, the generator counts the operations and checks the output numerically against NumPy.

## Where the savings come from

The generator groups input additions from several split-radix stages into Walsh–Hadamard transforms. Inside these blocks, a 20-operation circuit computes half of an eight-point Walsh–Hadamard transform. Later FFT stages absorb the factor of two into constants they already use. At 64 points this saves 40 additions and introduces 28 multiplications, for a net saving of 12 operations.

Each real addition, subtraction, or multiplication by a nontrivial constant costs one operation, including multiplication by one half. Sign changes and multiplication by ±1 or ±i are free. The table measures arithmetic cost. Runtime on a particular processor is a separate question.

| DFT size | Johnson–Frigo | This project | Operations saved |
| ---: | ---: | ---: | ---: |
| 32 | 456 | 456 | 0 |
| 64 | 1,152 | 1,140 | 12 |
| 128 | 2,792 | 2,736 | 56 |
| 256 | 6,552 | 6,384 | 168 |
| 512 | 15,048 | 14,644 | 404 |
| 1,024 | 33,968 | 33,068 | 900 |
| 2,048 | 75,688 | 73,784 | 1,904 |
| 4,096 | 166,856 | 162,920 | 3,936 |

## Reproduce the counts

From the repository root, use Python 3 with NumPy to generate the 64-point circuit and check it with exact arithmetic.

```sh
python -m pip install numpy
python search/exact_gen.py 64
```

Look for `adds=872 muls=268 total=1140` and `exact replay: PASS`.

To reproduce the full table, run the following from the repository root. The two arguments are the smallest and largest base-2 exponents, inclusive.

```sh
cd search
python -c "from pathlib import Path; Path('results').mkdir(exist_ok=True)"
python whufft_best.py 5 12
```

The search first checks that disabling the Walsh–Hadamard substitution recovers the Johnson–Frigo count. It then tries the available layer counts for each block size, checks the lowest-cost candidate against `numpy.fft.fft`, and writes the counts and layer choices to `search/results/whufft_best.json`.

## Check the Lean proof

With Git and the Lean toolchain manager (`elan`) installed, run these commands from the repository root. The project pins Lean and Mathlib to **v4.36.0**. Lake stores dependencies in `../tools/lean-packages/v4.36.0`, so the parent directory must allow writes on a fresh checkout.

```sh
lake exe cache get
lake build
```

The two headline theorems are `fft64_cost` and `fft64_correct`. The correctness proof checks all 128 real and imaginary basis inputs with exact coefficients, then uses linearity to cover every complex input. [Theorem statements](FasterFft/Fft64.lean) · [DFT definition](FasterFft/Dft.lean)

After building, run `powershell -File scripts/proof-debt.ps1` to scan for proof placeholders and audit the axioms used by the headline theorems. A successful run ends with `proof-debt: OK`.

## Further reading

- [Paper (PDF)](paper/fft-opcount.pdf) — the construction, operation counts, and proof.
- [Results and literature comparison](docs/results.md) — published baselines, limits of the comparison, and search experiments.
- [Circuit generator](search/whufft.py) — the split-radix recursion and Walsh–Hadamard substitutions.
- [64-point circuit](FasterFft/Fft64Prog.lean) — the generated straight-line program with exact constants and output indices.
