import Mathlib

/-!
# The discrete Fourier transform (reference definition)

The naive O(n²) DFT over `ℂ`. This is the specification every fast
algorithm in this repo is proved equal to.

`X k = ∑ j, x j * ω ^ (j * k)` with `ω = exp (-2πi / n)`.
-/

namespace FasterFft

open Complex

/-- The primitive `n`-th root of unity used by the forward transform. -/
noncomputable def omega (n : ℕ) : ℂ := exp (-2 * Real.pi * I / n)

/-- Naive DFT of a length-`n` signal. -/
noncomputable def dft (n : ℕ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun k => ∑ j : Fin n, x j * omega n ^ (j.val * k.val)

/-- Sanity check: the DFT of the zero signal is zero. -/
theorem dft_zero (n : ℕ) : dft n (fun _ => 0) = fun _ => 0 := by
  funext k
  simp [dft]

end FasterFft
