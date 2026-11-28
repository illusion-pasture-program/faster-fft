import FasterFft.Dft
import FasterFft.RealSlp
import FasterFft.ChebTab

/-!
# Checking that a real program computes the 64-point DFT

`DftOK p outs` is a decidable statement about the exact shadow run of `p`:
every output's linear form equals the DFT's, coefficient by coefficient in
`ℤ[η]`. `dft64_of_ok` turns it into a statement about `dft 64` over `ℂ`.

Inputs of the program are `Re x 0, Im x 0, Re x 1, Im x 1, …` (128 reals).
-/

namespace FasterFft

open Real

/-- `(2 cos (m θ), 2 cos ((m+1) θ))` for `θ = 2π/64`, by the three-term recurrence. -/
def chebPair : ℕ → K16 × K16
  | 0 => (⟨2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
          ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | m + 1 => ((chebPair m).2, ((chebPair m).2.mulX).sub (chebPair m).1)

def cheb (m : ℕ) : K16 := (chebPair m).1

theorem chebPair_eval (m : ℕ) :
    (chebPair m).1.eval = 2 * cos (m * (2 * π / 64)) ∧
    (chebPair m).2.eval = 2 * cos ((m + 1 : ℕ) * (2 * π / 64)) := by
  induction m with
  | zero =>
    constructor
    · simp [chebPair, K16.eval]
    · simp [chebPair, K16.eval, eta]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [chebPair, K16.eval_sub, K16.eval_mulX, ih.1, ih.2]
    have h1 := cos_add (((m + 1 : ℕ) : ℝ) * (2 * π / 64)) (2 * π / 64)
    have h2 := cos_sub (((m + 1 : ℕ) : ℝ) * (2 * π / 64)) (2 * π / 64)
    have e1 : ((m + 1 + 1 : ℕ) : ℝ) * (2 * π / 64)
        = ((m + 1 : ℕ) : ℝ) * (2 * π / 64) + 2 * π / 64 := by push_cast; ring
    have e2 : (m : ℝ) * (2 * π / 64)
        = ((m + 1 : ℕ) : ℝ) * (2 * π / 64) - 2 * π / 64 := by push_cast; ring
    rw [e1, e2, h1, h2]
    unfold eta
    ring

theorem cheb_eval (m : ℕ) : (cheb m).eval = 2 * cos (m * (2 * π / 64)) :=
  (chebPair_eval m).1

theorem chebTab_eq : chebTab = (List.range 64).map cheb := by decide +kernel

theorem chebTab_eval (m : ℕ) (hm : m < 64) :
    (chebTab.getD m K16.zero).eval = 2 * cos (m * (2 * π / 64)) := by
  rw [chebTab_eq]
  have : ((List.range 64).map cheb).getD m K16.zero = cheb m := by simp [List.getD, hm]
  rw [this, cheb_eval]

theorem cos_mod64 (a : ℕ) :
    cos (((a % 64 : ℕ) : ℝ) * (2 * π / 64)) = cos ((a : ℝ) * (2 * π / 64)) := by
  have h : (a : ℝ) = ((a % 64 : ℕ) : ℝ) + 64 * ((a / 64 : ℕ) : ℝ) := by
    have := Nat.mod_add_div a 64
    exact_mod_cast this.symm
  have e : (a : ℝ) * (2 * π / 64)
      = ((a % 64 : ℕ) : ℝ) * (2 * π / 64) + ((a / 64 : ℕ) : ℝ) * (2 * π) := by
    rw [h]; push_cast; ring
  rw [e, cos_add_nat_mul_two_pi]

theorem cos_shift48 (a : ℕ) :
    cos ((((a % 64 + 48) % 64 : ℕ) : ℝ) * (2 * π / 64)) = sin ((a : ℝ) * (2 * π / 64)) := by
  rw [cos_mod64 (a % 64 + 48)]
  have e : ((a % 64 + 48 : ℕ) : ℝ) * (2 * π / 64)
      = (((a % 64 : ℕ) : ℝ) * (2 * π / 64) - π / 2) + 2 * π := by push_cast; ring
  rw [e, cos_add_two_pi, cos_sub_pi_div_two]
  have h : (a : ℝ) = ((a % 64 : ℕ) : ℝ) + 64 * ((a / 64 : ℕ) : ℝ) := by
    have := Nat.mod_add_div a 64
    exact_mod_cast this.symm
  have e' : (a : ℝ) * (2 * π / 64)
      = ((a % 64 : ℕ) : ℝ) * (2 * π / 64) + ((a / 64 : ℕ) : ℝ) * (2 * π) := by
    rw [h]; push_cast; ring
  rw [e', sin_add_nat_mul_two_pi]

/-- Coefficient (times 2) of input `i` in `Re X k`. -/
def specReF (k i : ℕ) : K16 :=
  if i % 2 = 0 then chebTab.getD ((i / 2 * k) % 64) K16.zero
  else chebTab.getD (((i / 2 * k) % 64 + 48) % 64) K16.zero

/-- Coefficient (times 2) of input `i` in `Im X k`. -/
def specImF (k i : ℕ) : K16 :=
  if i % 2 = 0 then K16.smul (-1) (chebTab.getD (((i / 2 * k) % 64 + 48) % 64) K16.zero)
  else chebTab.getD ((i / 2 * k) % 64) K16.zero

def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- On the unit input `j`, output `k` is right.
`o = (position of Re, negated?, position of Im, negated?)`. -/
def colOK (outZ : List Node) (j k : ℕ) (o : ℕ × Bool × ℕ × Bool) : Bool :=
  decide ((outZ.getD o.1 (0, [])).2.map (K16.smul 2)
      = [K16.smul (sgn o.2.1 * 2 ^ (outZ.getD o.1 (0, [])).1) (specReF k j)]) &&
  decide ((outZ.getD o.2.2.1 (0, [])).2.map (K16.smul 2)
      = [K16.smul (sgn o.2.2.2 * 2 ^ (outZ.getD o.2.2.1 (0, [])).1) (specImF k j)])

/-- The exact shadow run of `p` on the unit input `j` succeeds and all 64
outputs are right. -/
def dftColOKspec (p : RProg) (outs : List (ℕ × Bool × ℕ × Bool)) (j : ℕ) : Bool :=
  match p.runZ (basisZ 128 j) with
  | none => false
  | some outZ => (List.range 64).all fun k => colOK outZ j k (outs.getD k (0, false, 0, false))

/-- The same check, arranged for the kernel (`RProg.runZr`, with forcing). -/
def dftColOK (p : RProg) (outs : List (ℕ × Bool × ℕ × Bool)) (j : ℕ) : Bool :=
  forceNodes (basisZ 128 j).reverse fun rev0 =>
    match p.runZr rev0 128 with
    | none => false
    | some rev =>
      forceNodes rev.reverse fun outZ =>
        (List.range 64).all fun k => colOK outZ j k (outs.getD k (0, false, 0, false))

theorem dftColOK_eq (p : RProg) (outs : List (ℕ × Bool × ℕ × Bool)) (j : ℕ) :
    dftColOK p outs j = dftColOKspec p outs j := by
  unfold dftColOK dftColOKspec
  simp only [forceNodes_eq]
  have hl : (basisZ 128 j).reverse.length = 128 := by simp [basisZ]
  have h := RProg.runZr_eq p (basisZ 128 j).reverse
  rw [hl, List.reverse_reverse] at h
  rw [h]
  cases p.runZ (basisZ 128 j) with
  | none => rfl
  | some outZ => simp

/-- `dftColOK` for the unit inputs `lo, …, lo + len - 1`. -/
def dftColsOK (p : RProg) (outs : List (ℕ × Bool × ℕ × Bool)) (lo len : ℕ) : Bool :=
  (List.range len).all fun t => dftColOK p outs (lo + t)

/-- The program is right on all 128 unit inputs. -/
def DftOK (p : RProg) (outs : List (ℕ × Bool × ℕ × Bool)) : Prop :=
  ∀ j < 128, dftColOK p outs j = true

theorem dftColsOK_mem {p : RProg} {outs : List (ℕ × Bool × ℕ × Bool)} {lo len : ℕ}
    (h : dftColsOK p outs lo len = true) (j : ℕ) (h1 : lo ≤ j) (h2 : j < lo + len) :
    dftColOK p outs j = true := by
  unfold dftColsOK at h
  rw [List.all_eq_true] at h
  have := h (j - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (j - lo) = j by omega] at this

/-- The signal as a function on `ℕ` (zero outside the range). -/
noncomputable def xN (x : Fin 64 → ℂ) (i : ℕ) : ℂ := if h : i < 64 then x ⟨i, h⟩ else 0

/-- The 128 real inputs: `Re x 0, Im x 0, Re x 1, …`. -/
noncomputable def inp (x : Fin 64 → ℂ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (xN x (i / 2)).re else (xN x (i / 2)).im

theorem sum_range_two_mul (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem specRe_sum (x : Fin 64 → ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range 128, (specReF k i).eval * inp x i
      = 2 * ∑ j ∈ Finset.range 64,
          (cos (((j * k : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).re
            + sin (((j * k : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).im) := by
  rw [show (128 : ℕ) = 2 * 64 by norm_num, sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have d1 : 2 * j / 2 = j := by omega
  have d2 : (2 * j + 1) / 2 = j := by omega
  have m1 : 2 * j % 2 = 0 := by omega
  have m2 : (2 * j + 1) % 2 = 1 := by omega
  simp only [specReF, inp, d1, d2, m1, m2, ite_true, one_ne_zero, ite_false]
  rw [chebTab_eval _ (Nat.mod_lt _ (by norm_num)), chebTab_eval _ (Nat.mod_lt _ (by norm_num)),
    cos_mod64, cos_shift48]
  ring

theorem specIm_sum (x : Fin 64 → ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range 128, (specImF k i).eval * inp x i
      = 2 * ∑ j ∈ Finset.range 64,
          (cos (((j * k : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).im
            - sin (((j * k : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).re) := by
  rw [show (128 : ℕ) = 2 * 64 by norm_num, sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have d1 : 2 * j / 2 = j := by omega
  have d2 : (2 * j + 1) / 2 = j := by omega
  have m1 : 2 * j % 2 = 0 := by omega
  have m2 : (2 * j + 1) % 2 = 1 := by omega
  simp only [specImF, inp, d1, d2, m1, m2, ite_true, one_ne_zero, ite_false, K16.eval_smul]
  rw [chebTab_eval _ (Nat.mod_lt _ (by norm_num)), chebTab_eval _ (Nat.mod_lt _ (by norm_num)),
    cos_shift48, cos_mod64]
  push_cast
  ring

theorem omega_pow (m : ℕ) :
    omega 64 ^ m = Complex.exp (((-((m : ℝ) * (2 * π / 64)) : ℝ) : ℂ) * Complex.I) := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem dft_re (x : Fin 64 → ℂ) (k : Fin 64) :
    (dft 64 x k).re = ∑ j ∈ Finset.range 64,
      (cos (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).re
        + sin (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).im) := by
  unfold dft
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun j =>
      cos (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).re
        + sin (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).im) 64]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : xN x j = x j := by simp [xN]
  rw [omega_pow, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hx,
    cos_neg, sin_neg]
  ring

theorem dft_im (x : Fin 64 → ℂ) (k : Fin 64) :
    (dft 64 x k).im = ∑ j ∈ Finset.range 64,
      (cos (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).im
        - sin (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).re) := by
  unfold dft
  rw [Complex.im_sum, ← Fin.sum_univ_eq_sum_range (fun j =>
      cos (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).im
        - sin (((j * k.val : ℕ) : ℝ) * (2 * π / 64)) * (xN x j).re) 64]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : xN x j = x j := by simp [xN]
  rw [omega_pow, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hx,
    cos_neg, sin_neg]
  ring


/-- One output component on one unit input: from the shadow equality to the real value. -/
theorem col_value (p : RProg) (j : ℕ) (outZ : List Node)
    (hrun : p.runZ (basisZ 128 j) = some outZ) (pos : ℕ) (neg : Bool) (F : K16)
    (hF : (outZ.getD pos (0, [])).2.map (K16.smul 2)
      = [K16.smul (sgn neg * 2 ^ (outZ.getD pos (0, [])).1) F]) :
    (sgn neg : ℝ) * (p.run (basisIn 128 j)).getD pos 0 = F.eval / 2 := by
  have key := RProg.run_sound_basis p 128 j outZ hrun pos
  have h2 := congrArg (fun f => linR f [1]) hF
  beta_reduce at h2
  have hr : ∀ (z : ℤ), linR [K16.smul z F] [1] = (z : ℝ) * F.eval := by
    intro z; simp [linR, K16.eval_smul]
  rw [linR_map _ (2 : ℝ) (fun a => by rw [K16.eval_smul]; push_cast; ring), hr, ← key] at h2
  set E := (outZ.getD pos (0, [])).1
  set val := (p.run (basisIn 128 j)).getD pos 0
  have hE : (2 : ℝ) ^ E ≠ 0 := by positivity
  have hs : (sgn neg : ℝ) * (sgn neg : ℝ) = 1 := by
    unfold sgn; split <;> norm_num
  push_cast at h2
  have h4 : (2 : ℝ) ^ E * (2 * val - sgn neg * F.eval) = 0 := by
    linear_combination h2
  have h5 := (mul_eq_zero.mp h4).resolve_left hE
  linear_combination ((sgn neg : ℝ) / 2) * h5 + (F.eval / 2) * hs

theorem dftColOK_unpack {p : RProg} {outs : List (ℕ × Bool × ℕ × Bool)} {j : ℕ}
    (h : dftColOK p outs j = true) (k : ℕ) (hk : k < 64) :
    (sgn (outs.getD k (0, false, 0, false)).2.1 : ℝ)
        * (p.run (basisIn 128 j)).getD (outs.getD k (0, false, 0, false)).1 0
      = (specReF k j).eval / 2 ∧
    (sgn (outs.getD k (0, false, 0, false)).2.2.2 : ℝ)
        * (p.run (basisIn 128 j)).getD (outs.getD k (0, false, 0, false)).2.2.1 0
      = (specImF k j).eval / 2 := by
  rw [dftColOK_eq] at h
  unfold dftColOKspec at h
  cases hrun : p.runZ (basisZ 128 j) with
  | none => simp [hrun] at h
  | some outZ =>
    simp only [hrun] at h
    rw [List.all_eq_true] at h
    have hk' := h k (List.mem_range.mpr hk)
    unfold colOK at hk'
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hk'
    exact ⟨col_value p j outZ hrun _ _ _ hk'.1, col_value p j outZ hrun _ _ _ hk'.2⟩

/-- One output component on a general input, by linearity. -/
theorem out_value (p : RProg) (x : Fin 64 → ℂ) (pos : ℕ) (neg : Bool) (F : ℕ → K16)
    (hcol : ∀ j < 128, (sgn neg : ℝ) * (p.run (basisIn 128 j)).getD pos 0 = (F j).eval / 2) :
    (sgn neg : ℝ) * (p.run ((List.range 128).map (inp x))).getD pos 0
      = (∑ i ∈ Finset.range 128, (F i).eval * inp x i) / 2 := by
  rw [RProg.run_eq_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := hcol j (Finset.mem_range.mp hj)
  linear_combination (inp x j) * this

/-- **A program that passes the exact check computes the 64-point DFT.** -/
theorem dft64_of_ok (p : RProg) (outs : List (ℕ × Bool × ℕ × Bool)) (h : DftOK p outs)
    (x : Fin 64 → ℂ) (k : Fin 64) :
    (⟨(sgn (outs.getD k (0, false, 0, false)).2.1 : ℝ)
        * (p.run ((List.range 128).map (inp x))).getD (outs.getD k (0, false, 0, false)).1 0,
      (sgn (outs.getD k (0, false, 0, false)).2.2.2 : ℝ)
        * (p.run ((List.range 128).map (inp x))).getD (outs.getD k (0, false, 0, false)).2.2.1 0⟩
      : ℂ) = dft 64 x k := by
  apply Complex.ext
  · dsimp only
    rw [out_value p x _ _ (specReF k) (fun j hj => (dftColOK_unpack (h j hj) k k.2).1),
      specRe_sum, dft_re]
    ring
  · dsimp only
    rw [out_value p x _ _ (specImF k) (fun j hj => (dftColOK_unpack (h j hj) k k.2).2),
      specIm_sum, dft_im]
    ring

end FasterFft
