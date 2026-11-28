import Mathlib

/-!
# Linear straight-line programs and their cost

A `Prog` is a list of arithmetic operations. Each operation reads earlier
values (the inputs first, then the results of earlier operations, in order)
and appends one new value.

Cost model (the one used by Alman–Rao, STOC'23): every addition, subtraction
and halving costs 1. `Prog.cost` is just the number of operations.

Two semantics:

* `Prog.run` : the real meaning, over any `ℚ`-module `V` (so the values can be
  numbers or whole blocks of numbers).
* `Prog.runZ` : a computable shadow that tracks, for every value, its integer
  coefficient row with respect to the inputs, scaled by `2 ^ f`.

`Prog.run_sound` says the shadow is right, so a claim "this program computes
this matrix" is reduced to a finite computation the kernel can check
(`decide`), with no trust in whatever search produced the program.
-/

namespace FasterFft

/-- One arithmetic operation on earlier values (referred to by position). -/
inductive Op where
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | half (i : ℕ)
  deriving DecidableEq, Repr

/-- A straight-line program. -/
abbrev Prog := List Op

/-- Number of arithmetic operations. -/
def Prog.cost (p : Prog) : ℕ := p.length

section Sem

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The value an operation produces from the values so far. -/
def Op.eval (st : List V) : Op → V
  | .add i j => st.getD i 0 + st.getD j 0
  | .sub i j => st.getD i 0 - st.getD j 0
  | .half i => (2⁻¹ : ℚ) • st.getD i 0

/-- Run a program: each operation appends its result to the list of values. -/
def Prog.run : Prog → List V → List V
  | [], st => st
  | op :: p, st => Prog.run p (st ++ [op.eval st])

end Sem

/-! ## Integer shadow semantics -/

/-- Coefficient row produced by an operation, or `none` if it is ill-formed
(index out of range, or halving something odd). -/
def Op.evalZ (st : List (List ℤ)) : Op → Option (List ℤ)
  | .add i j =>
    match st[i]?, st[j]? with
    | some a, some b =>
      if a.length = b.length then some (List.zipWith (· + ·) a b) else none
    | _, _ => none
  | .sub i j =>
    match st[i]?, st[j]? with
    | some a, some b =>
      if a.length = b.length then some (List.zipWith (· - ·) a b) else none
    | _, _ => none
  | .half i =>
    match st[i]? with
    | some a => if a.all (fun z => z % 2 == 0) then some (a.map (· / 2)) else none
    | none => none

/-- Run a program on coefficient rows. -/
def Prog.runZ : Prog → List (List ℤ) → Option (List (List ℤ))
  | [], st => some st
  | op :: p, st =>
    match op.evalZ st with
    | some r => Prog.runZ p (st ++ [r])
    | none => none

/-- Initial rows: input `k` is `2 ^ f` times the `k`-th unit vector. -/
def initZ (m f : ℕ) : List (List ℤ) :=
  (List.range m).map fun k => (List.range m).map fun y => if y = k then 2 ^ f else 0

/-- `p.Computes m f outs M`: started on `m` inputs, the values at positions
`outs` have coefficient rows `M` (scaled by `2 ^ f`). Decidable. -/
def Prog.Computes (p : Prog) (m f : ℕ) (outs : List ℕ) (M : List (List ℤ)) : Prop :=
  (p.runZ (initZ m f)).map (fun st => outs.map fun o => st.getD o []) = some M

instance (p : Prog) (m f : ℕ) (outs : List ℕ) (M : List (List ℤ)) :
    Decidable (p.Computes m f outs M) := by
  unfold Prog.Computes; infer_instance

/-! ## Soundness of the shadow -/

section Sound

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The linear combination of the inputs `v` with coefficient row `c`. -/
def lin {m : ℕ} (c : List ℤ) (v : Fin m → V) : V :=
  ∑ y : Fin m, c.getD y 0 • v y

theorem getD_zipWith_add (a b : List ℤ) (h : a.length = b.length) (n : ℕ) :
    (List.zipWith (· + ·) a b).getD n 0 = a.getD n 0 + b.getD n 0 := by
  induction a generalizing b n with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases n with
      | zero => simp
      | succ n => simpa using ih ys (by simpa using h) n

theorem getD_zipWith_sub (a b : List ℤ) (h : a.length = b.length) (n : ℕ) :
    (List.zipWith (· - ·) a b).getD n 0 = a.getD n 0 - b.getD n 0 := by
  induction a generalizing b n with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases n with
      | zero => simp
      | succ n => simpa using ih ys (by simpa using h) n

theorem getD_half (a : List ℤ) (h : a.all (fun z => z % 2 == 0) = true) (n : ℕ) :
    a.getD n 0 = 2 * (a.map (· / 2)).getD n 0 := by
  induction a generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases n with
    | zero => simp; omega
    | succ n => simpa using ih h.2 n

omit [Module ℚ V] in
theorem lin_add {m : ℕ} (a b : List ℤ) (h : a.length = b.length) (v : Fin m → V) :
    lin (List.zipWith (· + ·) a b) v = lin a v + lin b v := by
  simp only [lin, getD_zipWith_add a b h, add_smul, Finset.sum_add_distrib]

omit [Module ℚ V] in
theorem lin_sub {m : ℕ} (a b : List ℤ) (h : a.length = b.length) (v : Fin m → V) :
    lin (List.zipWith (· - ·) a b) v = lin a v - lin b v := by
  simp only [lin, getD_zipWith_sub a b h, sub_smul, Finset.sum_sub_distrib]

theorem lin_half {m : ℕ} (a : List ℤ) (h : a.all (fun z => z % 2 == 0) = true)
    (v : Fin m → V) : lin a v = (2 : ℚ) • lin (a.map (· / 2)) v := by
  simp only [lin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [getD_half a h y, mul_smul]
  rw [← Int.cast_smul_eq_zsmul ℚ (2 : ℤ)]
  norm_num

omit [Module ℚ V] in
theorem lin_nil {m : ℕ} (v : Fin m → V) : lin [] v = 0 := by simp [lin]

/-- The invariant linking the two semantics. -/
def Inv {m : ℕ} (f : ℕ) (v : Fin m → V) (stZ : List (List ℤ)) (st : List V) : Prop :=
  stZ.length = st.length ∧ ∀ i, (2 ^ f : ℚ) • st.getD i 0 = lin (stZ.getD i []) v

theorem getD_of_getElem? {α : Type*} {l : List α} {i : ℕ} {a d : α} (h : l[i]? = some a) :
    l.getD i d = a := by
  simp [List.getD, h]

theorem Op.eval_sound {m : ℕ} (f : ℕ) (v : Fin m → V) (stZ : List (List ℤ)) (st : List V)
    (hinv : Inv f v stZ st) (op : Op) (r : List ℤ) (h : op.evalZ stZ = some r) :
    (2 ^ f : ℚ) • op.eval st = lin r v := by
  obtain ⟨_, hv⟩ := hinv
  cases op with
  | add i j =>
    simp only [Op.evalZ] at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i hl
        cases h
        rw [Op.eval, smul_add, hv i, hv j, getD_of_getElem? ha, getD_of_getElem? hb,
          lin_add a b hl]
      · cases h
    · cases h
  | sub i j =>
    simp only [Op.evalZ] at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i hl
        cases h
        rw [Op.eval, smul_sub, hv i, hv j, getD_of_getElem? ha, getD_of_getElem? hb,
          lin_sub a b hl]
      · cases h
    · cases h
  | half i =>
    simp only [Op.evalZ] at h
    split at h
    · rename_i a ha
      split at h
      · rename_i hall
        cases h
        rw [Op.eval, smul_comm, hv i, getD_of_getElem? ha, lin_half a hall, smul_smul]
        norm_num
      · cases h
    · cases h

theorem Inv.snoc {m : ℕ} {f : ℕ} {v : Fin m → V} {stZ : List (List ℤ)} {st : List V}
    (hinv : Inv f v stZ st) {r : List ℤ} {x : V} (hx : (2 ^ f : ℚ) • x = lin r v) :
    Inv f v (stZ ++ [r]) (st ++ [x]) := by
  obtain ⟨hl, hv⟩ := hinv
  refine ⟨by simp [hl], fun i => ?_⟩
  rcases lt_trichotomy i st.length with hi | hi | hi
  · have hi' : i < stZ.length := hl ▸ hi
    have := hv i
    simpa [List.getD, List.getElem?_append_left hi, List.getElem?_append_left hi'] using this
  · subst hi
    have h1 : (st ++ [x]).getD st.length 0 = x := by simp [List.getD]
    have h2 : (stZ ++ [r]).getD st.length [] = r := by simp [List.getD, ← hl]
    rw [h1, h2, hx]
  · have e1 : (st ++ [x])[i]? = none :=
      List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
    have e2 : (stZ ++ [r])[i]? = none :=
      List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
    have h1 : (st ++ [x]).getD i 0 = 0 := by simp [List.getD, e1]
    have h2 : (stZ ++ [r]).getD i [] = [] := by simp [List.getD, e2]
    rw [h1, h2, lin_nil, smul_zero]

theorem Prog.run_inv {m : ℕ} (f : ℕ) (v : Fin m → V) (p : Prog) :
    ∀ (stZ : List (List ℤ)) (st : List V), Inv f v stZ st →
      ∀ outZ, p.runZ stZ = some outZ → Inv f v outZ (p.run st) := by
  induction p with
  | nil =>
    intro stZ st hinv outZ h
    simp only [Prog.runZ, Option.some.injEq] at h
    subst h
    exact hinv
  | cons op p ih =>
    intro stZ st hinv outZ h
    simp only [Prog.runZ] at h
    split at h
    · rename_i r hr
      exact ih _ _ (hinv.snoc (Op.eval_sound f v stZ st hinv op r hr)) outZ h
    · cases h

theorem inv_init {m : ℕ} (f : ℕ) (v : Fin m → V) : Inv f v (initZ m f) (List.ofFn v) := by
  refine ⟨by simp [initZ], fun i => ?_⟩
  by_cases hi : i < m
  · have h1 : (List.ofFn v).getD i 0 = v ⟨i, hi⟩ := by simp [List.getD, hi]
    have h2 : (initZ m f).getD i [] =
        (List.range m).map fun y => if y = i then (2 : ℤ) ^ f else 0 := by
      simp [initZ, List.getD, hi]
    rw [h1, h2, lin]
    have : ∀ y : Fin m, ((List.range m).map fun y => if y = i then (2 : ℤ) ^ f else 0).getD y 0
        = if (y : ℕ) = i then (2 : ℤ) ^ f else 0 := by
      intro y; simp [List.getD, y.2]
    simp only [this]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [ite_true]
      rw [← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    · intro y _ hy
      have : (y : ℕ) ≠ i := fun h => hy (Fin.ext h)
      simp [this]
    · simp
  · have h1 : (List.ofFn v).getD i 0 = 0 := by simp [List.getD, hi]
    have h2 : (initZ m f).getD i [] = [] := by simp [initZ, List.getD, hi]
    rw [h1, h2, lin_nil, smul_zero]

/-- **Soundness.** If the integer shadow says `p` computes rows `M` at
positions `outs`, then for any inputs `v` (numbers or vectors), output `x`
of the real run is the linear combination of the inputs with coefficients
`M[x]`, up to the fixed scale `2 ^ f`. -/
theorem Prog.run_sound {m f : ℕ} {p : Prog} {outs : List ℕ} {M : List (List ℤ)}
    (h : p.Computes m f outs M) (v : Fin m → V) (x : ℕ) (hx : x < outs.length) :
    (2 ^ f : ℚ) • (p.run (List.ofFn v)).getD (outs.getD x 0) 0
      = ∑ y : Fin m, (M.getD x []).getD y 0 • v y := by
  unfold Prog.Computes at h
  cases hrun : p.runZ (initZ m f) with
  | none => simp [hrun] at h
  | some outZ =>
    simp only [hrun, Option.map_some, Option.some.injEq] at h
    have hinv := Prog.run_inv f v p _ _ (inv_init f v) outZ hrun
    rw [hinv.2, ← h]
    have : (outs.map fun o => outZ.getD o []).getD x [] = outZ.getD (outs.getD x 0) [] := by
      simp [List.getD, hx]
    rw [this, lin]

end Sound

end FasterFft
