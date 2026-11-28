import Mathlib

/-!
# Real straight-line programs with algebraic constants

Programs over the reals whose operations are `add`, `sub`, and multiplication
by a fixed constant. Constants live in the field `ℚ(η)`, `η = 2 cos (2π/64)`,
and are written exactly, as `(∑ⱼ cⱼ ηʲ) / 2ᵉ` with integer `cⱼ`.

`RProg.cost` counts every operation as 1 (Johnson–Frigo's model: every real
addition, subtraction and multiplication by a constant, including by 1/2).

As in `Slp.lean` there are two semantics: the real one (`RProg.run`, over `ℝ`)
and a computable shadow (`RProg.runZ`) that tracks each value as an exact linear
form in the inputs with coefficients in `ℤ[η]`. `RProg.run_sound` links them,
so correctness of a concrete program is a finite computation for the kernel.
-/

namespace FasterFft

open Real

/-- `η = 2 cos (2π/64)`. -/
noncomputable def eta : ℝ := 2 * cos (2 * π / 64)

theorem two_cos_double (x : ℝ) : 2 * cos (2 * x) = (2 * cos x) ^ 2 - 2 := by
  rw [cos_two_mul]; ring

/-- `η` is a root of `(((x²-2)²-2)²-2)²-2`, written out. -/
theorem eta16 : eta ^ 16 = 16 * eta ^ 14 - 104 * eta ^ 12 + 352 * eta ^ 10 - 660 * eta ^ 8
    + 672 * eta ^ 6 - 336 * eta ^ 4 + 64 * eta ^ 2 - 2 := by
  have hA := two_cos_double (2 * π / 64)
  have hB := two_cos_double (2 * (2 * π / 64))
  have hC := two_cos_double (2 * (2 * (2 * π / 64)))
  have hD := two_cos_double (2 * (2 * (2 * (2 * π / 64))))
  have h0 : cos (2 * (2 * (2 * (2 * (2 * π / 64))))) = 0 := by
    have : 2 * (2 * (2 * (2 * (2 * π / 64)))) = π / 2 := by ring
    rw [this, cos_pi_div_two]
  rw [h0, hC, hB, hA] at hD
  have : ((((eta ^ 2 - 2) ^ 2 - 2) ^ 2 - 2) ^ 2 - 2) = 0 := by
    unfold eta; linarith
  linear_combination this

/-- An element `∑ⱼ aⱼ ηʲ` of `ℤ[η]`, `j < 16`. -/
structure K16 where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ)
  deriving DecidableEq, Repr

namespace K16

def zero : K16 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def one : K16 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add (a b : K16) : K16 :=
  ⟨a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3, a.a4 + b.a4, a.a5 + b.a5,
   a.a6 + b.a6, a.a7 + b.a7, a.a8 + b.a8, a.a9 + b.a9, a.a10 + b.a10, a.a11 + b.a11,
   a.a12 + b.a12, a.a13 + b.a13, a.a14 + b.a14, a.a15 + b.a15⟩

def sub (a b : K16) : K16 :=
  ⟨a.a0 - b.a0, a.a1 - b.a1, a.a2 - b.a2, a.a3 - b.a3, a.a4 - b.a4, a.a5 - b.a5,
   a.a6 - b.a6, a.a7 - b.a7, a.a8 - b.a8, a.a9 - b.a9, a.a10 - b.a10, a.a11 - b.a11,
   a.a12 - b.a12, a.a13 - b.a13, a.a14 - b.a14, a.a15 - b.a15⟩

def smul (z : ℤ) (a : K16) : K16 :=
  ⟨z * a.a0, z * a.a1, z * a.a2, z * a.a3, z * a.a4, z * a.a5, z * a.a6, z * a.a7,
   z * a.a8, z * a.a9, z * a.a10, z * a.a11, z * a.a12, z * a.a13, z * a.a14, z * a.a15⟩

/-- Multiplication by `η`, reduced with `eta16`. -/
def mulX (a : K16) : K16 :=
  ⟨-2 * a.a15, a.a0, a.a1 + 64 * a.a15, a.a2, a.a3 - 336 * a.a15, a.a4,
   a.a5 + 672 * a.a15, a.a6, a.a7 - 660 * a.a15, a.a8, a.a9 + 352 * a.a15, a.a10,
   a.a11 - 104 * a.a15, a.a12, a.a13 + 16 * a.a15, a.a14⟩

/-- The real number an element stands for. -/
noncomputable def eval (a : K16) : ℝ :=
  a.a0 + a.a1 * eta + a.a2 * eta ^ 2 + a.a3 * eta ^ 3 + a.a4 * eta ^ 4 + a.a5 * eta ^ 5
    + a.a6 * eta ^ 6 + a.a7 * eta ^ 7 + a.a8 * eta ^ 8 + a.a9 * eta ^ 9 + a.a10 * eta ^ 10
    + a.a11 * eta ^ 11 + a.a12 * eta ^ 12 + a.a13 * eta ^ 13 + a.a14 * eta ^ 14
    + a.a15 * eta ^ 15

@[simp] theorem eval_zero : zero.eval = 0 := by simp [eval, zero]
@[simp] theorem eval_one : one.eval = 1 := by simp [eval, one]

theorem eval_add (a b : K16) : (a.add b).eval = a.eval + b.eval := by
  simp only [eval, add]; push_cast; ring

theorem eval_sub (a b : K16) : (a.sub b).eval = a.eval - b.eval := by
  simp only [eval, sub]; push_cast; ring

theorem eval_smul (z : ℤ) (a : K16) : (smul z a).eval = z * a.eval := by
  simp only [eval, smul]; push_cast; ring

theorem eval_mulX (a : K16) : a.mulX.eval = eta * a.eval := by
  simp only [eval, mulX]; push_cast
  linear_combination (-(a.a15 : ℝ)) * eta16

end K16

/-! ### Forcing

The kernel evaluates lazily and does not share work between copies of an
unevaluated term. `force x k` is just `k x`, but written as a match on `x`,
so the kernel must compute `x` to a literal first and passes that literal on. -/

def forceNat {α : Sort*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp] theorem forceNat_eq {α : Sort*} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

def forceInt {α : Sort*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => forceNat n fun m => k (.ofNat m)
  | .negSucc n => forceNat n fun m => k (.negSucc m)

@[simp] theorem forceInt_eq {α : Sort*} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> simp [forceInt]

namespace K16

def force {α : Sort*} (a : K16) (k : K16 → α) : α :=
  forceInt a.a0 fun x0 => forceInt a.a1 fun x1 => forceInt a.a2 fun x2 =>
  forceInt a.a3 fun x3 => forceInt a.a4 fun x4 => forceInt a.a5 fun x5 =>
  forceInt a.a6 fun x6 => forceInt a.a7 fun x7 => forceInt a.a8 fun x8 =>
  forceInt a.a9 fun x9 => forceInt a.a10 fun x10 => forceInt a.a11 fun x11 =>
  forceInt a.a12 fun x12 => forceInt a.a13 fun x13 => forceInt a.a14 fun x14 =>
  forceInt a.a15 fun x15 =>
    k ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩

@[simp] theorem force_eq {α : Sort*} (a : K16) (k : K16 → α) : a.force k = k a := by
  cases a; simp [force]

/-- Multiply `a` by the polynomial with coefficient list `cs` (lowest first). -/
def hornerMul : List ℤ → K16 → K16
  | [], _ => zero
  | x :: xs, a => (hornerMul xs a).force fun b => (smul x a).add b.mulX

end K16

/-- The real number `∑ⱼ cⱼ ηʲ` for a coefficient list (lowest first). -/
noncomputable def evalL : List ℤ → ℝ
  | [] => 0
  | x :: xs => x + eta * evalL xs

theorem K16.eval_hornerMul (cs : List ℤ) (a : K16) :
    (K16.hornerMul cs a).eval = evalL cs * a.eval := by
  induction cs with
  | nil => simp [K16.hornerMul, evalL]
  | cons x xs ih =>
    simp only [K16.hornerMul, K16.force_eq, evalL, K16.eval_add, K16.eval_smul, K16.eval_mulX,
      ih]
    ring

/-! ## Programs -/

/-- One real operation on earlier values (referred to by position).
`mul e c i` multiplies value `i` by the constant `(∑ⱼ cⱼ ηʲ) / 2ᵉ`. -/
inductive ROp where
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (e : ℕ) (c : List ℤ) (i : ℕ)
  deriving DecidableEq, Repr

abbrev RProg := List ROp

/-- Number of real operations. -/
def RProg.cost (p : RProg) : ℕ := p.length

noncomputable def ROp.eval (st : List ℝ) : ROp → ℝ
  | .add i j => st.getD i 0 + st.getD j 0
  | .sub i j => st.getD i 0 - st.getD j 0
  | .mul e c i => evalL c / 2 ^ e * st.getD i 0

noncomputable def RProg.run : RProg → List ℝ → List ℝ
  | [], st => st
  | op :: p, st => RProg.run p (st ++ [op.eval st])

/-! ## Shadow semantics: exact linear forms -/

/-- Coefficients of a linear form in the inputs. -/
abbrev Form := List K16

def scaleForm (s : ℕ) (f : Form) : Form :=
  if s = 0 then f else f.map (K16.smul (2 ^ s))

/-- A node of the shadow: `(E, f)` means `2ᴱ · value = f(inputs)`. -/
abbrev Node := ℕ × Form

def ROp.evalZ (st : List Node) : ROp → Option Node
  | .add i j =>
    match st[i]?, st[j]? with
    | some (e1, f1), some (e2, f2) =>
      if f1.length = f2.length then
        some (max e1 e2,
          List.zipWith K16.add (scaleForm (max e1 e2 - e1) f1) (scaleForm (max e1 e2 - e2) f2))
      else none
    | _, _ => none
  | .sub i j =>
    match st[i]?, st[j]? with
    | some (e1, f1), some (e2, f2) =>
      if f1.length = f2.length then
        some (max e1 e2,
          List.zipWith K16.sub (scaleForm (max e1 e2 - e1) f1) (scaleForm (max e1 e2 - e2) f2))
      else none
    | _, _ => none
  | .mul e c i =>
    match st[i]? with
    | some (e1, f1) =>
      some (e1 + e, f1.map fun a => if a = K16.zero then K16.zero else K16.hornerMul c a)
    | none => none

def RProg.runZ : RProg → List Node → Option (List Node)
  | [], st => some st
  | op :: p, st =>
    match op.evalZ st with
    | some r => RProg.runZ p (st ++ [r])
    | none => none

/-- Input `k` of `n`: the form that picks out input `k`. -/
def initZ' (n : ℕ) : List Node :=
  (List.range n).map fun k => (0, (List.range n).map fun y => if y = k then K16.one else K16.zero)

/-- Value of a form on concrete inputs. -/
noncomputable def linR (f : Form) (v : List ℝ) : ℝ :=
  (List.zipWith (fun a x => a.eval * x) f v).sum

theorem linR_nil (v : List ℝ) : linR [] v = 0 := by simp [linR]

theorem linR_add (f g : Form) (h : f.length = g.length) (v : List ℝ) :
    linR (List.zipWith K16.add f g) v = linR f v + linR g v := by
  induction f generalizing g v with
  | nil => cases g <;> simp_all [linR]
  | cons a f ih =>
    cases g with
    | nil => simp at h
    | cons b g =>
      cases v with
      | nil => simp [linR]
      | cons x v =>
        have := ih g (by simpa using h) v
        simp only [linR, List.zipWith_cons_cons, List.sum_cons, K16.eval_add] at this ⊢
        rw [this]; ring

theorem linR_sub (f g : Form) (h : f.length = g.length) (v : List ℝ) :
    linR (List.zipWith K16.sub f g) v = linR f v - linR g v := by
  induction f generalizing g v with
  | nil => cases g <;> simp_all [linR]
  | cons a f ih =>
    cases g with
    | nil => simp at h
    | cons b g =>
      cases v with
      | nil => simp [linR]
      | cons x v =>
        have := ih g (by simpa using h) v
        simp only [linR, List.zipWith_cons_cons, List.sum_cons, K16.eval_sub] at this ⊢
        rw [this]; ring

theorem linR_map (φ : K16 → K16) (c : ℝ) (hφ : ∀ a, (φ a).eval = c * a.eval)
    (f : Form) (v : List ℝ) : linR (f.map φ) v = c * linR f v := by
  induction f generalizing v with
  | nil => simp [linR]
  | cons a f ih =>
    cases v with
    | nil => simp [linR]
    | cons x v =>
      have := ih v
      simp only [linR, List.map_cons, List.zipWith_cons_cons, List.sum_cons, hφ] at this ⊢
      rw [this]; ring

theorem linR_scale (s : ℕ) (f : Form) (v : List ℝ) :
    linR (scaleForm s f) v = 2 ^ s * linR f v := by
  unfold scaleForm
  split
  · rename_i h; subst h; simp
  · exact linR_map _ _ (fun a => by rw [K16.eval_smul]; push_cast; ring) f v

theorem scaleForm_length (s : ℕ) (f : Form) : (scaleForm s f).length = f.length := by
  unfold scaleForm; split <;> simp

/-- The invariant linking the two semantics. -/
def RInv (v : List ℝ) (stZ : List Node) (st : List ℝ) : Prop :=
  stZ.length = st.length ∧
    ∀ i, (2 : ℝ) ^ (stZ.getD i (0, [])).1 * st.getD i 0 = linR (stZ.getD i (0, [])).2 v

theorem getD_of_getElem?' {α : Type*} {l : List α} {i : ℕ} {a d : α} (h : l[i]? = some a) :
    l.getD i d = a := by
  simp [List.getD, h]

theorem ROp.eval_sound (v : List ℝ) (stZ : List Node) (st : List ℝ) (hinv : RInv v stZ st)
    (op : ROp) (r : Node) (h : op.evalZ stZ = some r) :
    (2 : ℝ) ^ r.1 * op.eval st = linR r.2 v := by
  obtain ⟨_, hv⟩ := hinv
  cases op with
  | add i j =>
    simp only [ROp.evalZ] at h
    split at h
    · rename_i e1 f1 e2 f2 ha hb
      split at h
      · rename_i hl
        cases h
        have h1 := hv i
        have h2 := hv j
        rw [getD_of_getElem?' ha] at h1
        rw [getD_of_getElem?' hb] at h2
        simp only at h1 h2 ⊢
        rw [linR_add _ _ (by simp [scaleForm_length, hl]), linR_scale, linR_scale, ← h1, ← h2,
          ROp.eval]
        have e1' : (2 : ℝ) ^ (max e1 e2) = 2 ^ (max e1 e2 - e1) * 2 ^ e1 := by
          rw [← pow_add]; congr 1; omega
        have e2' : (2 : ℝ) ^ (max e1 e2) = 2 ^ (max e1 e2 - e2) * 2 ^ e2 := by
          rw [← pow_add]; congr 1; omega
        rw [mul_add]
        nth_rewrite 1 [e1']
        nth_rewrite 1 [e2']
        ring
      · cases h
    · cases h
  | sub i j =>
    simp only [ROp.evalZ] at h
    split at h
    · rename_i e1 f1 e2 f2 ha hb
      split at h
      · rename_i hl
        cases h
        have h1 := hv i
        have h2 := hv j
        rw [getD_of_getElem?' ha] at h1
        rw [getD_of_getElem?' hb] at h2
        simp only at h1 h2 ⊢
        rw [linR_sub _ _ (by simp [scaleForm_length, hl]), linR_scale, linR_scale, ← h1, ← h2,
          ROp.eval]
        have e1' : (2 : ℝ) ^ (max e1 e2) = 2 ^ (max e1 e2 - e1) * 2 ^ e1 := by
          rw [← pow_add]; congr 1; omega
        have e2' : (2 : ℝ) ^ (max e1 e2) = 2 ^ (max e1 e2 - e2) * 2 ^ e2 := by
          rw [← pow_add]; congr 1; omega
        rw [mul_sub]
        nth_rewrite 1 [e1']
        nth_rewrite 1 [e2']
        ring
      · cases h
    · cases h
  | mul e c i =>
    simp only [ROp.evalZ] at h
    split at h
    · rename_i e1 f1 ha
      cases h
      have h1 := hv i
      rw [getD_of_getElem?' ha] at h1
      simp only at h1 ⊢
      rw [linR_map _ (evalL c) (fun a => by
        split
        · rename_i h0; rw [h0]; simp
        · exact K16.eval_hornerMul c a), ← h1, ROp.eval, pow_add]
      field_simp
    · cases h

theorem RInv.snoc {v : List ℝ} {stZ : List Node} {st : List ℝ} (hinv : RInv v stZ st)
    {r : Node} {x : ℝ} (hx : (2 : ℝ) ^ r.1 * x = linR r.2 v) :
    RInv v (stZ ++ [r]) (st ++ [x]) := by
  obtain ⟨hl, hv⟩ := hinv
  refine ⟨by simp [hl], fun i => ?_⟩
  rcases lt_trichotomy i st.length with hi | hi | hi
  · have hi' : i < stZ.length := hl ▸ hi
    have := hv i
    simpa [List.getD, List.getElem?_append_left hi, List.getElem?_append_left hi'] using this
  · subst hi
    have h1 : (st ++ [x]).getD st.length 0 = x := by simp [List.getD]
    have h2 : (stZ ++ [r]).getD st.length (0, []) = r := by simp [List.getD, ← hl]
    rw [h1, h2, hx]
  · have e1 : (st ++ [x])[i]? = none :=
      List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
    have e2 : (stZ ++ [r])[i]? = none :=
      List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
    have h1 : (st ++ [x]).getD i 0 = 0 := by simp [List.getD, e1]
    have h2 : (stZ ++ [r]).getD i (0, []) = (0, []) := by simp [List.getD, e2]
    rw [h1, h2, linR_nil, mul_zero]

theorem RProg.run_inv (v : List ℝ) (p : RProg) :
    ∀ (stZ : List Node) (st : List ℝ), RInv v stZ st →
      ∀ outZ, p.runZ stZ = some outZ → RInv v outZ (p.run st) := by
  induction p with
  | nil =>
    intro stZ st hinv outZ h
    simp only [RProg.runZ, Option.some.injEq] at h
    subst h
    exact hinv
  | cons op p ih =>
    intro stZ st hinv outZ h
    simp only [RProg.runZ] at h
    split at h
    · rename_i r hr
      exact ih _ _ (hinv.snoc (ROp.eval_sound v stZ st hinv op r hr)) outZ h
    · cases h

theorem list_sum_map_range (n : ℕ) (h : ℕ → ℝ) :
    ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- A form given by a function, on inputs given by a function. -/
theorem linR_map_map (l : List ℕ) (F : ℕ → K16) (g : ℕ → ℝ) :
    linR (l.map F) (l.map g) = (l.map fun i => (F i).eval * g i).sum := by
  induction l with
  | nil => simp [linR]
  | cons a l ih =>
    simp only [linR, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem linR_range (n : ℕ) (F : ℕ → K16) (g : ℕ → ℝ) :
    linR ((List.range n).map F) ((List.range n).map g)
      = ∑ i ∈ Finset.range n, (F i).eval * g i := by
  rw [linR_map_map, list_sum_map_range]

theorem rinv_init (n : ℕ) (g : ℕ → ℝ) : RInv ((List.range n).map g) (initZ' n)
    ((List.range n).map g) := by
  refine ⟨by simp [initZ'], fun i => ?_⟩
  by_cases hi : i < n
  · have h1 : ((List.range n).map g).getD i 0 = g i := by simp [List.getD, hi]
    have h2 : (initZ' n).getD i (0, []) =
        (0, (List.range n).map fun y => if y = i then K16.one else K16.zero) := by
      simp [initZ', List.getD, hi]
    rw [h1, h2]
    simp only [pow_zero, one_mul]
    rw [linR_range, Finset.sum_eq_single i]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · have h1 : ((List.range n).map g).getD i 0 = 0 := by simp [List.getD, hi]
    have h2 : (initZ' n).getD i (0, []) = (0, []) := by simp [initZ', List.getD, hi]
    rw [h1, h2, linR_nil, mul_zero]

/-- **Soundness.** If the shadow run succeeds with result `outZ`, then every
value `i` of the real run on inputs `g 0, …, g (n-1)` satisfies
`2ᴱ · value = form(inputs)`, where `(E, form) = outZ[i]`. -/
theorem RProg.run_sound (p : RProg) (n : ℕ) (g : ℕ → ℝ) (outZ : List Node)
    (h : p.runZ (initZ' n) = some outZ) (i : ℕ) :
    (2 : ℝ) ^ (outZ.getD i (0, [])).1 * (p.run ((List.range n).map g)).getD i 0
      = linR (outZ.getD i (0, [])).2 ((List.range n).map g) :=
  (RProg.run_inv _ p _ _ (rinv_init n g) outZ h).2 i

/-! ## One input at a time

Tracking a full linear form for every value is heavy for the kernel. Instead
the shadow can be run once per input `j`, on the unit input (1 at position `j`,
0 elsewhere), where every value is a single element of `ℤ[η]`. Linearity of
`RProg.run` (`RProg.run_lin`) then recovers the general statement. -/

/-- The unit input: 1 at position `j`, 0 elsewhere. -/
noncomputable def basisIn (n j : ℕ) : List ℝ :=
  (List.range n).map fun i => if i = j then 1 else 0

/-- Shadow of the unit input: one-coefficient forms. -/
def basisZ (n j : ℕ) : List Node :=
  (List.range n).map fun i => (0, [if i = j then K16.one else K16.zero])

theorem rinv_basis (n j : ℕ) : RInv [1] (basisZ n j) (basisIn n j) := by
  refine ⟨by simp [basisZ, basisIn], fun i => ?_⟩
  by_cases hi : i < n
  · have h1 : (basisIn n j).getD i 0 = if i = j then 1 else 0 := by
      simp [basisIn, List.getD, hi]
    have h2 : (basisZ n j).getD i (0, []) = (0, [if i = j then K16.one else K16.zero]) := by
      simp [basisZ, List.getD, hi]
    rw [h1, h2]
    by_cases hij : i = j <;> simp [linR, hij]
  · have h1 : (basisIn n j).getD i 0 = 0 := by simp [basisIn, List.getD, hi]
    have h2 : (basisZ n j).getD i (0, []) = (0, []) := by simp [basisZ, List.getD, hi]
    rw [h1, h2, linR_nil, mul_zero]

/-- Soundness of the shadow on a unit input. -/
theorem RProg.run_sound_basis (p : RProg) (n j : ℕ) (outZ : List Node)
    (h : p.runZ (basisZ n j) = some outZ) (i : ℕ) :
    (2 : ℝ) ^ (outZ.getD i (0, [])).1 * (p.run (basisIn n j)).getD i 0
      = linR (outZ.getD i (0, [])).2 [1] :=
  (RProg.run_inv _ p _ _ (rinv_basis n j) outZ h).2 i

/-- Every value of the run on `g` is the `g`-combination of the unit runs. -/
def LinInv (n : ℕ) (g : ℕ → ℝ) (st : List ℝ) (stB : ℕ → List ℝ) : Prop :=
  (∀ j, (stB j).length = st.length) ∧
    ∀ i, st.getD i 0 = ∑ j ∈ Finset.range n, g j * (stB j).getD i 0

theorem ROp.eval_lin {n : ℕ} {g : ℕ → ℝ} {st : List ℝ} {stB : ℕ → List ℝ}
    (hinv : LinInv n g st stB) (op : ROp) :
    op.eval st = ∑ j ∈ Finset.range n, g j * op.eval (stB j) := by
  obtain ⟨_, hv⟩ := hinv
  cases op with
  | add a b =>
    simp only [ROp.eval]
    rw [hv a, hv b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  | sub a b =>
    simp only [ROp.eval]
    rw [hv a, hv b, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  | mul e c a =>
    simp only [ROp.eval]
    rw [hv a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem getD_snoc_lt {α : Type*} {l : List α} {x d : α} {i : ℕ} (h : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_snoc_eq {α : Type*} {l : List α} {x d : α} {i : ℕ} (h : i = l.length) :
    (l ++ [x]).getD i d = x := by
  subst h; simp [List.getD]

theorem getD_snoc_gt {α : Type*} {l : List α} {x d : α} {i : ℕ} (h : l.length < i) :
    (l ++ [x]).getD i d = d := by
  have e : (l ++ [x])[i]? = none :=
    List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
  simp [List.getD, e]

theorem LinInv.snoc {n : ℕ} {g : ℕ → ℝ} {st : List ℝ} {stB : ℕ → List ℝ}
    (hinv : LinInv n g st stB) {x : ℝ} {y : ℕ → ℝ}
    (hx : x = ∑ j ∈ Finset.range n, g j * y j) :
    LinInv n g (st ++ [x]) (fun j => stB j ++ [y j]) := by
  obtain ⟨hl, hv⟩ := hinv
  refine ⟨fun j => by simp [hl j], fun i => ?_⟩
  rcases lt_trichotomy i st.length with hi | hi | hi
  · rw [getD_snoc_lt hi, hv i]
    exact Finset.sum_congr rfl fun j _ => by rw [getD_snoc_lt (by rw [hl j]; exact hi)]
  · rw [getD_snoc_eq hi, hx]
    exact Finset.sum_congr rfl fun j _ => by rw [getD_snoc_eq (by rw [hl j]; exact hi)]
  · rw [getD_snoc_gt hi]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [getD_snoc_gt (by rw [hl j]; exact hi), mul_zero]

theorem RProg.run_lin (n : ℕ) (g : ℕ → ℝ) (p : RProg) :
    ∀ (st : List ℝ) (stB : ℕ → List ℝ), LinInv n g st stB →
      LinInv n g (p.run st) (fun j => p.run (stB j)) := by
  induction p with
  | nil => intro st stB h; exact h
  | cons op p ih =>
    intro st stB h
    exact ih _ _ (h.snoc (ROp.eval_lin h op))

theorem lin_init (n : ℕ) (g : ℕ → ℝ) :
    LinInv n g ((List.range n).map g) (fun j => basisIn n j) := by
  refine ⟨fun j => by simp [basisIn], fun i => ?_⟩
  by_cases hi : i < n
  · have h1 : ((List.range n).map g).getD i 0 = g i := by simp [List.getD, hi]
    have h2 : ∀ j, (basisIn n j).getD i 0 = if i = j then 1 else 0 := by
      intro j; simp [basisIn, List.getD, hi]
    rw [h1]
    simp only [h2, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [hi]
  · have h1 : ((List.range n).map g).getD i 0 = 0 := by simp [List.getD, hi]
    have h2 : ∀ j, (basisIn n j).getD i 0 = 0 := by
      intro j; simp [basisIn, List.getD, hi]
    rw [h1]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [h2 j, mul_zero]

/-! ## A kernel-friendly shadow run

Same computation as `RProg.runZ`, arranged for the kernel: the state is kept
newest-first (so appending is one cons), and every new node is forced. -/

def forceForm {α : Sort*} (f : Form) (k : Form → α) : α :=
  match f with
  | [] => k []
  | a :: t => a.force fun a' => forceForm t fun t' => k (a' :: t')

@[simp] theorem forceForm_eq {α : Sort*} (f : Form) (k : Form → α) : forceForm f k = k f := by
  induction f generalizing k with
  | nil => rfl
  | cons a t ih => simp [forceForm, ih]

def forceNode {α : Sort*} (r : Node) (k : Node → α) : α :=
  forceNat r.1 fun e => forceForm r.2 fun f => k (e, f)

@[simp] theorem forceNode_eq {α : Sort*} (r : Node) (k : Node → α) : forceNode r k = k r := by
  simp [forceNode]

def forceNodes {α : Sort*} (l : List Node) (k : List Node → α) : α :=
  match l with
  | [] => k []
  | a :: t => forceNode a fun a' => forceNodes t fun t' => k (a' :: t')

@[simp] theorem forceNodes_eq {α : Sort*} (l : List Node) (k : List Node → α) :
    forceNodes l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih => simp [forceNodes, ih]

/-- Look up value `i` in a newest-first state of length `n`. -/
def revGet (rev : List Node) (n i : ℕ) : Option Node :=
  if i < n then rev[n - 1 - i]? else none

theorem revGet_eq (rev : List Node) (i : ℕ) : revGet rev rev.length i = rev.reverse[i]? := by
  unfold revGet
  split
  · rename_i h; rw [List.getElem?_reverse h]
  · rename_i h; symm; exact List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)

def ROp.evalZr (rev : List Node) (n : ℕ) : ROp → Option Node
  | .add i j =>
    match revGet rev n i, revGet rev n j with
    | some (e1, f1), some (e2, f2) =>
      if f1.length = f2.length then
        some (max e1 e2,
          List.zipWith K16.add (scaleForm (max e1 e2 - e1) f1) (scaleForm (max e1 e2 - e2) f2))
      else none
    | _, _ => none
  | .sub i j =>
    match revGet rev n i, revGet rev n j with
    | some (e1, f1), some (e2, f2) =>
      if f1.length = f2.length then
        some (max e1 e2,
          List.zipWith K16.sub (scaleForm (max e1 e2 - e1) f1) (scaleForm (max e1 e2 - e2) f2))
      else none
    | _, _ => none
  | .mul e c i =>
    match revGet rev n i with
    | some (e1, f1) =>
      some (e1 + e, f1.map fun a => if a = K16.zero then K16.zero else K16.hornerMul c a)
    | none => none

theorem ROp.evalZr_eq (rev : List Node) (op : ROp) :
    op.evalZr rev rev.length = op.evalZ rev.reverse := by
  cases op <;> simp only [ROp.evalZr, ROp.evalZ, revGet_eq]

def RProg.runZr : RProg → List Node → ℕ → Option (List Node)
  | [], rev, _ => some rev
  | op :: p, rev, n =>
    match op.evalZr rev n with
    | some r => forceNode r fun r' => RProg.runZr p (r' :: rev) (n + 1)
    | none => none

theorem RProg.runZr_eq (p : RProg) :
    ∀ rev : List Node, p.runZr rev rev.length = (p.runZ rev.reverse).map List.reverse := by
  induction p with
  | nil => intro rev; simp [RProg.runZr, RProg.runZ]
  | cons op p ih =>
    intro rev
    simp only [RProg.runZr, RProg.runZ, ROp.evalZr_eq]
    cases h : op.evalZ rev.reverse with
    | none => simp
    | some r =>
      simp only [forceNode_eq]
      have := ih (r :: rev)
      simpa using this

/-- **Linearity.** Value `i` of the run on inputs `g 0, …, g (n-1)` is the
combination of the same value in the `n` unit runs. -/
theorem RProg.run_eq_sum (p : RProg) (n : ℕ) (g : ℕ → ℝ) (i : ℕ) :
    (p.run ((List.range n).map g)).getD i 0
      = ∑ j ∈ Finset.range n, g j * (p.run (basisIn n j)).getD i 0 :=
  (RProg.run_lin n g p _ _ (lin_init n g)).2 i

end FasterFft
