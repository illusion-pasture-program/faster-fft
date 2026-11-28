import FasterFft.Slp

/-!
# 8-point Walsh–Hadamard steps, machine-checked

Two published circuits for the 8-point Walsh–Hadamard transform, with their
operation counts, checked by the kernel through `Prog.run_sound`.

* `aro23`: Alman–Rao (STOC'23, Algorithm 5, lines 12–28): 22 add/sub and one
  halving. Inputs 1..7 arrive pre-doubled.
* `h8half`: the 20-operation circuit from
  github.com/jacobalansussman/wht-fewer-operations (Oct 2026): 19 add/sub and
  one halving; every output comes out halved.
-/

namespace FasterFft

/-- Entry `(x, y)` of the `2^n`-point Walsh–Hadamard matrix: `-1` if `x` and
`y` share an odd number of 1-bits among the low `n` bits, else `1`. -/
def hsign (n x y : ℕ) : ℤ :=
  (List.range n).foldl (fun acc b => if x.testBit b && y.testBit b then -acc else acc) 1

/-- The `m × m` integer matrix with entries `hsign n x y * d y`, as rows. -/
def hrows (n m : ℕ) (d : ℕ → ℤ) : List (List ℤ) :=
  (List.range m).map fun x => (List.range m).map fun y => hsign n x y * d y

/-! ## Alman–Rao, 23 operations -/

/-- Alman–Rao Algorithm 5, lines 12–28. Inputs: `a, b, c, d, e, f, g, h` at
positions 0..7, where `b..h` are already doubled. -/
def aro23 : Prog :=
  [ .add 1 2,    --  8  B1 = b + c
    .add 3 7,    --  9  B2 = d + h
    .add 5 6,    -- 10  B3 = f + g
    .add 8 9,    -- 11
    .add 11 10,  -- 12
    .add 12 4,   -- 13  tot = b+c+d+e+f+g+h
    .half 13,    -- 14  tot / 2
    .sub 0 14,   -- 15  diff
    .add 15 3,   -- 16  D
    .add 15 4,   -- 17  E
    .add 15 7,   -- 18  H
    .add 0 14,   -- 19  y0
    .add 17 2,   -- 20
    .add 20 6,   -- 21  y1 = E + c + g
    .add 17 1,   -- 22
    .add 22 5,   -- 23  y2 = E + b + f
    .add 17 9,   -- 24  y3 = E + B2
    .add 16 8,   -- 25  y4 = D + B1
    .add 18 2,   -- 26
    .add 26 5,   -- 27  y5 = H + c + f
    .add 18 1,   -- 28
    .add 28 6,   -- 29  y6 = H + b + g
    .add 16 10 ] -- 30  y7 = D + B3

def aro23Outs : List ℕ := [19, 21, 23, 24, 25, 27, 29, 30]

theorem aro23_cost : aro23.cost = 23 := rfl

/-- With inputs `(x0, 2 x1, …, 2 x7)` the outputs are exactly `H₈ x`:
the coefficient of literal input `y` is `hsign` (for `y = 0`) or `hsign / 2`. -/
theorem aro23_computes :
    aro23.Computes 8 1 aro23Outs (hrows 3 8 fun y => if y = 0 then 2 else 1) := by
  decide

/-! ## 20 operations, outputs halved -/

/-- The 20-operation circuit: computes `(1/2) • H₈ x` from plain inputs. -/
def h8half : Prog :=
  [ .add 0 7,    --  8  g1
    .add 1 6,    --  9  g2
    .sub 2 5,    -- 10  g3
    .sub 3 4,    -- 11  g4
    .sub 8 9,    -- 12  g5
    .add 10 11,  -- 13  g6
    .sub 12 13,  -- 14  g7
    .half 14,    -- 15  m8
    .sub 15 7,   -- 16  g9
    .sub 15 5,   -- 17  g10
    .add 16 6,   -- 18  g11
    .sub 17 4,   -- 19  g12
    .add 18 11,  -- 20  g13 = out 7 / 2
    .add 17 3,   -- 21  g14 = out 3 / 2
    .sub 12 21,  -- 22  g15 = out 5 / 2
    .add 18 10,  -- 23  g16 = out 1 / 2
    .add 19 9,   -- 24  g17 = out 6 / 2
    .add 16 1,   -- 25  g18 = out 2 / 2
    .add 25 13,  -- 26  g19 = out 4 / 2
    .sub 8 19 ]  -- 27  g20 = out 0 / 2

def h8halfOuts : List ℕ := [27, 23, 25, 21, 26, 22, 24, 20]

theorem h8half_cost : h8half.cost = 20 := rfl

theorem h8half_computes : h8half.Computes 8 1 h8halfOuts (hrows 3 8 fun _ => 1) := by
  decide

/-- **The 20-operation step is correct**, over any `ℚ`-module (numbers or
blocks of numbers): twice output `x` is the Walsh–Hadamard sum. -/
theorem h8half_correct {V : Type*} [AddCommGroup V] [Module ℚ V] (v : Fin 8 → V) (x : Fin 8) :
    (2 : ℚ) • (h8half.run (List.ofFn v)).getD (h8halfOuts.getD x 0) 0
      = ∑ y : Fin 8, hsign 3 x y • v y := by
  have h := Prog.run_sound h8half_computes v x (by simp [h8halfOuts])
  have e : ∀ y : Fin 8, ((hrows 3 8 fun _ => 1).getD x []).getD y 0 = hsign 3 x y := by
    intro y
    simp [hrows, List.getD, x.2, y.2]
  simp only [e, pow_one] at h
  exact h

end FasterFft
