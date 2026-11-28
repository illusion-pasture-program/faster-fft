# faster-fft — working with Lean

This repo uses **Lean 4 + Mathlib** to state what an FFT computes and prove that
fast algorithms equal the naive DFT. The setup is copied from `D:\ai\2026\leanOS`,
which has a large body of working Lean proofs on this machine; look there for
examples of proof style, project layout and the proof-debt check.

## Toolchain (already installed)

- **elan** at `%USERPROFILE%\.elan\bin` (`elan`, `lean`, `lake`). If `lake` is not
  on PATH in Git Bash: `export PATH="$HOME/.elan/bin:$PATH"`.
- **Lean `v4.36.0`**, pinned in `lean-toolchain`. (`v4.37.0-rc1` is also installed;
  don't switch to it unless Mathlib has a matching tag.)
- **Mathlib `v4.36.0`**, pinned in `lakefile.toml` (exact commit in
  `lake-manifest.json`). Lean and Mathlib versions must move together.
- **Shared dependencies:** `lakefile.toml` sets
  `packagesDir = "../tools/lean-packages/v4.36.0"`, so Mathlib and its deps
  live once in `D:\ai\2026\tools\lean-packages\v4.36.0` and are reused by every
  project that points there. There is no `.lake/packages` in this repo. The
  downloaded `.olean` archives are also cached globally in
  `%USERPROFILE%\.cache\mathlib`, so `lake exe cache get` for a commit seen
  before needs no network.
  - A new Lean repo on v4.36.0: copy this `lakefile.toml`, `lean-toolchain`
    and `lake-manifest.json`, then just `lake build`.
  - **Never run `lake update` with a different Mathlib rev while pointing at
    the shared folder**: it would move Mathlib for every project. To bump, use
    a new folder (`../tools/lean-packages/v4.XX.0`) and change `packagesDir`.

## Commands

Run from the repo root.

| What | Command |
|---|---|
| Build everything | `lake build` |
| Check one file | `lake env lean FasterFft/Dft.lean` |
| Get Mathlib prebuilt `.olean`s (after clone or a Mathlib bump) | `lake exe cache get` |
| Bump Mathlib | edit `rev`, `packagesDir` (new version folder) and `lean-toolchain`, then `lake update mathlib`, then `lake exe cache get` |
| Proof-debt check | `powershell -File scripts/proof-debt.ps1` |

**Never** build Mathlib from source: if `lake build` starts compiling
`Mathlib.*` files, stop it and run `lake exe cache get`. Without the cache it
takes hours.

The warning "imports `Mathlib` ... consider adding `module`" is harmless;
ignore it unless we decide to adopt the module system.

`lake build` after the cache is ~30 s cold, seconds incremental. Run long
builds with `run_in_background`.

## Layout

| Path | What |
|---|---|
| `FasterFft.lean` | Root module. **Import every new file here**, or `lake build` won't check it. |
| `FasterFft/Dft.lean` | Reference naive DFT (`dft`, `omega`): the spec. |
| `scripts/AxiomCheck.lean` | `#print axioms` for every headline theorem. Add a line per new theorem. |
| `scripts/proof-debt.ps1` | Fails on `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide` and on non-standard axioms. |

As it grows, keep specs (short definitions and theorem statements, meant to be
read line by line by a human) separate from proofs, as leanOS does with
`spec/` and `lean/Proofs/`.

## Definition of done for a proof

1. `lake build` succeeds with **no `sorry` and no warnings about `sorry`**.
2. The theorem is listed in `scripts/AxiomCheck.lean`.
3. `scripts/proof-debt.ps1` prints `proof-debt: OK`: only `propext`,
   `Classical.choice`, `Quot.sound`.

A `sorry` is never "done". If something can't be proved, say so explicitly and
leave the `sorry` visible to the proof-debt check, never hide it behind an `axiom`.

## Tactics: lessons from leanOS

- **`native_decide` and `bv_decide` add axioms** (`Lean.ofReduceBool` / native
  compiler trust). They're banned for the same reason as `sorry`. Use `decide`,
  `simp`, `norm_num`, or a manual proof. The proof-debt script checks
  `#print axioms`, not just text, so it catches this.
- **`omega` hitting "maximum recursion depth"** on a trivial linear goal means
  the local context holds hypotheses about definitions that unfold to big
  `∃`/`∧` terms. Fix: `clear` the irrelevant hypotheses, give the inequality
  as an explicit lemma (`le_trans`, `Nat.mul_le_mul_right`), abstract
  products (`obtain ⟨W, hW⟩ : ∃ W, a * b = W := ⟨_, rfl⟩`), or use `nlinarith`.
- Helper lemmas inside a `section` with `variable`/`include` silently take all
  included hypotheses. Put general helpers outside such sections.
- Iterate by checking one file (`lake env lean <file>`) rather than the whole
  project; read the full error, the first goal state shown is usually the
  answer.
- Search Mathlib before proving anything general: `exact?`, `apply?`, `simp?`,
  and `#check @Name` to see a lemma's exact form. Grep
  `.lake/packages/mathlib/Mathlib` for names.

## Mathlib pieces relevant to FFTs

- `Complex.exp`, `Real.pi`, `Complex.I`; `Complex.exp_nat_mul`,
  `Complex.exp_add`, `Complex.exp_int_mul_two_pi_mul_I`.
- Roots of unity: `IsPrimitiveRoot` (`Mathlib/RingTheory/RootsOfUnity/`),
  `Complex.isPrimitiveRoot_exp` (note: that's `exp(+2πi/n)`; our `omega` uses
  the minus sign, so go through `IsPrimitiveRoot.inv`), `IsPrimitiveRoot.pow_eq_one`,
  `IsPrimitiveRoot.geom_sum_eq_zero` (the orthogonality sum behind the inverse DFT).
- Sums over `Fin n`: `Fin.sum_univ_succ`, `Finset.sum_comm`, `Fin.sum_univ_add`;
  splitting even/odd indices (Cooley–Tukey) via `finProdFinEquiv`,
  `Fintype.sum_equiv`, `Finset.sum_bij`.
- Working over a general `CommRing` with a primitive root `ω` (instead of `ℂ`)
  makes proofs cover NTTs too (`ZMod p`). Prefer stating the core
  Cooley–Tukey lemma that way, then instantiate at `ℂ`.

## Proving code, not just math

If the fast implementation is written in Rust and should be proved, leanOS's
path is **Charon + Aeneas** (Rust → Lean), already built at `D:\ai\2026\tools\`.
Read `D:\ai\2026\leanOS\docs\phase0-report.md` first: it lists the supported
Rust subset, Windows build notes and translator pitfalls. That needs the
Aeneas Lean library as a `[[require]]` (it brings its own Mathlib pin), so
decide on this before the project grows. Floating-point (`f32`/`f64`) is not
modelled usefully in Lean; proofs about real numbers or exact rings (`ZMod`,
fixed-point integers) are what's tractable.
