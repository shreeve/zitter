# Working on zitter

Lean 4 + Mathlib formalization of Hestenes' zitter model. Read [README.md](README.md) first.

## Rules

* **No `sorry`, no new axioms.** Every theorem must rest only on `propext`, `Classical.choice`
  and `Quot.sound`. Check with `lake env lean scripts/Axioms.lean` (CI runs it).
* **Physics is postulated, never smuggled.** A physical assumption enters as a definition or a
  hypothesis named in the docstring: a postulate (P1–P5) or a standard input (minimal coupling,
  Maxwell, Liénard, classical moments, the Darwin coefficient). Each is listed in the README's
  postulates table.
* **Non-vacuity.** When a definition could be trivially true or false (an equation, a predicate),
  add a theorem showing it holds for something and fails for something else.
* **Never weaken a statement to make a proof go through.** Fix the proof.
* Keep `THEOREMS.md`, the README status table and `paper/zitter.tex` in step with every new,
  renamed or deleted public theorem; `scripts/check_names.py` (Python 3) fails when a cited name
  does not exist. `THEOREMS.md` lists results, not every helper lemma. Rebuild `paper/zitter.pdf`
  with `tectonic paper/zitter.tex` when the source changes; the paper is ASCII-only LaTeX so that
  arXiv's pdfLaTeX compiles it.

## Closing check (before every commit)

Lean cannot flag a definition that accepts too much or an assumption left unstated. Before
committing:

1. For each new definition or predicate, ask what it admits that it should not, and prove a
   non-example (like `wrongEnergy_not_solution`).
2. For each headline theorem, list every hypothesis and definition it leans on, and confirm each
   is proved or a labelled postulate in the README table.
3. Note any hypothesis Lean reports unused, and any result that holds vacuously (for example at
   `ω = 0` or `ħ = 0`, since `1 / 0 = 0` in Lean).

## Build and check

```bash
lake exe cache get                  # once
lake build --wfail                  # no errors, no warnings
lake env lean scripts/Axioms.lean   # standard axioms only
python3 scripts/check_names.py      # cited names exist
```

Lean and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`; bump them by running the
manual `Update Dependencies` workflow, which opens a pull request.

For one file while iterating, use `lake lean Zitter/File.lean`: it applies the linter options in
`lakefile.toml`, which `lake env lean` does not. The Mathlib flexible-`simp` linter is on, so a
non-terminal `simp` must be `simp only [...]`; keep the `simp only` lists that come before
`sta_norm`.

## Conventions

* Units `c = 1`. Signature `(+,−,−,−)`: `γ₀² = 1`, `γₖ² = −1`.
* `I = γ₀γ₁γ₂γ₃`, `σₖ = γₖγ₀`, `iσ₃ = B = γ₂γ₁`.
* Vectors live in `Spacetime = Fin 4 → ℝ` and enter the algebra through `vec`.
* Rotors are elements of Mathlib's `spinGroup Q`; `reverse` is `R ↦ R̃`.
* Partial derivatives of algebra-valued fields are weak (`HasPartial`), with uniqueness proved.
  Curves in the algebra use ordinary `HasDerivAt` through the norm in `Finite.lean`; use
  `HasDerivAt.sta_mul` (call it as a function, not with dot notation) for products.

## Proof toolkit

* `sta_norm` sorts products of `γ`s into a normal form and expands; follow with `match_scalars`,
  `module`, `abel` or `ring`.
* Trigonometric coefficients: `nlinarith [sin_sq_add_cos_sq _]` or
  `linear_combination k * sin_sq_add_cos_sq _`.
* After `fin_cases`, indices appear as `⟨i, _⟩` and simp lemmas about `γ 0` may not fire: prove the
  four cases as separate `have`s instead.

## Layout

One topic per file in `Zitter/`, each importing the one before:
`STA → Rotor → Kinematics → Dirac → Lorentz → Covariance → Field → Gauge → Matrix → Canonical →
Coupling → Bilinear → Gordon → Torque → Tetrode → Singular → SpinGroup → Takabayasi →
Eikonal → Transport → Belinfante → Laue → Aether → Circulation → Radiation → Resonance →
Darwin`, with `Finite` (imports `STA`) also feeding `Field` and `Matrix`. Add new files to
`Zitter.lean`.

## Commits

No AI attribution lines in commits or pull requests.

Outside contributors, human or AI, work on branches and open pull requests. Nothing merges to
`main` without the owner's approval.
