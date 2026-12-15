# zitter

**A machine-checked audit of David Hestenes' zitter model of the electron.**

Hestenes reads the Dirac electron as a point charge circling at the speed of light on a helix of
radius `ħ/2m`, with a frame that turns at the zitter frequency `2m/ħ`. This project states the
model in the spacetime algebra and checks its mathematics in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4). Each physical assumption is a named
hypothesis, never an axiom, and every theorem rests only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`.

The paper, [*What the Dirac equation gives the zitter electron, and what it does not*](paper/zitter.pdf)
([source](paper/zitter.tex)), tells the story for physicists. The results are listed with a
one-line meaning in [THEOREMS.md](THEOREMS.md).

## The verdict in brief

* **Where the free equation comes from.** [FreeDirac.lean](Zitter/FreeDirac.lean) derives the
  massive free Dirac equation independently of spacetime algebra. Start with a first-order
  wave equation and require a complete set of energy modes on the relativistic mass shell.
  The Clifford relations follow, and four complex components are the minimum.
* **Equivalence.** The spacetime-algebra Dirac equation is the matrix Dirac equation, with and
  without a potential. In the parts formalized here, no mathematical error was found in Hestenes'
  formalism.
* **What the Dirac equation gives.** For free plane waves the frame turns at `2m/ħ` in every
  inertial frame (P2, P3). Hestenes' rotor equation in a field (P4) is the semiclassical, first
  order in `ħ`, limit of the Dirac equation, with `g = 2`, along the flow and in a gauge with
  `eA·v = 0`. The phase frequency itself depends on the gauge.
* **What is added.** The point charge (P1) and its orbital spin (P5) are not consequences of the
  Dirac equation, and they meet a dilemma. If fields act at the charge, every orbit has `g = 1`
  and the charge's circle gives a third of the Darwin term. If they act at the centroid, as P4
  assumes, the zitter phase drops out of the dynamics. A light-speed point charge also radiates
  without bound, and a compactly supported, periodic, free Maxwell field is zero (Laue).
* **Experiment.** Under P4 the zitter phase drops out of the dynamics
  (`zitter_phase_decouples`), so P4 gives no resonance at the zitter frequency. The
  special-relativistic kinematics of resonance searches, at de Broglie's and at the zitter
  frequency, is proved independently of the model.

## Postulates and inputs

| | Statement | Status |
| --- | --- | --- |
| **Free equation** | At one fixed `m ≠ 0`, use a nonzero finite-dimensional complex amplitude space and a constant-coefficient Hamiltonian affine in momentum. At every momentum the energy modes with `E² = m² + ∑ pᵢ²` span this space. Use `E ↦ iħ∂₀`, `pᵢ ↦ −iħ∂ᵢ`. | Inputs to `derive_free_dirac`. Special relativity supplies the dispersion law. The wave ansatz, completeness and quantum substitution are additional assumptions. |
| **P1** | The charge is a point with velocity `u = e₀ + e₂`, `e_μ = Rγ_μR̃` | Assumed. Needs a no-radiation postulate as well (`circlePower_tendsto`) |
| **P2** | In the rest frame of the mean motion, `R(τ) = exp(−iσ₃ωτ/2)` | From Dirac for free plane waves (`movingWave_frame`); gauge dependent (`zitter_gauged_away`) |
| **P3** | `ω = 2m/ħ` | From Dirac for free plane waves (`movingWave_zitter`); gauge-invariantly as the covariant frequency |
| **P4** | In a field `F`, `Ṙ = (e/2m) F R − (ω/2) R iσ₃` | Assumed; it is the first-order WKB limit of Dirac in the gauge `eA·v = 0` (`semiclassical_P4`), not an exact consequence (`planeWave_P4_iff`, `mixedWave_not_P4`) |
| **P5** | The spin is the orbital angular momentum `m r ∧ ṙ` of the charge | Assumed; not Tetrode's (`tetrode_rest`); the spin is the orbital angular momentum of the Belinfante flow `½∇×s` (`belinfante_angular_momentum`) |
| *Inputs* | Minimal coupling `∇ψ iσ₃ħ − eAψ = mψγ₀`; the vacuum Maxwell equations; Liénard's radiated power; the classical moment `(e/2) r ∧ ṙ` of a point charge and `½∫x × j` of a current; Dirac's Darwin coefficient `ħ²/8m²` | Standard physics, taken as definitions or hypotheses and named where used |

## Status of the main results

Kinds: **Equivalence** and **Theorem** use no physical assumption; **Dirac** is proved from the
Dirac–Hestenes equation; **Conditional** rests on the postulates or inputs named;
**Counterexample** shows a hypothesis cannot be dropped or a claim fails; **Impossibility** rules
out every choice in a stated class.

| Result | Theorems | Kind | Rests on |
| --- | --- | --- | --- |
| Free Dirac equation, Clifford relations and minimum of four components | `derive_free_dirac`, `standard_dirac_iff` | Conditional | Free equation inputs above, no P1–P5 |
| At zero mass the dispersion law leaves the mass matrix unconstrained | `massless_beta_free` | Counterexample | |
| Matrix Dirac equation ⇔ Dirac–Hestenes, free and with a potential | `diracMatrix_iff`, `diracMatrixA_iff` | Equivalence | Dirac representation |
| Canonical form `ψ = (ρe^{Iβ})^{1/2} R` for `ψψ̃ ≠ 0`; factorization `λ V ½(1+σ₃) W̃` for `ψψ̃ = 0` | `canonical_form`, `singular_factor` | Theorem | |
| Fierz identities; the current is future-pointing, timelike or lightlike | `fierz`, `current_future`, `current_dichotomy` | Theorem | |
| Spin group = even elements with `RR̃ = 1`; all rotors orthochronous | `mem_spinGroup_iff`, `spin_orthochronous` | Theorem | |
| Plane wave solves ⇔ `p = m v`; the frame turns at `2m/ħ` in every frame | `movingWave_iff`, `movingWave_frame`, `movingWave_zitter` | Dirac | free plane waves |
| Helix radius `ħ/2m`; `m r ∧ ṙ` is the spin | `moving_zitter_radius`, `moving_spin` | Conditional | P1 (P5 for "angular momentum") |
| A local gauge removes the zitter rotation; the phase rate is arbitrary; the covariant frequency is `2m/ħ` | `zitter_gauged_away`, `phase_frequency_arbitrary`, `covariant_frequency` | Dirac | minimal coupling |
| No gauge-invariant function of `ψ` locates the charge | `no_gaugeInvariant_offset` | Impossibility | |
| Gordon decomposition; magnetization `(e/m) S` | `gordon`, `gordon_charge` | Dirac | |
| P4 ⇒ Lorentz force and spin precession by one law; BMT agrees ⇔ `g = 2`; Zeeman shift of one Bohr magneton | `field_velocity`, `field_spinVector`, `bmt_iff_g_eq_two`, `zeeman_shift` | Conditional | P4 |
| P4 along a plane wave ⇔ `eA₀·v = 0`; a mixed-frequency solution violates P4 at every rate | `planeWave_P4_iff`, `mixedWave_not_P4` | Counterexample | coupled Dirac–Hestenes equation |
| Eikonal limit: Lorentz force in every gauge; spin left free | `eikonal_lorentz`, `eikonal_spin_free` | Conditional | eikonal approximation |
| First order in `ħ`: `ψ/√ρ` obeys P4 with `g = 2`; non-vacuous in a crossed field | `semiclassical_P4`, `crossed_semiclassical` | Dirac | WKB ansatz, flow of the current, gauge `eA·v = 0` |
| Dirac's aether gauge `eA = v` breaks P4 along every plane wave | `planeWave_P4_diracGauge` | Counterexample | |
| Two positive-energy plane waves give every Takabayasi angle; a mixed-sign solution passes through `ψψ̃ = 0` | `twoWave_any_positive`, `mixedSign_singular` | Counterexample | free Dirac–Hestenes equation |
| Tetrode momentum density is zero at rest; its antisymmetric part is `I(∇∧s)`; the Belinfante flow `½∇×s` carries the spin | `tetrode_rest`, `tetrode_skew`, `belinfante_derived`, `belinfante_angular_momentum` | Dirac | Hestenes' form of the Tetrode tensor |
| Pauli spinors: the Gordon spin current is `2e/m` times the Belinfante momentum; co-moving charge gives `g = 1` | `gordon_twice_belinfante`, `comoving_charge_g1` | Conditional | Pauli spinors at rest; classical moment |
| No orbit carrying the spin as `m r ∧ ṙ` has Dirac's moment | `orbital_moment`, `no_orbit_gives_g2` | Impossibility | classical moment, P5 |
| A charge on P1's circle radiates without bound as `v → 1`; over `mc²` per turn at `v = 0.9` | `circlePower_tendsto`, `zitter_radiates_rest_energy` | Conditional | Liénard, P1, `α ≥ 1/138` |
| Laue: a compactly supported, periodic, conserved traceless tensor with `T⁰⁰ ≥ 0` vanishes; so does such a source-free Maxwell field | `laue`, `maxwell_laue` | Theorem | Maxwell for the second |
| A ring of radius `ħ/2m` gives a third of Dirac's Darwin term; every orbit has `g = 1` | `ring_darwin_third`, `point_charge_dilemma` | Conditional | fields acting at the charge; Darwin coefficient |
| Under P4 the zitter phase drops out of the dynamics | `zitter_phase_decouples` | Conditional | P4 |
| A free electron cannot absorb a photon; invariant mass `√3 m` at rest-frame energy `m`, `√5 m` at `2m`; head-on X-ray energies | `absorption_forbidden`, `deBroglie_invariant_mass`, `resonance_invariant_mass`, `headOn_to_rest` | Theorem | special relativity |
| Channeling resonance at momentum `n m² d/h`: `80.87 MeV/c` (de Broglie) and `161.75 MeV/c` (zitter) in Si `⟨110⟩` | `channeling_resonance`, `channeling_momenta` | Theorem | special relativity; numerical data |

## Deriving the free equation

Write the most general affine Hamiltonian at fixed nonzero mass as
`H(p) = mβ + ∑ pᵢαᵢ`. The constant matrix can always be divided by `m`. Lean proves that
completeness of the on-shell modes is equivalent to `H(p)² = (m² + ∑ pᵢ²) 1`.
At rest this gives `β² = 1`. Comparing opposite momenta and sums of momenta forces the
four matrices to square to one and anticommute in pairs. Conversely those relations suffice.

Setting `γ⁰ = β` and `γⁱ = βαᵢ` then gives the Minkowski Clifford relations. Multiplying the
quantized evolution equation by `β` gives exactly `iħ γ^μ ∂_μ Ψ = m Ψ`. Lean checks the
substitution on plane waves for `ħ ≠ 0`. The dimension is divisible by four, and an explicit
four-component realization recovers the project's `DiracMatrix`. The argument fixes the
relations while leaving a choice of matrix basis. It makes no claim that relativity alone
selects a first-order wave equation or determines electromagnetic coupling.

## Build and check

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
git clone https://github.com/shreeve/zitter && cd zitter
lake exe cache get              # Mathlib build cache
lake build --wfail              # every proof; fails on any warning
lake env lean scripts/Axioms.lean   # every theorem rests only on the standard axioms
python3 scripts/check_names.py      # every theorem the docs cite exists
```

The paper builds with [Tectonic](https://tectonic-typesetting.github.io): `tectonic paper/zitter.tex`.
Lean and Mathlib versions are pinned in `lean-toolchain` and `lake-manifest.json`.

## Files

One topic per file in [`Zitter/`](Zitter), each importing the one before (`Finite` also feeds
`Field` and `Matrix`); the module docstring of each file states its scope and the postulates it
uses.

| File | Contents |
| --- | --- |
| `Minkowski`, `FreeDirac` | Shared coordinates and metric, then an independent derivation of the free matrix equation |
| `STA`, `Finite`, `Rotor` | The spacetime algebra `Cl(1,3)`, the `sta_norm` tactic, a norm, rotors in the spin plane |
| `Kinematics`, `Dirac`, `Lorentz`, `Covariance` | The helix; the Dirac–Hestenes equation and plane waves; Lorentz rotors; every frame |
| `Field`, `Gauge`, `Coupling` | P4 in a field; gauge freedom; minimal coupling and the covariant frequency |
| `Matrix`, `Canonical`, `Bilinear`, `Singular`, `SpinGroup` | The matrix equivalence; the canonical form; Fierz; spinors with `ψψ̃ = 0`; the spin group |
| `Gordon`, `Torque`, `Tetrode`, `Takabayasi` | Gordon decomposition and moments; `F = ∇∧A` and P4; energy-momentum tensors; Takabayasi angles |
| `Eikonal`, `Transport` | The WKB expansion: the eikonal limit and P4 at first order in `ħ` |
| `Belinfante`, `Laue`, `Aether`, `Circulation`, `Radiation` | The Belinfante tensor derived; Laue's theorem; Dirac's aether gauge; charge vs momentum circulation; radiation |
| `Resonance`, `Darwin` | Kinematics of resonance searches; the point-charge dilemma |

## Scope

Not formalized: the validity of the WKB expansion (its form is assumed), the matrix equivalence
in representations other than Dirac's, and Hestenes' identification of the Takabayasi angle with
the duality angle of the ambient field. The anomalous moment `g − 2`, quantum field theory and
the qualitative parts of Hestenes (2025) are outside the project: none comes with a quantitative
proposal to check.

## Citing

See [CITATION.cff](CITATION.cff). References are in the paper.

## License

Apache 2.0; see [LICENSE](LICENSE).
