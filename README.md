# zitter

**Machine-checked mathematics for David Hestenes' zitter model of the electron.**

Hestenes reads the Dirac electron as a point charge circling at the speed of light on a tiny
helix, with spin arising from that circulation. This project states the model in the spacetime
algebra and proves its mathematics in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4).

A plain-language summary of the results, for physicists, is in [SUMMARY.md](SUMMARY.md).

Lean checks mathematics, not physics. Every physical assumption is written down as a labelled
postulate, and everything else is proved from it, with no `sorry`.

## The result so far

Starting from the free Dirac–Hestenes equation for an even (spinor) field `ψ`

$$\nabla\psi\, i\sigma_3\, \hbar = m\,\psi\,\gamma_0 ,$$

the project proves, in every inertial frame:

1. A plane wave `ψ = S exp(−iσ₃ p·x/ħ)` solves the equation **exactly when** `p = m v`, where
   `v = Sγ₀S̃` is the velocity of the Dirac current, and then `p² = m²`.
2. Along its worldline the wave is the rotor `S R(ωτ)`, turning in the spin plane at the
   **zitter frequency** `ω = 2m/ħ`.
3. If the charge rides that frame with lightlike velocity `u = e₀ + e₂`, its path is a helix of
   **radius `ħ/2m`** around the mean worldline, and `m r ∧ ṙ` is exactly
   **`S = (ħ/2) iσ₃`**, the electron's spin (calling it the angular momentum is postulate P5).

So the rotation and its frequency follow from Dirac's equation. What is left is the lightlike
motion of the charge (P1) and its internal momentum `m ṙ` (P5): Lean pins down exactly what
Hestenes adds to Dirac's theory.

This is Dirac's own theory, not a variant of it: with the standard Dirac matrices, a column
spinor `Ψ` solves `iħ γ̂^μ ∂_μ Ψ = m Ψ` **exactly when** the even multivector it corresponds to
solves the Dirac–Hestenes equation, under an explicit bijection `ℂ⁴ ≅ STA⁺`.

Every spinor with `ψψ̃ ≠ 0` has Hestenes' canonical form `ψ = (ρe^{Iβ})^{1/2} R`: a density
`ρ > 0`, an angle `β` and a rotor `R` that acts on vectors as a Lorentz transformation, with `ρ`
and `e^{Iβ}` fixed by `ψ`. Then the Dirac current is `ψγ₀ψ̃ = ρ Rγ₀R̃`, `ρ` times a unit timelike
vector: `β` drops out. Spinors with `ψψ̃ = 0` exist and have no such form (`null_spinor`).

The Fierz identities hold: `J² = α² + β'²` for `ψψ̃ = α + Iβ'`. The current `J = ψγ₀ψ̃` of any
nonzero spinor points to the future (`J⁰ = Ψ†Ψ > 0`); it is timelike when `ψψ̃ ≠ 0` and
**lightlike** when `ψψ̃ = 0`, and then the spin vector lies along it. For a massive plane wave
the Takabayasi angle is `β = 0` at positive energy and `β = π` at negative energy, and no other
value occurs. The restriction belongs to plane waves, not to the Dirac equation: a free solution
mixing a positive- and a negative-energy rest wave, `ψ = R(2m x⁰/ħ) + s I R(−2m x⁰/ħ)`, has
`ψψ̃ = (1 − s²) + 2s cos(2m x⁰/ħ) I`. So every `β ∈ (−π, π)` occurs, the angle oscillates at the
zitter frequency, and with `s = 1` the solution passes through `ψψ̃ = 0` with `ψ ≠ 0`, where the
canonical form does not exist. Negative energy is not needed: two positive-energy plane waves,
one boosted along the spin axis, give `ψψ̃ = ρ e^{Iβ}` with every `β`, `β = π` included, and
`ψψ̃ ≠ 0` everywhere. So `β` does not detect the sign of the energy except for plane waves.

The **Gordon decomposition** splits the current as `m J = J_conv + ∇·S`, with `S = (ħ/2) ψ iσ₃ ψ̃`
the spin density, so the electric current carries the magnetization `(e/m) S`: `g = 2`. The
classical loop moment of P1's circulating charge, `(e/2) r ∧ ṙ`, is `(e/2m) S`, which gives
`g = 1` and half the Bohr magneton. The moment P4 encodes is Dirac's, not the moment of a
circulating point charge. The ratio `e/2m` holds for every orbit, whatever the radius and
speed, so no circulation of a charge that carries the spin as `m r ∧ ṙ` (P5) gives `g = 2`.
Where `g = 2` does come from: per unit `e/m`, the charge circulates **twice as strongly as the
momentum**. For Pauli spinors the Gordon spin current `(e/m)∇·S` is `2e/m` times the Belinfante
momentum `½∇×s` at every point (`gordon_twice_belinfante`), and a current riding with the
momentum would give `g = 1` (`comoving_charge_g1`). A torus or any other orbit of the charge is
covered by `no_orbit_gives_g2`.
Hestenes (*Gyromagnetics of the electron clock*, 2025, §VI.F) reads the Gordon term `∇·(ρS)`
as the flow of the circulating charge; Lean shows that reading needs P5 or the classical
moment of the charge to be given up.

Gauge (`ψ ↦ ψR(φ)`) leaves the equation, the current, the spin and the helix's axis, radius and
frequency unchanged, but moves the charge round the helix by `φ`. So Dirac's observables fix the
helix, not the charge's phase on it, and no gauge-invariant function of `ψ` can
(`no_gaugeInvariant_offset`).

With an electromagnetic potential `A` both equations gain the minimal-coupling term, stay
equivalent, and are covariant under local gauge changes `ψ ↦ ψR(χ(x))`, `A ↦ A + (ħ/2e)∇χ`. A
local gauge can remove the zitter rotation of the free electron altogether: it becomes a constant
spinor in a constant potential with zero field. What survives every gauge is the covariant
frequency `2(p − eA)·v/ħ = 2m/ħ`; the rate at which the phase of `ψ` turns can be any number. So
the zitter frequency of P2–P3 is a statement about the covariant derivative, not about the phase.

The field `F = ∇∧A` is unchanged by a local gauge change with twice continuously differentiable
`χ`. **P4 does not follow from the coupled equation without further assumptions.** Along the
worldline of a plane wave in a constant potential `A₀` (so `F = 0`), the frame rotor obeys P4 with
`ω = 2m/ħ` exactly when `e A₀·v = 0`. P4 involves `F` only, while a gauge change turns the frame
and shifts its frequency, so P4 can hold only in a gauge fixed along the worldline. A free solution
with `ρ = 1` and `β = 0`, a superposition of positive and negative frequencies, violates P4 for
every rate of rotation. Deriving P4 needs a chosen worldline, a gauge with `e A·v = 0` along it,
a single positive-frequency component and, for `F ≠ 0`, an approximation that neglects
derivatives of the amplitude.

**P4 in the eikonal limit.** For `ψ = L exp(−iσ₃ S/ħ)` the coupled equation is exactly
`(∇S − eA) L − m L γ₀ = −ħ (∇L) iσ₃`. Dropping the right side (the eikonal limit, an
approximation) gives the Hamilton–Jacobi equation `(∇S − eA)² = m²`. Then, for any `F`:

* the velocity `v = (∇S − eA)/m` obeys the Lorentz force `v̇ = (e/m) F·v` along its flow, in every
  gauge, as P4 predicts;
* the phase turns at `2(m + eA·v)/ħ`, which is P4's `2m/ħ` only where `e A·v = 0`;
* the spin direction is not fixed at this order: any rotation commuting with `γ₀` can be applied
  pointwise.

**P4 at first order in `ħ`.** Expanding `L = L₀ + ħ L₁ + …`, the order-`ħ` equation has a
solution only if the part of `L̃₀ ∇L₀` commuting with `γ₀` vanishes. That condition is equivalent
to the transport equation `2 (v·∇) L₀ = −(∇v) L₀`, and since `m ∇∧v = −e F`, along the flow

$$\dot L_0 = \frac{e}{2m} F L_0 - \tfrac12 (\nabla\cdot v) L_0 .$$

The last term is the continuity equation. So the normalized spinor `R = ψ/√ρ` obeys **P4 exactly,
with `g = 2`**, in a gauge with `e A·v = 0`. In a crossed field the condition holds exactly
when the spin turns at `e/2m`, not at any other rate. P4 is therefore the semiclassical limit of
the Dirac equation: derived, not postulated, under the WKB ansatz, along the flow of the current,
in that gauge.

**P5 and energy-momentum tensors.** The Tetrode (canonical) tensor is gauge invariant, and for a
plane wave it is `T_ν = m v_ν v`: energy and momentum flow along the mean velocity, with no
component along the circulation of P1's charge, and in the rest frame the momentum density is
zero. So the spin is not the orbital angular momentum of the Tetrode tensor. The Belinfante
(symmetric) tensor adds the circulating momentum `½∇×s`; for a compactly supported spin density
`s`, `∫ x × (½∇×s) = ∫ s`, so this flow carries exactly the spin. The magnetization current of
the Gordon decomposition is `2e/m` times the same flow, which gives `g = 2`; a point charge carries
current `e/m` times its momentum and gives `g = 1` (`gordon_twice_belinfante`, `comoving_charge_g1`).
Belinfante's flow is the standard choice, not the only one: adding the divergence of any
antisymmetric superpotential to a conserved tensor gives another conserved tensor with the same
total energy and momentum but a different local momentum density. Belinfante's is the one that
is symmetric, the tensor that couples to gravity; "the spin is the orbital angular momentum of
the Belinfante flow" holds for that choice. So the spin is orbital angular momentum of
the wave's circulating momentum, which lives where the spin density varies (at the edge of a
packet), not the momentum `m ṙ` of a point charge on the helix of P1.

**The Belinfante term, derived.** For any solution of the Dirac equation, in any field, the
antisymmetric part of the Tetrode tensor is the curl of the spin: `Σ γ^ν ∧ T_ν = I(∇∧s)`. Its
symmetric part, the Belinfante tensor, is therefore Tetrode's plus the divergence of a
superpotential built from the spin trivector `Is`, antisymmetric as Belinfante's construction
requires, and its momentum density is Tetrode's plus `½∇×s`. On a time slice this is the flow
whose orbital angular momentum is `∫ s`. The Tetrode tensor is not symmetric in general: a rest
wave plus a moving wave has `∇×s ≠ 0`. The construction is Belinfante's (1939, 1940) and
Rosenfeld's (1940); its spacetime-algebra form for the Dirac field is in Hestenes (1973) and
Doran and Lasenby (2003). What is added here is the machine check.

**Spinors with `ψψ̃ = 0`** have no canonical form, but they have their own: `ψψ̃ = 0` exactly
when `ψ n = ψ` for a unit relative vector `n`, and exactly when `ψ = λ V ½(1 + σ₃) W̃` with
`λ ≥ 0` and spatial rotors `V`, `W`. The idempotent `½(1 + σ₃)` takes the place of `e^{Iβ}`, and
the current is `(λ²/2)(γ₀ + Vγ₃Ṽ)`, lightlike.

**Rotors.** Mathlib's spin group (products of an even number of invertible vectors with
`RR̃ = 1`) is exactly the set of even elements with `RR̃ = 1`, and every such rotor is
orthochronous. So the `R` of the canonical form and the `V`, `W` of the singular factorization
are proper orthochronous Lorentz rotors.

In an electromagnetic field `F`, with Hestenes' rotor equation `Ṙ = (e/2m) F R − (ω/2) R B`
(postulate P4):

4. The mean velocity obeys the **Lorentz force** `v̇ = (e/m) F·v`, and the spin precesses by the
   **same** law, `ṡ = (e/m) F·s`, untouched by the zitter rotation.
5. The Bargmann–Michel–Telegdi spin equation agrees with that law for every field **exactly when
   `g = 2`**; in a magnetic field along the spin the zitter frequency shifts by the **Zeeman**
   amount of one Bohr magneton.

Here `g = 2` follows from the form of P4, which postulates one rotor for both velocity and spin;
it is not derived from Dirac's equation. Dirac's equation gives `g = 2` separately, through the
Gordon decomposition (above).

### Status of each result

| Result | Theorems | Status |
| --- | --- | --- |
| Matrix Dirac equation ⇔ Dirac–Hestenes, free and with a potential | `diracMatrix_iff`, `diracMatrixA_iff` | Mathematical equivalence |
| Canonical form; the current is `ρ` × a unit timelike vector | `canonical_form`, `canonical_current` | Mathematical theorem |
| Plane wave solves ⇔ `p = m v`; `p² = m²` | `movingWave_iff`, `massShell` | Proved from Dirac–Hestenes |
| The frame turns at `ω = 2m/ħ` | `movingWave_frame`, `movingWave_zitter` | Proved from Dirac–Hestenes for `A = 0`; gauge-invariantly as the covariant frequency (`covariant_frequency`) |
| The phase rate of `ψ` is gauge dependent and can be removed | `zitter_gauged_away`, `phase_frequency_arbitrary` | Theorem (limits what P2–P3 mean) |
| Helix radius `ħ/2m` | `moving_zitter_radius` | Conditional on P1 |
| `m r ∧ ṙ = (ħ/2) iσ₃` is the spin | `moving_spin` | Conditional on P1; "angular momentum" is P5 |
| Fierz identities; the current is future-pointing, timelike or (for `ψψ̃ = 0`) lightlike | `fierz`, `current_future`, `current_dichotomy` | Mathematical theorem |
| Plane waves have `β = 0` (positive energy) or `β = π` (negative energy) | `planeWave_takabayasi_angle` | Proved from Dirac–Hestenes, for plane waves only |
| Free solutions take every `β ∈ (−π, π)`; a free solution passes through `ψψ̃ = 0`, `ψ ≠ 0` | `takabayasi_any`, `mixedSign_singular` | Counterexample: the plane-wave restriction on `β`, and a global canonical form, fail for superpositions of both energy signs |
| Two positive-energy plane waves give every `β`, `β = π` included, with `ψψ̃ ≠ 0` | `twoWave_any`, `twoWave_pi`, `twoWave_nonsingular` | Counterexample: `β` does not detect negative energy beyond plane waves |
| Gordon decomposition `m J = J_conv + ∇·S`; magnetization `(e/m) S` (`g = 2`) | `gordon`, `gordon_charge` | Proved from Dirac–Hestenes |
| P1's charge, as a current loop, has moment `(e/2m) S` (`g = 1`), half of Dirac's | `loop_moment_half`, `loop_ne_gordon` | Conditional on P1, P3 and the classical loop moment `(e/2) r ∧ ṙ`; a tension with P4 |
| No orbit of a charge carrying the spin as `m r ∧ ṙ` gives `g = 2` | `orbital_moment`, `no_orbit_gives_g2` | Impossibility theorem: P4 and P5 with a classical moment cannot both hold |
| `ψψ̃ = 0` ⇔ `ψ n = ψ` for a unit relative vector `n` ⇔ `ψ = λ V ½(1 + σ₃) W̃` | `singular_iff`, `singular_factor`, `singular_factor_current` | Mathematical theorem |
| Spin group = even elements with `RR̃ = 1`; every rotor is orthochronous; the canonical `R` and the singular `V`, `W` are rotors | `mem_spinGroup_iff`, `spin_orthochronous`, `canonical_form_spin`, `singular_factor_spin` | Mathematical theorem |
| No gauge-invariant charge position | `no_gaugeInvariant_offset`, `observables_dont_fix_offset` | Impossibility theorem |
| The field `F = ∇∧A` is gauge invariant | `hasCurl_gauge`, `gauge_keeps_field` | Mathematical theorem (for `C²` gauges) |
| Along a plane wave, P4 with `ω = 2m/ħ` ⇔ `e A₀·v = 0`; the covariant form always holds | `planeWave_P4_iff`, `planeWave_P4_covariant` | Proved from Dirac–Hestenes, for plane waves in a constant potential |
| P4 fails in a field-free potential; P4 is not gauge invariant | `planeWave_P4_fails`, `zitterInField_rephase` | Counterexample: P4 holds only in a fixed gauge |
| A free solution with `ρ = 1`, `β = 0` violates P4 for every rate | `mixedWave_solves`, `mixedWave_not_P4` | Counterexample: P4 needs a single positive-frequency component |
| For `ψ = L exp(−iσ₃S/ħ)`: the coupled equation ⇔ `(∇S − eA) L − m L γ₀ = −ħ (∇L) iσ₃` | `wkb_iff`, `wkb_residual` | Proved from Dirac–Hestenes (exact) |
| Eikonal limit: Hamilton–Jacobi gives the Lorentz force for any `F`, in every gauge; the phase rate is `2m/ħ` only where `e A·v = 0` | `eikonal_hamiltonJacobi`, `eikonal_lorentz`, `eikonal_phase_rate`, `crossed_lorentz` | Conditional on the eikonal approximation (dropping `ħ ∇L`) |
| At leading order the spin direction is free | `eikonal_spin_free` | Theorem: P4's spin precession is not fixed by the eikonal limit |
| Order `ħ`: solvability ⇔ transport `2(v·∇)L = −(∇v)L`; then `ψ/√ρ` obeys P4 with `g = 2` | `solvability`, `transport_core`, `transport_field`, `semiclassical_P4` | Proved from Dirac–Hestenes under the WKB ansatz, along the flow, in the gauge `e A·v = 0` |
| In a crossed field the condition holds exactly at spin rate `e/2m`, and P4 follows | `crossedL_solv_iff`, `crossed_semiclassical` | Non-vacuity, with `F ≠ 0` |
| The Tetrode tensor is gauge invariant; for plane waves `T_ν = m v_ν v` | `tetrode_gauge`, `tetrode_planeWave` | Proved from Dirac–Hestenes (Hestenes' form of the canonical tensor taken as its definition) |
| In the rest frame the Tetrode momentum density is zero | `tetrode_rest` | Counterexample: P5 is not Tetrode orbital angular momentum |
| `∫ x × (½∇×s) = ∫ s`; moment of `(e/m)∇×s` is `(e/m)∫ s` | `belinfante_angular_momentum`, `belinfante_moment` | Mathematical theorem |
| For a solution, `Σ γ^ν ∧ T_ν = I(∇∧s)`: the antisymmetric part of the Tetrode tensor is the curl of the spin | `tetrode_skew` | Proved from the coupled Dirac–Hestenes equation, in any field |
| The Belinfante tensor (Tetrode's plus the divergence of the spin superpotential) is `½(T + T̄)`, symmetric, with momentum density Tetrode's plus `½∇×s`; on a slice, `½ curl3 s⃗` | `belinfante_derived`, `belinfante_slice` | Proved from Dirac–Hestenes (Hestenes' form of the canonical tensor taken as its definition) |
| The Tetrode tensor is not symmetric in general | `tetrode_not_symmetric` | Non-vacuity: `∇×s ≠ 0` for a two-wave solution |
| Laue: a localized, conserved, traceless, time-periodic tensor with `T⁰⁰ ≥ 0` is zero | `laue_virial`, `laue` | Mathematical theorem |
| Maxwell's tensor is conserved, traceless, positive; a localized, time-periodic, source-free Maxwell field is zero | `maxwellT_conserved`, `maxwell_laue` | Proved from the vacuum Maxwell equations: an electron cannot be a self-held free field; something else (Hestenes 2025: Blinder's medium) must carry stress |
| In Dirac's aether gauge `eA = c·v`, P4 at `2m/ħ` fails along every plane wave | `planeWave_P4_diracGauge` | Proved from Dirac–Hestenes, for plane waves: the gauge Hestenes 2025 adopts is not P4's |
| For Pauli spinors `∇·S = ∇×s`: the Gordon spin current is `2e/m` times the Belinfante momentum `½∇×s` | `spinDensity_div`, `gordon_twice_belinfante` | Proved (no boost, `β = 0`) |
| Charge carried with the spin's momentum flow has moment `(e/2m)∫s`: `g = 1` | `moment_of_flow`, `comoving_charge_g1` | Mathematical theorem: `g = 2` needs the charge to circulate twice as strongly as the momentum |
| A point charge on a circle radiates `(2/3)e²v⁴/(r²(1 − v²)²)`, unbounded as `v → 1`; on P1's circle more than `mc²` per turn at `v = 9/10` | `circle_lienard`, `circlePower_tendsto`, `zitter_radiates_rest_energy` | Conditional on Liénard's formula: P1 needs a no-radiation postulate |
| A free electron cannot absorb a photon; at rest-frame photon energy `m` or `2m` the invariant mass is `√3 m` or `√5 m`; X-rays meeting a beam head-on are, in the electron's frame, photons of energy `e^η E` on a free electron at rest (`10 keV` X-rays need beam kinetic energy `12.55005 MeV` for `m`, `25.6036 MeV` for `2m`, with `m = 511 keV`) | `absorption_forbidden`, `deBroglie_invariant_mass`, `resonance_invariant_mass`, `headOn_to_rest`, `xray_beam_energy_deBroglie`, `xray_beam_energy` | Special relativity, model-independent: a resonance at either energy would be a new state of mass `√3 m` or `√5 m` |
| Channeling: the electron passes one atom per clock period `h/(n m)`, in its rest frame, at momentum `n m² d / h`; for Si `⟨110⟩` that is `80.87 MeV/c` (de Broglie, `n = 1`) and `161.75 MeV/c` (zitter, `n = 2`) | `channeling_resonance`, `channeling_momenta` | Special relativity: the 2008 dip near `81 MeV/c` sits at de Broglie's frequency; the zitter clock reaches it only through Hestenes' parametric resonance, so the kinematics alone cannot tell the two clocks apart |
| A potential felt at a point circling at radius `r` is smeared by `(r²/6)∇²V` in an isotropic curvature; at `r = ħ/2m` that is a third of Dirac's Darwin term | `ring_smear`, `ring_smear_isotropic`, `ring_darwin_third`, `point_charge_dilemma` | Conditional on fields acting at P1's charge, with Dirac's Darwin coefficient as an input. Together with `g = 1`, the first horn of a dilemma (below) |
| Under P4 the zitter phase drops out: `R₀ rotor(ωτ)` solves P4 ⇔ `Ṙ₀ = (e/2m) F R₀` | `zitter_phase_decouples` | Conditional on P4: no resonance at a zitter frequency, and the charge's place on the circle does not enter the dynamics; the second horn |
| Lorentz force; spin precession by the same law | `field_velocity`, `field_spinVector` | Conditional on P4 |
| BMT agrees ⇔ `g = 2`; Zeeman shift of one Bohr magneton | `bmt_iff_g_eq_two`, `zeeman_shift` | Conditional on P4; consistent with the measured `g ≈ 2` |

## Conclusions

What the proofs and counterexamples above establish, sorted by kind. None of it is new physics:
the facts are classical (Laue 1911, Gordon 1928, Belinfante 1939–40, Liénard 1898). What is new
is that each is machine-checked and aimed at a named postulate of the zitter model.

**Mathematical equivalences.** The spacetime-algebra form of the Dirac equation is the matrix
Dirac equation, with or without an electromagnetic potential. Every spinor has a canonical form
`(ρe^{Iβ})^{1/2} R` when `ψψ̃ ≠ 0`, and `λ V ½(1 + σ₃) W̃` when `ψψ̃ = 0`. The Fierz identities
and the Gordon decomposition hold. In the parts formalized here, no mathematical error was
found in Hestenes' formalism.

**What the Dirac equation gives.** For free plane waves, in every inertial frame, the comoving
frame turns in the spin plane at `ω = 2m/ħ` (P2, P3), the helix of P1 has radius `ħ/2m`, and the
Gordon magnetization `(e/m) S` gives `g = 2`. These are the zitter features, and they are in
Dirac's theory. But the rate at which the phase of `ψ` turns depends on the gauge; only the
covariant frequency is fixed.

**What it does not give.** The rest is an added physical reading:

* P1, a point charge moving at light speed on the helix, is a postulate. Dirac's observables fix
  the helix but not where the charge is on it.
* P4, the rotor equation in a field, is not an exact consequence: it fails for some free
  solutions and depends on the gauge. But it is the **semiclassical limit** of the Dirac
  equation: to first order in `ħ` in the WKB expansion, along the flow of the current and in the
  gauge `e A·v = 0`, the normalized spinor obeys P4 exactly, with `g = 2`. The leading order
  alone gives the Lorentz force in every gauge but leaves the spin free.
* P5, the spin as orbital angular momentum, does not come from the Tetrode tensor. The spin is
  the orbital angular momentum of the Belinfante flow `½∇×s` (the standard symmetric choice of
  momentum density, not the only possible one), spread through the wave, not of a point charge. That flow is derived from the Dirac equation: it is what symmetrizing the Tetrode
  tensor adds.
* A point charge whose orbit carries the spin as `m r ∧ ṙ` has the classical moment of `g = 1`,
  and no orbit gives `g = 2`. So P4 and P5 cannot both hold with a classical moment.
* **A dilemma for P1.** If fields act at the charge itself, the moment is `g = 1` and the
  Darwin term is a third of Dirac's (`point_charge_dilemma`). From the Darwin term alone,
  hydrogen's `2S` level would sit about `14.6 GHz` lower, some fourteen times the Lamb shift; and
  `g = 1` would remove the spin–orbit fine structure, which scales as `g − 1` (standard values,
  quoted for scale). If fields act at the centroid, as in P4, the zitter phase drops out of the
  dynamics (`zitter_phase_decouples`) and the charge's place on the circle does not enter it.
  The Darwin term, of order `ħ²`, lies beyond P4, so on neither horn does the ring account for
  it.
* The spin part of the Dirac current circulates **twice** as strongly as the spin part of the
  momentum (`gordon_twice_belinfante`): that is where `g = 2` comes from. A model in which the
  charge rides with the momentum gets `g = 1` (`comoving_charge_g1`). Any orbit, a torus
  included, is covered by `no_orbit_gives_g2`.
* A free electromagnetic field cannot hold itself together: a localized, time-periodic,
  source-free Maxwell field is zero (`maxwell_laue`, Laue's theorem). A field electron needs
  something else that carries stress.
* A point charge circling at light speed radiates without bound (`circlePower_tendsto`). P1
  holds only with an added no-radiation postulate.
* Dirac's aether gauge, adopted by Hestenes 2025, is not the gauge in which P4 holds at
  `2m/ħ` (`planeWave_P4_diracGauge`).
* The Takabayasi angle is `0` or `π` only for plane waves. Superpositions take every `β`, with
  positive energy alone, and can pass through `ψψ̃ = 0` where the canonical form fails.

**Experimental predictions.** Every testable consequence derived here (`g = 2` from the Gordon
decomposition; under P4, the Zeeman shift of one Bohr magneton and BMT spin precession) is also
a prediction of standard Dirac theory, and agrees with experiment. Nothing proved here separates the zitter model from Dirac's by
experiment.

A proposed test looks for a resonance when the electron is driven, in its rest frame, at one of
two clock frequencies: de Broglie's `m/ħ` or the zitter frequency `2m/ħ` (P3). Special
relativity fixes the kinematics, not the existence. The one reported signal, an `8%` dip in
channeling near `81 MeV/c` (Catillon et al. 2008, unreplicated), sits at de Broglie's frequency
(`channeling_momenta`); Hestenes reaches it from the zitter clock only through a parametric
resonance, and the direct zitter resonance near `161.75 MeV/c` has not been measured. For real
photons, colliding `10 keV` X-rays head-on with an electron beam is the same collision, seen from
another frame, as gamma rays on free electrons at rest (`headOn_to_rest`): a beam of
`12.55 MeV` reaches `511 keV` (`m`), one of `25.6 MeV` reaches `1.022 MeV` (`2m`). A free
electron cannot absorb a photon (`absorption_forbidden`), so a resonance would need a new state
of mass `√3 m` or `√5 m`. Whether existing Compton data at `511 keV` already exclude one at `m`
has not been checked to the needed precision; at `2m` nothing constrains a narrow one. Under P4
the zitter phase drops out of the dynamics (`zitter_phase_decouples`), so P1–P5 with P4 predict
no resonance; Hestenes' proposed signal needs an extra dipole coupling at the charge, the first
horn of the dilemma above. The kinematics here neither predicts nor excludes one.

**In short.** The zitter is a faithful reading of free plane-wave solutions of the Dirac
equation, and Hestenes' rotor equation P4 is its semiclassical limit in a field, with `g = 2`.
As a model of a point charge it adds P1 and P5, which the Dirac equation does not supply, and in
its classical form (a charge whose orbit carries the spin) it is in tension with `g = 2`.

## What Hestenes 2025 proposes

*Gyromagnetics of the electron clock* (2025), paraphrased with its section and equation numbers,
and what this project says about each part:

* **Charge.** A point charge circles at `c`, radius `ħ/2mc`, about a centre of mass moving with
  the Dirac current (§VI.A–B, eqs 176–177, 197–199). This is P1: the radius is proved
  (`moving_zitter_radius`); a classical point charge there radiates without bound
  (`circlePower_tendsto`), so P1 needs a no-radiation postulate.
* **Spin.** A null "spindle" `S = m r ∧ u` whose zitter average is the spin (eqs 178–180): P5 in
  null form.
* **Momentum.** Carried along the charge's null velocity `u` (eqs 188–190). The charge and the
  momentum then circulate together, which gives `g = 1` (`comoving_charge_g1`).
* **Moment.** Not calculated. The Gordon term `∇·(ρS)` is read as the circulating charge's flow
  (§VI.F, eq 229). That puts the mass flow along the mean velocity, in tension with eq 188, and
  `no_orbit_gives_g2` shows it needs P5 or the classical moment given up.
* **Anomalous moment.** The circle thickened into a torus (§VI.E). Any orbit, a torus included,
  starts from the `g = 1` of `no_orbit_gives_g2`.
* **Mass.** Energy of the electron's own field in a polarizable vacuum with a position-dependent
  permittivity (§VIII). A free Maxwell field cannot hold itself together (`maxwell_laue`); the
  medium must carry stress, and the paper does not give that stress.
* **Gauge.** Dirac's 1951 aether gauge (§VII.A, §IX.A, eq 277). In it P4 at `2m/ħ` fails along
  every plane wave (`planeWave_P4_diracGauge`).
* **Takabayasi angle.** Read as the chirality of the charge's orbit and identified with the
  duality ("zilch") angle of the ambient field (§VI.E–F, §VII). Not tested here: open.
* **Stability.** No stress balance; stability against radiation is attributed to the zilch field
  (§IX.B–C), and the electron is described as a superconducting current loop (§VIII.A).

## Postulates

| | Statement | Status |
| --- | --- | --- |
| **P1** | The charge velocity is `u = e₀ + e₂`, with `e_μ = R γ_μ R̃` | Assumed: the model's own physical claim. It also needs that the charge **does not radiate**: a classical point charge on this circle radiates more than `mc²` per turn as `v → 1` (`zitter_radiates_rest_energy`, `circlePower_tendsto`) |
| **P2** | In the rest frame of the mean motion, `R(τ) = exp(−iσ₃ ωτ/2)` | Proved from Dirac–Hestenes (`movingWave_frame`) for `A = 0`; a local gauge can remove the rotation (`zitter_gauged_away`) |
| **P3** | `ω = 2m/ħ` | Proved from Dirac–Hestenes (`movingWave_zitter`) |
| **P4** | In a field `F`, `Ṙ = (e/2m) F R − (ω/2) R B` | Assumed: Hestenes' rotor equation; reduces to P2 when `F = 0` (`zitterInField_free`). Not implied by the coupled equation: holds along plane waves only in the gauge `e A·v = 0` (`planeWave_P4_iff`), and fails for some free solutions (`mixedWave_not_P4`). In the eikonal limit its velocity law holds for any `F` and gauge (`eikonal_lorentz`), its frequency only where `e A·v = 0` (`eikonal_phase_rate`), and its spin law is not fixed (`eikonal_spin_free`). **At first order in `ħ` P4 holds exactly, with `g = 2`, along the flow in that gauge (`semiclassical_P4`)** |
| **P5** | The electron's angular momentum is `m r ∧ ṙ`, the rest mass carried by the charge | Assumed: `m ṙ` is not a derived momentum for a light-speed charge. Not the orbital angular momentum of the Tetrode tensor (`tetrode_rest`); the spin is the orbital angular momentum of the Belinfante flow `½∇×s` (`belinfante_angular_momentum`), a property of the wave, not of a point charge |

## Files

| File | Contents |
| --- | --- |
| [`STA.lean`](Zitter/STA.lean) | The spacetime algebra `Cl(1,3)`, signature `(+,−,−,−)`; the pseudoscalar `I`; the `sta_norm` tactic |
| [`Rotor.lean`](Zitter/Rotor.lean) | The spin-plane bivector `iσ₃ = γ₂γ₁` and its rotor `R(θ)` |
| [`Kinematics.lean`](Zitter/Kinematics.lean) | The helix in the rest frame: lightlike velocity, radius, spin |
| [`Dirac.lean`](Zitter/Dirac.lean) | The Dirac–Hestenes equation, plane waves, mass shell, P2 and P3 at rest |
| [`Lorentz.lean`](Zitter/Lorentz.lean) | Lorentz rotors as Mathlib's `spinGroup`; `v ↦ RvR̃` is an isometry; boosts |
| [`Covariance.lean`](Zitter/Covariance.lean) | All of the above in any inertial frame |
| [`Finite.lean`](Zitter/Finite.lean) | The algebra is 16-dimensional; a norm on it; product rule for curves |
| [`Field.lean`](Zitter/Field.lean) | The electromagnetic field: Lorentz force, spin precession, `g = 2`, Zeeman shift |
| [`Gauge.lean`](Zitter/Gauge.lean) | Gauge invariance; what it fixes (current, spin, helix) and what it does not (the charge's phase) |
| [`Matrix.lean`](Zitter/Matrix.lean) | The Dirac matrices as a representation of the algebra; the matrix Dirac equation ⇔ Dirac–Hestenes |
| [`Canonical.lean`](Zitter/Canonical.lean) | The canonical form `ψ = (ρe^{Iβ})^{1/2} R`; the Dirac current is `ρ` times a unit timelike vector |
| [`Coupling.lean`](Zitter/Coupling.lean) | Minimal coupling; local gauge covariance; the zitter rotation gauged away; covariant frequency; no gauge-invariant charge position |
| [`Bilinear.lean`](Zitter/Bilinear.lean) | Fierz identities; the current; singular spinors; the Takabayasi angle of plane waves |
| [`Gordon.lean`](Zitter/Gordon.lean) | The Gordon decomposition; magnetization `(e/m) S`; the loop moment of the circulating charge |
| [`Torque.lean`](Zitter/Torque.lean) | The field `F = ∇∧A` and its gauge invariance; P4 tested against the coupled Dirac equation |
| [`Singular.lean`](Zitter/Singular.lean) | Spinors with `ψψ̃ = 0`: fixed by an idempotent; the factorization `λ V ½(1 + σ₃) W̃` |
| [`SpinGroup.lean`](Zitter/SpinGroup.lean) | Mathlib's spin group is the group of unit even elements; all rotors are orthochronous |
| [`Tetrode.lean`](Zitter/Tetrode.lean) | The Tetrode tensor; the spin as orbital angular momentum of the Belinfante flow; P5 tested |
| [`Eikonal.lean`](Zitter/Eikonal.lean) | `ψ = L exp(−iσ₃S/ħ)`: the exact equation, the eikonal limit, and which parts of P4 it gives |
| [`Transport.lean`](Zitter/Transport.lean) | The order-`ħ` solvability condition, the transport equation, and P4 with `g = 2` |
| [`Takabayasi.lean`](Zitter/Takabayasi.lean) | Free solutions with every Takabayasi angle, with or without negative energy; one passing through `ψψ̃ = 0` |
| [`Belinfante.lean`](Zitter/Belinfante.lean) | The antisymmetric part of the Tetrode tensor is `I(∇∧s)`; the Belinfante tensor and its flow `½∇×s`, derived |
| [`Laue.lean`](Zitter/Laue.lean) | The virial identity; Laue's theorem; Maxwell's tensor, conserved from Maxwell's equations; no self-held free field |
| [`Aether.lean`](Zitter/Aether.lean) | Dirac's aether gauge and P4 |
| [`Circulation.lean`](Zitter/Circulation.lean) | The charge's spin current is twice the momentum's; co-moving charge gives `g = 1` |
| [`Radiation.lean`](Zitter/Radiation.lean) | Liénard's power on a circle; unbounded at light speed; on P1's circle |
| [`Resonance.lean`](Zitter/Resonance.lean) | Kinematics of a resonance search at `ħω = m` or `2m`: no free absorption, invariant mass `√3 m` or `√5 m`, head-on X-rays as photons on an electron at rest, channeling momenta |
| [`Darwin.lean`](Zitter/Darwin.lean) | The point-charge dilemma: a charge on P1's circle gives `g = 1` and a third of the Darwin term; under P4 the zitter phase drops out |

Every theorem is listed, with a one-line meaning, in [THEOREMS.md](THEOREMS.md).

## Build

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
git clone https://github.com/shreeve/zitter && cd zitter
lake exe cache get   # downloads compiled Mathlib, once
lake build
```

A clean build prints no errors. Check that a theorem rests only on Lean's standard axioms with
`#print axioms Zitter.movingWave_frame`.

## Conventions

* Units `c = 1`; `ħ` and `m` stay symbolic.
* `γ₀² = 1`, `γₖ² = −1`, `I = γ₀γ₁γ₂γ₃`, `σₖ = γₖγ₀`, and `iσ₃ = γ₂γ₁`.
* `R̃` is Mathlib's `reverse`. A rotor is an element of `spinGroup Q`.
* Partial derivatives of algebra-valued fields (`Dirac.lean`) are weak: tested against every
  linear functional. They are proved unique, so the equations are the real ones, not weaker
  stand-ins.
* Curves in the algebra (`Field.lean`) use Mathlib's ordinary `HasDerivAt`, through a norm on
  the 16-dimensional algebra (`Finite.lean`). Every norm on a finite-dimensional space gives the
  same derivatives.

## Roadmap

- [x] Spacetime algebra foundations
- [x] Zitter kinematics in the rest frame
- [x] Lorentz covariance
- [x] Dirac → zitter for free plane waves, in every frame
- [x] The electromagnetic field: rotor equation of motion, Lorentz force, `g = 2`
- [x] The matrix Dirac equation ⇔ Dirac–Hestenes
- [x] The canonical form `ψ = (ρe^{Iβ})^{1/2} R` (for `ψψ̃ ≠ 0`)
- [x] Minimal coupling and local gauge covariance; what the gauge does and does not fix
- [x] Takabayasi angle of plane waves; Fierz identities; the current of spinors with `ψψ̃ = 0`
- [x] The Takabayasi angle beyond plane waves: every `β` occurs, with positive energy alone;
  solutions can pass through `ψψ̃ = 0`
- [x] A factorization of spinors with `ψψ̃ = 0`: `ψ = λ V ½(1 + σ₃) W̃`
- [x] Gordon decomposition; the magnetic moment of a circulating lightlike charge
- [x] Hestenes' account of the factor of two (2025 paper), checked: it needs P5 or the classical moment given up
- [x] P4 from the coupled Dirac equation: the assumptions it needs (exact for plane waves; counterexamples)
- [x] P4 for `F ≠ 0` in the eikonal limit: velocity law yes, frequency in a gauge, spin law not at
  leading order
- [x] P4's spin precession from the next (transport) order of the WKB expansion: P4 with `g = 2`
- [x] P5 from an energy-momentum tensor: not from Tetrode's; the spin is the moment of the Belinfante flow
- [x] The Belinfante term `½∇×s` derived from the Dirac tensor in STA: the antisymmetric part of
  Tetrode's tensor is `I(∇∧s)`
- [x] Obstructions: Laue's theorem for a free field; the aether gauge; charge vs momentum
  circulation; radiation at light speed
- [x] Kinematics of a resonance search at `ħω = m` or `2m`: head-on X-rays are photons on a free
  electron at rest; a resonance needs a state of mass `√3 m` or `√5 m`; the channeling momenta
- [x] The point-charge dilemma: `g = 1` and a third of the Darwin term, or an unobservable charge

Not pursued: the anomalous moment `g − 2`, quantum field theory, a derivation of Liénard's
formula, the boosted circulation, and the qualitative parts of Hestenes 2025 (the zilch angle).
None comes with a quantitative proposal the formalization could check.

## References

* M. Laue, "Zur Dynamik der Relativitätstheorie", *Annalen der Physik* **35**, 524 (1911).
* A. Liénard, "Champ électrique et magnétique produit par une charge électrique concentrée en un
  point et animée d'un mouvement quelconque", *L'Éclairage Électrique* **16** (1898).
* W. Gordon, "Der Strom der Diracschen Elektronentheorie", *Zeitschrift für Physik* **50**, 630
  (1928).
* F. J. Belinfante, "On the spin angular momentum of mesons", *Physica* **6**, 887 (1939).
* F. J. Belinfante, "On the current and the density of the electric charge, the energy, the
  linear momentum and the angular momentum of arbitrary fields", *Physica* **7**, 449 (1940).
* L. Rosenfeld, "Sur le tenseur d'impulsion-énergie", *Mémoires de l'Académie royale de
  Belgique, Classe des Sciences* **18**, fasc. 6 (1940).
* P. A. M. Dirac, "Is there an Æther?", *Nature* **168**, 906 (1951).
* D. Hestenes, *Space-Time Algebra* (1966; 2nd ed. Birkhäuser, 2015).
* D. Hestenes, "Local observables in the Dirac theory", *Journal of Mathematical Physics* **14**,
  893 (1973).
* D. Hestenes, "Zitterbewegung in Quantum Mechanics", *Foundations of Physics* **40**, 1 (2010).
* P. Catillon et al., "A search for the de Broglie particle internal clock by means of electron
  channeling", *Foundations of Physics* **38**, 659 (2008).
* D. Hestenes, "Reading the electron clock", arXiv:0802.3227 (2008).
* D. Hestenes, "Quantum Mechanics of the Electron Particle-Clock", arXiv:1910.10478 (2019).
* D. Hestenes, "Gyromagnetics of the electron clock" (2025).
* C. Doran and A. Lasenby, *Geometric Algebra for Physicists* (Cambridge, 2003).

## License

[Apache 2.0](LICENSE), the same as Mathlib.
