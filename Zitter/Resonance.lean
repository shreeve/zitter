/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Radiation

/-!
# Kinematics of a resonance search at `ħω = m` or `2m`

A proposed test of the zitter model looks for a resonance when an electron is driven at one of
its internal clock frequencies, seen in its own rest frame. Two clocks are on offer:

* **de Broglie's**, frequency `m/ħ`: the clock at whose frequency the 2008 channeling dip sits.
  The reported dip near `81 MeV/c` sits where the electron, in its rest frame, passes one atom per
  period `h/m` (`channeling_resonance`, `channeling_momenta`). Hestenes reaches it from the zitter
  clock only through a parametric (Mathieu) resonance at half the zitter frequency, so the
  kinematics alone cannot tell the two clocks apart.
* **The zitter clock**, frequency `2m/ħ` (P3). Its direct channeling resonance is near
  `161.75 MeV/c`, which has not been measured.

In a photon–electron collision these are a photon of energy `m` or `2m` in the electron's rest
frame. This file proves the special-relativistic kinematics such a search rests on. It is pure
kinematics: four-momenta and the Minkowski product. Nothing here is specific to the zitter model,
and nothing here predicts or excludes a resonance. P1–P5 do not predict one either: under P4 the
zitter phase drops out of the dynamics (`zitter_phase_decouples`), so P4 predicts none. A signal
needs an extra coupling at the charge, as in Hestenes' rotating dipole: the first horn of the
point-charge dilemma (`point_charge_dilemma`).

**The rest-frame photon energy** (`restEnergy`). For an electron of mass `m` and momentum `p`
and a photon of momentum `k`, the photon's energy in the electron's rest frame is `p·k / m`. It
is Lorentz invariant (`restEnergy_lorentz`) and equals `k⁰` when the electron is at rest
(`restEnergy_rest`).

**A free electron cannot absorb a photon** (`absorption_forbidden`). For a future-pointing
electron and a nonzero future-pointing photon, `p·k > 0` (`mdot_pos_of_timelike_lightlike`), so
`(p + k)² > m²`: the sum is never the momentum of an electron. A bound electron can absorb one,
because the atom takes the recoil.

**The invariant mass** (`invariant_mass_sq`). `(p + k)² = m² + 2m E`, with `E` the rest-frame
photon energy. At `E = m` it is `3m²` (`deBroglie_invariant_mass`), and at `E = 2m` it is `5m²`
(`resonance_invariant_mass`): a resonance in electron–photon scattering there would be an
intermediate state of mass `√3 m ≈ 0.885 MeV` or `√5 m ≈ 1.14 MeV`, which is not an electron.

**Head-on collisions** (`headOn_restEnergy`, `headOn_to_rest`). An electron of rapidity `η`
(`γ = cosh η`, `γβ = sinh η`) meeting a photon of energy `E` head-on sees the photon with energy
`γ(1 + β) E = e^η E`. The boost of rapidity `−η` carries the collision to a photon of energy
`e^η E` hitting a free electron at rest: the two set-ups are the same collision seen from two
frames. So colliding X-rays with a beam probes exactly what gamma rays of energy `e^η E` probe
on free electrons at rest; for `E_rest = m` those are `511 keV` annihilation photons. A fixed
target is not the same: its electrons are bound, which smears the rest-frame energy by a few keV,
and at `1.022 MeV` pair production in the nuclear field begins. The equivalence used here is for
a head-on collision; at a crossing angle `θ` the rest-frame energy is `γ(1 − β cos θ) E`.

**The numbers** (`headOn_energy_at`, `xray_beam_energy`, `xray_beam_energy_deBroglie`). Reaching
`E_rest = a` with photons of energy `E` needs electron energy `m cosh η = (a/E + E/a) m / 2`. For
`E = 10 keV` and `m = 511 keV` the kinetic energy is exactly `12.55005 MeV` for `a = m` and
`25.6036 MeV` for `a = 2m`; one scan of the beam energy covers both.

**Channeling** (`crossingRate`, `channeling_resonance`, `channeling_momenta`). An electron of
rapidity `η` along a row of atoms spaced `d` passes them, in its rest frame, at the rate
`γβ/d = sinh η / d` (spacing contracted to `d/γ`, speed `β`); in the lab that is `v/d` against a
clock slowed to `ν/γ`. The rate matches a clock of energy `n m` (`n = 1` de Broglie, `n = 2`
zitter) exactly when the momentum is `m sinh η = n m² d / h`. For silicon `⟨110⟩`
(`d = 3.84 Å`) that is `80.87 MeV/c` and `161.75 MeV/c`. Channeling transfers a spacelike
momentum `2π/d` from the lattice, not a real photon, so it is not the same test as a
photon–electron collision.

Throughout, `m` is the electron's mass, physically `m > 0`; the theorems hold for any `m ≠ 0`
(for `m < 0` read `√5 m` as `√5 |m|`).
-/

noncomputable section

namespace Zitter

open Real CliffordAlgebra

/-- The energy of the photon `k` in the rest frame of an electron of mass `m` and momentum `p`:
`p·k / m`. It is Lorentz invariant (`restEnergy_lorentz`) and is `k⁰` for an electron at rest
(`restEnergy_rest`), so it is the rest-frame energy whenever a Lorentz transformation takes `p`
to rest; that is shown here for the beam electron (`headOn_to_rest`), not for a general `p`. -/
def restEnergy (m : ℝ) (p k : Spacetime) : ℝ := mdot p k / m

/-- With the electron at rest, the rest-frame energy is the photon's time component. -/
theorem restEnergy_rest {m : ℝ} (hm : m ≠ 0) (k : Spacetime) :
    restEnergy m ![m, 0, 0, 0] k = k 0 := by
  simp only [restEnergy, mdot]
  simp
  field_simp

/-- The rest-frame energy is the same in every frame. -/
theorem restEnergy_lorentz {R : STA} (hR : R ∈ spinGroup Q) (m : ℝ) (p k : Spacetime) :
    restEnergy m (lorentz hR p) (lorentz hR k) = restEnergy m p k := by
  simp only [restEnergy, mdot_lorentz]

/-- A future-pointing particle of nonzero mass and a nonzero future-pointing lightlike vector
have positive Minkowski product. -/
theorem mdot_pos_of_timelike_lightlike {m : ℝ} (hm : m ≠ 0) {p k : Spacetime} (hp : Q p = m ^ 2)
    (hp0 : 0 < p 0) (hk : Q k = 0) (hk0 : 0 < k 0) : 0 < mdot p k := by
  rw [Q_apply] at hp hk
  have hm2 : 0 < m ^ 2 := by positivity
  have hcs : (p 1 * k 1 + p 2 * k 2 + p 3 * k 3) ^ 2 ≤
      (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
    nlinarith [sq_nonneg (p 1 * k 2 - p 2 * k 1), sq_nonneg (p 1 * k 3 - p 3 * k 1),
      sq_nonneg (p 2 * k 3 - p 3 * k 2)]
  have hlt : (p 1 * k 1 + p 2 * k 2 + p 3 * k 3) ^ 2 < (p 0 * k 0) ^ 2 := by
    have hk2 : 0 < k 0 ^ 2 := by positivity
    nlinarith
  have hpk : 0 < p 0 * k 0 := mul_pos hp0 hk0
  have : p 1 * k 1 + p 2 * k 2 + p 3 * k 3 < p 0 * k 0 := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  simp only [mdot]
  linarith

/-- **The invariant mass.** `(p + k)² = m² + 2m E`, `E` the photon's rest-frame energy. -/
theorem invariant_mass_sq {m : ℝ} (hm : m ≠ 0) {p k : Spacetime} (hp : Q p = m ^ 2)
    (hk : Q k = 0) : Q (p + k) = m ^ 2 + 2 * m * restEnergy m p k := by
  have h := two_mdot p k
  simp only [restEnergy]
  field_simp
  linarith

/-- **A free electron cannot absorb a photon.** For a future-pointing electron and a nonzero
future-pointing photon, `(p + k)² > m²`, so `p + k` is not an electron's momentum. A bound
electron can absorb a photon: the atom takes the recoil. -/
theorem absorption_forbidden {m : ℝ} (hm : m ≠ 0) {p k : Spacetime} (hp : Q p = m ^ 2)
    (hp0 : 0 < p 0) (hk : Q k = 0) (hk0 : 0 < k 0) : m ^ 2 < Q (p + k) := by
  have h := two_mdot p k
  have := mdot_pos_of_timelike_lightlike hm hp hp0 hk hk0
  linarith

/-- **The invariant mass at rest-frame energy `n m`** is `√(1 + 2n) m`. -/
theorem invariant_mass_of_restEnergy {m n : ℝ} (hm : m ≠ 0) {p k : Spacetime} (hp : Q p = m ^ 2)
    (hk : Q k = 0) (hE : restEnergy m p k = n * m) : Q (p + k) = (1 + 2 * n) * m ^ 2 := by
  rw [invariant_mass_sq hm hp hk, hE]
  ring

/-- **At de Broglie's energy the invariant mass is `√3 m`.** If the photon has energy `m` in the
electron's rest frame, `(p + k)² = 3m²`. -/
theorem deBroglie_invariant_mass {m : ℝ} (hm : m ≠ 0) {p k : Spacetime} (hp : Q p = m ^ 2)
    (hk : Q k = 0) (hE : restEnergy m p k = m) : Q (p + k) = 3 * m ^ 2 := by
  rw [invariant_mass_of_restEnergy (n := 1) hm hp hk (by rw [hE]; ring)]
  ring

/-- **At the zitter energy the invariant mass is `√5 m`.** If the photon has energy `2m` in the
electron's rest frame, `(p + k)² = 5m²`. -/
theorem resonance_invariant_mass {m : ℝ} (hm : m ≠ 0) {p k : Spacetime} (hp : Q p = m ^ 2)
    (hk : Q k = 0) (hE : restEnergy m p k = 2 * m) : Q (p + k) = 5 * m ^ 2 := by
  rw [invariant_mass_sq hm hp hk, hE]
  ring

/-- An electron of mass `m` and rapidity `η` along `γ₁`: `m(cosh η, sinh η, 0, 0)`. -/
def beamElectron (m η : ℝ) : Spacetime := ![m * cosh η, m * sinh η, 0, 0]

/-- A photon of energy `E` moving along `−γ₁`, head-on into the beam: `E(1, −1, 0, 0)`. -/
def headOnPhoton (E : ℝ) : Spacetime := ![E, -E, 0, 0]

/-- The beam electron is on the mass shell. -/
theorem Q_beamElectron (m η : ℝ) : Q (beamElectron m η) = m ^ 2 := by
  simp only [beamElectron, Q_apply]
  simp
  nlinarith [cosh_sq_sub_sinh_sq η]

/-- The head-on photon is lightlike. -/
theorem Q_headOnPhoton (E : ℝ) : Q (headOnPhoton E) = 0 := by
  simp only [headOnPhoton, Q_apply]
  simp

/-- **Head-on, the photon's rest-frame energy is `γ(1 + β)E = e^η E`.** -/
theorem headOn_restEnergy {m : ℝ} (hm : m ≠ 0) (η E : ℝ) :
    restEnergy m (beamElectron m η) (headOnPhoton E) = (cosh η + sinh η) * E ∧
      restEnergy m (beamElectron m η) (headOnPhoton E) = exp η * E := by
  have h : restEnergy m (beamElectron m η) (headOnPhoton E) = (cosh η + sinh η) * E := by
    simp only [restEnergy, beamElectron, headOnPhoton, mdot]
    simp
    field_simp
    rw [← cosh_add_sinh]
  exact ⟨h, by rw [h, cosh_add_sinh]⟩

/-- The boost of rapidity `α` along `γ₁` acts on the `γ₀γ₁` plane by the hyperbolic rotation. -/
theorem boost_lorentz_plane (α a b : ℝ) :
    lorentz (boost_mem_spin α) ![a, b, 0, 0] =
      ![a * cosh α + b * sinh α, a * sinh α + b * cosh α, 0, 0] := by
  apply vec_injective
  have hc : cosh α = cosh (α / 2) * cosh (α / 2) + sinh (α / 2) * sinh (α / 2) := by
    rw [← cosh_add]; ring_nf
  have hs : sinh α = 2 * (sinh (α / 2) * cosh (α / 2)) := by
    rw [show α = 2 * (α / 2) by ring, sinh_two_mul]; ring_nf
  rw [vec_lorentz, vec_eq, vec_eq, hc, hs]
  simp only [boost, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_smul, add_zero, map_add, map_smul, reverse.map_mul, reverse_γ, reverse.map_one]
  sta_norm
  match_scalars <;> ring

/-- **The head-on collision is a photon hitting a free electron at rest, seen from another frame.**
The boost of rapidity `−η` takes the beam electron to rest and the head-on photon of energy `E`
to a photon of energy `e^η E`. -/
theorem headOn_to_rest (m η E : ℝ) :
    lorentz (boost_mem_spin (-η)) (beamElectron m η) = ![m, 0, 0, 0] ∧
      lorentz (boost_mem_spin (-η)) (headOnPhoton E) = ![exp η * E, -(exp η * E), 0, 0] := by
  refine ⟨?_, ?_⟩
  · rw [beamElectron, boost_lorentz_plane]
    have h := cosh_sq_sub_sinh_sq η
    ext i; fin_cases i <;> simp [cosh_neg, sinh_neg]
    · linear_combination m * h
    · ring
  · rw [headOnPhoton, boost_lorentz_plane]
    ext i; fin_cases i <;> simp [cosh_neg, sinh_neg]
    · linear_combination E * cosh_add_sinh η
    · linear_combination -E * cosh_add_sinh η

/-- **Beam energy for a rest-frame energy `a`.** If photons of energy `E` meet the beam head-on
with rest-frame energy `a ≠ 0`, the electron's energy is `m cosh η = (a/E + E/a) m / 2`. -/
theorem headOn_energy_at {m E η a : ℝ} (hm : 0 < m) (ha : a ≠ 0)
    (h : restEnergy m (beamElectron m η) (headOnPhoton E) = a) :
    m * cosh η = (a / E + E / a) * m / 2 := by
  rw [(headOn_restEnergy hm.ne' η E).2] at h
  have hE : E ≠ 0 := by rintro rfl; simp at h; exact ha h.symm
  have hx : exp η = a / E := by field_simp; linarith
  rw [cosh_eq, exp_neg, hx]
  field_simp

/-- **Beam energy for the zitter energy.** If photons of energy `E` meet the beam head-on
with rest-frame energy `2m`, the electron's energy is `m cosh η = (2m/E + E/2m) m / 2`. -/
theorem headOn_energy {m E η : ℝ} (hm : 0 < m)
    (h : restEnergy m (beamElectron m η) (headOnPhoton E) = 2 * m) :
    m * cosh η = (2 * m / E + E / (2 * m)) * m / 2 :=
  headOn_energy_at hm (by positivity) h

/-- **Non-vacuity.** Any rest-frame energy `a > 0` is reached for any photon energy `E > 0`, at
rapidity `log (a/E)`. For `E < a` the rapidity is positive and the beam meets the photon head-on;
for `E > a` it is negative and the photon overtakes the electron. -/
theorem restEnergy_reachable {m E a : ℝ} (hm : 0 < m) (hE : 0 < E) (ha : 0 < a) :
    restEnergy m (beamElectron m (log (a / E))) (headOnPhoton E) = a := by
  rw [(headOn_restEnergy hm.ne' _ E).2, exp_log (by positivity)]
  field_simp

/-- **Non-vacuity.** The zitter energy is reached for any photon energy `E > 0`, at rapidity
`log (2m/E)`. For `E < 2m` the rapidity is positive and the beam meets the photon head-on; for
`E > 2m` it is negative and the photon overtakes the electron. -/
theorem resonance_reachable {m E : ℝ} (hm : 0 < m) (hE : 0 < E) :
    restEnergy m (beamElectron m (log (2 * m / E))) (headOnPhoton E) = 2 * m :=
  restEnergy_reachable hm hE (by positivity)

/-- **10 keV X-rays.** With `m = 511 keV`, photons of `10 keV` reach `2m` head-on when the beam's
kinetic energy `m cosh η − m` is `25603.6 keV`, that is `25.6036 MeV`. -/
theorem xray_beam_energy {η : ℝ}
    (h : restEnergy 511 (beamElectron 511 η) (headOnPhoton 10) = 2 * 511) :
    511 * cosh η - 511 = 256036 / 10 := by
  rw [headOn_energy (by norm_num) h]
  norm_num

/-- **10 keV X-rays at de Broglie's energy.** With `m = 511 keV`, photons of `10 keV` reach `m`
head-on when the beam's kinetic energy `m cosh η − m` is `12550.05 keV`, that is `12.55005 MeV`. -/
theorem xray_beam_energy_deBroglie {η : ℝ}
    (h : restEnergy 511 (beamElectron 511 η) (headOnPhoton 10) = 511) :
    511 * cosh η - 511 = 1255005 / 100 := by
  rw [headOn_energy_at (by norm_num) (by norm_num) h]
  norm_num

/-- The rate, in its own rest frame, at which an electron of rapidity `η` passes the atoms of a
row spaced `d`: `γβ/d = sinh η / d` (spacing contracted to `d/γ`, speed `β`). Physically `d > 0`
and `η > 0`; the theorems that use it assume `d ≠ 0`. -/
def crossingRate (d η : ℝ) : ℝ := sinh η / d

/-- In the lab the electron passes atoms at `v/d = tanh η / d`; its own clock runs slow by
`γ = cosh η`, so the rest-frame rate is `γ` times the lab rate. -/
theorem crossingRate_lab (d η : ℝ) : crossingRate d η = cosh η * (tanh η / d) := by
  rw [crossingRate, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos η).ne']

/-- **The channeling resonance.** The electron meets one atom per period of a clock of energy
`n m` (frequency `n m / h`), in its rest frame, exactly when its momentum is
`m sinh η = n m² d / h`. `n = 1` is de Broglie's clock, `n = 2` the zitter clock. -/
theorem channeling_resonance {m d h n η : ℝ} (hm : m ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0) :
    h * crossingRate d η = n * m ↔ m * sinh η = n * m ^ 2 * d / h := by
  rw [crossingRate]
  constructor <;> intro H <;> field_simp at H ⊢ <;> linear_combination H

/-- **Non-vacuity of `channeling_resonance`.** An electron at rest passes no atoms, so it meets no
clock of nonzero energy. -/
theorem crossingRate_rest (d : ℝ) : crossingRate d 0 = 0 := by simp [crossingRate]

/-- **The channeling momenta for silicon `⟨110⟩`.** The right side `n m² d / h` of
`channeling_resonance`, in numbers: with `m = 511 keV`, `d = 384 pm` and `hc = 1239.84198 keV·pm`
it is, in `keV/c`, between `80870` and `80880` (`80.87 MeV/c`) for de Broglie's clock (`n = 1`,
where the 2008 dip was reported) and between `161740` and `161760` (`161.75 MeV/c`) for the zitter
clock (`n = 2`). -/
theorem channeling_momenta :
    (80870 : ℝ) < 1 * 511 ^ 2 * 384 / 1239.84198 ∧ (1 * 511 ^ 2 * 384 / 1239.84198 : ℝ) < 80880 ∧
      (161740 : ℝ) < 2 * 511 ^ 2 * 384 / 1239.84198 ∧
      (2 * 511 ^ 2 * 384 / 1239.84198 : ℝ) < 161760 := by
  norm_num

/-- **Non-vacuity of `absorption_forbidden`.** Its hypotheses all hold for an electron at rest
and a photon along `γ₁`, and none can be dropped. With `m = 1`:
* a spacelike `k = (1/4, 3/4, 0, 0)` with `k⁰ > 0` gives `(p + k)² = m²`, an electron again;
* a past-pointing photon `k = (−1/2, 1/2, 0, 0)` gives `(p + k)² = 0 < m²`;
* a past-pointing `p = (−1, 0, 0, 0)` with `k = (1, 1, 0, 0)` gives `(p + k)² = −1 < m²`;
* with `m = 0`, `p = k = (1, 1, 0, 0)` gives `(p + k)² = 0 = m²`. -/
theorem absorption_hypotheses_sharp :
    (Q ![1, 0, 0, 0] = (1 : ℝ) ^ 2 ∧ (0 : ℝ) < 1 ∧ Q ![1, 1, 0, 0] = 0 ∧ (0 : ℝ) < 1) ∧
      (Q ![1 / 4, 3 / 4, 0, 0] < 0 ∧ Q (![1, 0, 0, 0] + ![1 / 4, 3 / 4, 0, 0]) = (1 : ℝ) ^ 2) ∧
      (Q ![-1 / 2, 1 / 2, 0, 0] = 0 ∧ Q (![1, 0, 0, 0] + ![-1 / 2, 1 / 2, 0, 0]) ≤ (1 : ℝ) ^ 2) ∧
      (Q ![-1, 0, 0, 0] = (1 : ℝ) ^ 2 ∧ Q (![-1, 0, 0, 0] + ![1, 1, 0, 0]) ≤ (1 : ℝ) ^ 2) ∧
      (Q ![1, 1, 0, 0] = (0 : ℝ) ^ 2 ∧ Q (![1, 1, 0, 0] + ![1, 1, 0, 0]) ≤ (0 : ℝ) ^ 2) := by
  simp only [Q_apply]
  norm_num

end Zitter
