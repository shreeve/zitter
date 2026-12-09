/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Radiation

/-!
# Kinematics of a resonance search at `ħω = 2m`

A proposed test of the zitter model looks for a resonance when a photon meets an electron with
energy `2m` (`2mc²`, the zitter frequency `2m/ħ` times `ħ`) in the electron's rest frame, for
example by colliding X-rays head-on with a relativistic electron beam. This file proves the
special-relativistic kinematics such a search rests on. It is pure kinematics: four-momenta and
the Minkowski product. Nothing here is specific to the zitter model, and nothing here predicts
or excludes a resonance.

**The rest-frame photon energy** (`restEnergy`). For an electron of mass `m` and momentum `p`
and a photon of momentum `k`, the photon's energy in the electron's rest frame is `p·k / m`. It
is Lorentz invariant (`restEnergy_lorentz`) and equals `k⁰` when the electron is at rest
(`restEnergy_rest`).

**A free electron cannot absorb a photon** (`absorption_forbidden`). For a future-pointing
electron and a nonzero future-pointing photon, `p·k > 0` (`mdot_pos_of_timelike_lightlike`), so
`(p + k)² > m²`: the sum is never the momentum of an electron. A bound electron can absorb one,
because the atom takes the recoil.

**The invariant mass** (`invariant_mass_sq`). `(p + k)² = m² + 2m E`, with `E` the rest-frame
photon energy. At `E = 2m` it is `5m²` (`resonance_invariant_mass`): a resonance in
electron–photon scattering there would be an intermediate state of mass `√5 m ≈ 1.14 MeV`,
which is not an electron.

**Head-on collisions** (`headOn_restEnergy`, `headOn_to_rest`). An electron of rapidity `η`
(`γ = cosh η`, `γβ = sinh η`) meeting a photon of energy `E` head-on sees the photon with energy
`γ(1 + β) E = e^η E`. The boost of rapidity `−η` carries the collision to a photon of energy
`e^η E` hitting a free electron at rest: the two set-ups are the same collision seen from two
frames. So colliding X-rays with a beam probes exactly what gamma rays of energy `e^η E` probe
on free electrons at rest. A fixed target is not the same: its electrons are bound, and at
`1.022 MeV` pair production in the nuclear field begins. The equivalence used here is for a
head-on collision; at a crossing angle `θ` the rest-frame energy is `γ(1 − β cos θ) E`.

**The numbers** (`headOn_energy`, `xray_beam_energy`). Reaching `E_rest = 2m` with photons of
energy `E` needs electron energy `m cosh η = (2m/E + E/2m) m / 2`; for `E = 10 keV` and
`m = 511 keV` the kinetic energy is exactly `25.6036 MeV`.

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

/-- **Beam energy for the zitter energy.** If photons of energy `E` meet the beam head-on
with rest-frame energy `2m`, the electron's energy is `m cosh η = (2m/E + E/2m) m / 2`. -/
theorem headOn_energy {m E η : ℝ} (hm : 0 < m)
    (h : restEnergy m (beamElectron m η) (headOnPhoton E) = 2 * m) :
    m * cosh η = (2 * m / E + E / (2 * m)) * m / 2 := by
  rw [(headOn_restEnergy hm.ne' η E).2] at h
  have hE : E ≠ 0 := by rintro rfl; simp at h; linarith
  have hx : exp η = 2 * m / E := by field_simp; linarith
  rw [cosh_eq, exp_neg, hx]
  field_simp

/-- **Non-vacuity.** The zitter energy is reached for any photon energy `E > 0`, at rapidity
`log (2m/E)`. For `E < 2m` the rapidity is positive and the beam meets the photon head-on; for
`E > 2m` it is negative and the photon overtakes the electron. -/
theorem resonance_reachable {m E : ℝ} (hm : 0 < m) (hE : 0 < E) :
    restEnergy m (beamElectron m (log (2 * m / E))) (headOnPhoton E) = 2 * m := by
  rw [(headOn_restEnergy hm.ne' _ E).2, exp_log (by positivity)]
  field_simp

/-- **10 keV X-rays.** With `m = 511 keV`, photons of `10 keV` reach `2m` head-on when the beam's
kinetic energy `m cosh η − m` is `25603.6 keV`, that is `25.6036 MeV`. -/
theorem xray_beam_energy {η : ℝ}
    (h : restEnergy 511 (beamElectron 511 η) (headOnPhoton 10) = 2 * 511) :
    511 * cosh η - 511 = 256036 / 10 := by
  rw [headOn_energy (by norm_num) h]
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
