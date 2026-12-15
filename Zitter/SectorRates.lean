/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MassBounds

/-!
# Resolving the kinetic time momentum in the two β sectors

Reuse the free rest projectors P and 1−P. Their weights on a
charged time slab are strictly positive. On a momentum-density
return, the field shifts both signed mean rates downward. Their
difference depends on the sign of the total energy. These are
means, not assertions of monochromatic time dependence.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


private abbrev β₀ := CorrelationCircle.B
variable {c d : ℝ}

private abbrev plus := CorrelationCircle.P
private abbrev minus : CorrelationCircle.M := 1 - CorrelationCircle.P
variable {E F s : ℝ}

theorem beta_sector_entries (u : Col) :
    plus.mulVec u = ![u 0, u 1, 0, 0] ∧ minus.mulVec u = ![0, 0, u 2, u 3] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [plus, minus, CorrelationCircle.P, CorrelationCircle.B, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem beta_pair (u v : Col) :
    columnPair (plus.mulVec u) v =
      (1/2) * (columnPair u v + columnPair (β₀.mulVec u) v) ∧
    columnPair (minus.mulVec u) v =
      (1/2) * (columnPair u v - columnPair (β₀.mulVec u) v) := by
  have w : plus.mulVec u = (1/2:ℝ) • (u + β₀.mulVec u) := by
    unfold plus CorrelationCircle.P
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  have z : minus.mulVec u = (1/2:ℝ) • (u + (-1:ℝ) • β₀.mulVec u) := by
    unfold minus
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change u - plus.mulVec u = _
    rw [w]
    module
  rw [w, z, columnPair_smul, columnPair_add, columnPair_smul, columnPair_add, columnPair_smul]
  exact ⟨rfl, by ring⟩

private theorem beta_weights (u : Col) :
    waveCurrent (plus.mulVec u) 0 = (1/2) * (waveCurrent u 0 + scalarDensity u) ∧
    waveCurrent (minus.mulVec u) 0 = (1/2) * (waveCurrent u 0 - scalarDensity u) := by
  have h := beta_pair u u
  have j : columnPair (β₀.mulVec u) u = scalarDensity u := columnPair_swap _ _
  rw [j, columnPair_self] at h
  rw [← h.1, ← h.2, ← columnPair_self, ← columnPair_self (minus.mulVec u)]
  simp [columnPair, (beta_sector_entries u).1, (beta_sector_entries u).2,
    dotProduct, Fin.sum_univ_four]

/-- Exact integrated weights. Positivity follows separately from
the obstruction to fixed rates, even before a return. -/
theorem beta_sector_weights (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) :
    (∫ z, waveCurrent (plus.mulVec (profile ψ z)) 0 ∂slab P) = P * (1+s) / 2 ∧
    (∫ z, waveCurrent (minus.mulVec (profile ψ z)) 0 ∂slab P) = P * (1-s) / 2 := by
  obtain ⟨i, n⟩ := slab_charge hψ charge hp
  have j := scalar_integrable hψ charge hp
  simp_rw [fun z => (beta_weights (profile ψ z)).1,
    fun z => (beta_weights (profile ψ z)).2]
  rw [integral_const_mul, integral_const_mul, integral_add i j, integral_sub i j, n,
    (div_eq_iff hp.ne').mp sc]
  constructor <;> ring

/-- The signed kinetic time mean on the entire column is the
matter contribution to the total energy. -/
theorem kinetic_time_mean (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Integrable (fun z => columnPair (profile ψ z)
      (profile (kineticColumn q a ψ 0) z)) (slab P) ∧
    ((∫ z, columnPair (profile ψ z)
      (profile (kineticColumn q a ψ 0) z) ∂slab P) / P) =
      E - ((∫ z, fieldDensity a z ∂slab P) / P) := by
  have e := (field_action_balance eq src ha hψ charge hd hp hv sc energy).2
  have hi := (kinetic_variance ha.continuous hψ charge hp hv sc).1
  have hs := scalar_integrable hψ.continuous charge hp
  have w (z) : columnPair (profile ψ z) (profile (kineticColumn q a ψ 0) z) =
      columnPair (profile ψ z) (profile (spatialAction q a ψ) z) +
      m * scalarDensity (profile ψ z) := by
    have p : profile (kineticColumn q a ψ 0) z =
        profile (spatialAction q a ψ) z + m • β₀.mulVec (profile ψ z) := by
      simp only [profile, spatialAction_time eq (hψ.differentiable (by decide)), sub_add_cancel]
    rw [p, columnPair_swap, columnPair_add, columnPair_smul, columnPair_swap,
      columnPair_swap (β₀.mulVec (profile ψ z))]
    rfl
  simp_rw [w]
  refine ⟨hi.add (hs.const_mul _), ?_⟩
  rw [integral_add hi (hs.const_mul _), integral_const_mul, add_div, ← e,
    mul_div_assoc, sc]
  ring

/-- Both component weights are positive. Each mean kinetic
time momentum lies strictly below its signed rest value. The
signed gap is exactly 2m only at zero total energy. -/
theorem returning_beta_rates (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hq : q ≠ 0)
    (field : ((∫ z, fieldDensity a z ∂slab P) / P) = F) :
    let U := (∫ z, waveCurrent (plus.mulVec (profile ψ z)) 0 ∂slab P)
    let L := (∫ z, waveCurrent (minus.mulVec (profile ψ z)) 0 ∂slab P)
    let r := (∫ z, columnPair (plus.mulVec (profile ψ z))
      (profile (kineticColumn q a ψ 0) z) ∂slab P) / U
    let l := (∫ z, columnPair (minus.mulVec (profile ψ z))
      (profile (kineticColumn q a ψ 0) z) ∂slab P) / L
    0 < U ∧ 0 < L ∧ 0 < F ∧
      r = m - F / (1 + E/m) ∧ l = -m - F / (1 - E/m) ∧
      r < m ∧ l < -m ∧
      r - l - 2*m = 2 * (E/m) * F / (1 - (E/m)^2) ∧
      (r - l = 2*m ↔ E = 0) := by
  have r : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = E/m := by
    have h := recurrent_energy eq src ha hψ hd hp ret
    rw [energy] at h
    rw [div_eq_div_iff hp.ne' hm.ne']
    unfold profile
    linarith only [h]
  obtain ⟨hi, i⟩ := kinetic_time_mean eq src ha hψ hd charge hp hv r energy
  obtain ⟨hj, j⟩ := kinetic_mass_reading eq ha.continuous hψ charge hp hv
  rw [field, div_eq_iff hp.ne'] at i
  rw [div_eq_iff hp.ne'] at j
  have he := (field_action_balance eq src ha hψ charge hd hp hv r energy).1
  have hf := (positive_field_mean src ha hq charge hp he).trans_eq field
  have pos := mean_scalar_strict eq src ha hψ hq charge hp r
  have l : 0 < 1 - E/m := by nlinarith only [pos, sq_nonneg (1-E/m)]
  have u : 0 < 1 + E/m := by nlinarith only [pos, sq_nonneg (1+E/m)]
  obtain ⟨p, n⟩ := beta_sector_weights hψ.continuous charge hp r
  have v : (∫ z, columnPair (plus.mulVec (profile ψ z))
      (profile (kineticColumn q a ψ 0) z) ∂slab P) = (1/2) * ((E-F)*P + m*P) := by
    simp_rw [fun z => (beta_pair (profile ψ z) (profile (kineticColumn q a ψ 0) z)).1]
    rw [integral_const_mul, integral_add hi hj, i, j]
  have w : (∫ z, columnPair (minus.mulVec (profile ψ z))
      (profile (kineticColumn q a ψ 0) z) ∂slab P) = (1/2) * ((E-F)*P - m*P) := by
    simp_rw [fun z => (beta_pair (profile ψ z) (profile (kineticColumn q a ψ 0) z)).2]
    rw [integral_const_mul, integral_sub hi hj, i, j]
  dsimp only
  rw [p, n, v, w]
  have ep : 0 < m + E := by linarith only [mul_pos hm u, mul_div_cancel₀ E hm.ne']
  have en : 0 < m - E := by linarith only [mul_pos hm l, mul_div_cancel₀ E hm.ne']
  have a₁ : (1/2) * ((E-F)*P + m*P) / (P * (1+E/m) / 2) = m - F / (1+E/m) := by
    field_simp
    ring
  have a₂ : (1/2) * ((E-F)*P - m*P) / (P * (1-E/m) / 2) = -m - F / (1-E/m) := by
    field_simp
    ring
  rw [a₁, a₂]
  have split : (m - F/(1+E/m)) - (-m - F/(1-E/m)) - 2*m =
      2 * (E/m) * F / (1 - (E/m)^2) := by
    rw [show 1-(E/m)^2 = (1+E/m)*(1-E/m) by ring]
    field_simp
    ring
  refine ⟨by positivity, by positivity, hf, rfl, rfl, sub_lt_self _ (div_pos hf u),
    sub_lt_self _ (div_pos hf l), split, ?_⟩
  rw [← sub_eq_zero, split]
  simp [div_eq_zero_iff, pos.ne', hf.ne', hm.ne']

end Zitter.SelfField
