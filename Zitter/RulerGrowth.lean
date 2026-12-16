/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleCosts
import Zitter.RulerTransport

/-!
# A finite-time bound at all signed energies

One initial reading fixes the length in the estimate. There is no
moment assumption and no long-time hypothesis on the action.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {k r E : ℝ}

private theorem defect_step {t R F H d w b : ℝ} (hm : 0 < m) (ht : 0 < t) (hb : 0 ≤ b)
    (e : w ^ 2 * (m ^ 2 * (4 * t - t) + H) = m ^ 2 * (4 * t - t))
    (lo : b * (4 * t - t) ≤ R * F) (hi : m ^ 2 * F ^ 2 ≤ d * (m ^ 2 * (4 * t - t) + H)) :
    (b*w)^2 ≤ 4/3 * (R^2 / (4*t)) * d := by
  have j : m^2*(4*t-t)*(3*b^2*w^2*t) ≤ m^2*(4*t-t)*(d*R^2) := by
    have s := pow_le_pow_left₀ (mul_nonneg hb (by linarith)) lo 2
    linear_combination m^2*w^2 * s + R^2*w^2 * hi + d*R^2 * e
  have h := (mul_le_mul_iff_right₀ (mul_pos (sq_pos_of_pos hm)
    (by linarith : 0 < 4*t-t))).mp j
  field_simp
  linarith only [h]

/-- A bound at arbitrary energy, expressed in terms of the initial
half-reading, action on disjoint intervals and one endpoint. -/
theorem ruler_growth (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hk : 0 < k) (read : 1 / 2 ≤ rulerReading ψ 0 k)
    (hr : 0 < r) (n : ℕ) (time : 4 ^ n * r ≤ P) :
    (m * (q^2/(9*π^2)) * (∑ i ∈ Finset.range n,
      actionWeight m (actionDensity q a ψ) (4^i*r)))^2 ≤
      (2*m^2/(k^2*r) + 64*energyDefect m E ψ P) * energyDefect m E ψ P := by
  let V (t) := ∫ z, speedDensity (profile ψ z) ∂slab t
  let D := energyDefect m E ψ
  let w := actionWeight m (actionDensity q a ψ)
  have vr : 0 ≤ V r := integral_nonneg fun _ => (speed_range _).1
  have start : travel ψ r ^ 2 ≤ r * V r := travel_sq hψ.continuous charge hr
  have inc (t : ℝ) (ht : 0 < t) : (travel ψ (4*t)-travel ψ t)^2 ≤
      (4*t-t) * (V (4*t)-V t) := travel_increment hψ.continuous charge ht (by linarith)
  have mono {x y : ℝ} (hx : 0 < x) (le : x ≤ y) : D x ≤ D y :=
    energyDefect_mono hψ.continuous charge hx le m E
  have nn : 0 ≤ D r :=
    (mul_nonneg (sq_nonneg _) vr).trans (speed_energyDefect hψ.continuous charge hr m E)
  have cost (t : ℝ) (ht : 0 < t) (le : 4*t ≤ P) :
      (q^2/(9*π^2) * w t)^2 ≤ 4/3 * ((1/k+4*travel ψ (4*t))^2 / (4*t)) * (D (4*t)-D t) := by
    have big : t < 4*t := by linarith
    obtain ⟨he, hi⟩ := field_defect_increment eq src ha hψ charge hd ht big.le
      (hv.mono_measure (slab_le le)) energy
    have lo := expanding_ruler eq src ha (hψ.of_le (by decide)) charge hk read ht.le big he
    have pos : ∀ z, 0 ≤ actionDensity q a ψ z := fun _ => density_nonneg _
    exact defect_step hm ht (by positivity) (actionWeight_sq hm pos ht) lo hi
  have j := scale_costs hr start inc mono nn cost n time
  have vt : m^2 * V (4^n*r) ≤ D P :=
    (speed_energyDefect hψ.continuous charge (by positivity) m E).trans (mono (by positivity) time)
  have dv : 0 ≤ V (4^n*r) := integral_nonneg fun _ => (speed_range _).1
  have dp : 0 ≤ D P := (mul_nonneg (sq_nonneg _) dv).trans vt
  rw [mul_assoc m, mul_pow]
  refine (mul_le_mul_of_nonneg_left j (sq_nonneg m)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dp
  rw [mul_add, div_pow, one_pow, div_div]
  unfold D at vt
  linarith only [vt, show m^2 * (2*(1/(k^2*r))) = 2*m^2/(k^2*r) by ring]


variable {L : ℝ}

private theorem linearize {d b : ℝ} (hd : 0 ≤ d) (hm : 0 < m) (hk : 0 < k)
    (hr : 0 < r) (h : (m * b) ^ 2 ≤ (2 * m ^ 2 / (k ^ 2 * r) + 64 * d) * d) :
    m*b ≤ 8*d + m^2/(8*k^2*r) := by
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  have e : 2*m^2/(k^2*r) = 16*(m^2/(8*k^2*r)) := by ring
  rw [e]
  linarith only [sq_nonneg (m^2/(8*k^2*r))]

/-- Linear in the number of factors of four. The bound on mean
squared spatial action is needed on the indicated intervals only. -/
theorem ruler_block_bound (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hk : 0 < k) (read : 1 / 2 ≤ rulerReading ψ 0 k)
    (hr : 0 < r) (n : ℕ) (time : 4 ^ n * r ≤ P)
    (hl : 0 ≤ L) (budget : ∀ i ∈ Finset.range n, let t := 4 ^ i * r
      (∫ z, actionDensity q a ψ z ∂slabBetween t (4 * t)) ≤ L * (3 * t)) :
    m * (q^2/(9*π^2)) * ((n:ℝ) * (m / √(m^2+L))) ≤
      8*energyDefect m E ψ P + m^2/(8*k^2*r) := by
  have hp := lt_of_lt_of_le (by positivity) time
  have nn : 0 ≤ energyDefect m E ψ P := by
    rw [← (energyDefect_column hψ.continuous charge hp m E).2]
    exact integral_nonneg fun _ => density_nonneg _
  have h := ruler_growth eq src ha hψ charge hd hv energy hm hk read hr n time
  rw [mul_assoc m] at h
  have hi := linearize nn hm hk hr h
  have w (i : ℕ) (i' : i ∈ Finset.range n) :
      m / √(m^2+L) ≤ actionWeight m (actionDensity q a ψ) (4^i*r) := by
    have p : 0 ≤ ∫ z, actionDensity q a ψ z ∂slabBetween (4^i*r) (4*(4^i*r)) :=
      integral_nonneg fun _ => density_nonneg _
    unfold actionWeight
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact Real.sqrt_le_sqrt (add_le_add_right ((div_le_iff₀ (by positivity)).mpr (budget i i')) _)
  have sum := Finset.sum_le_sum w
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  rw [← mul_assoc m] at hi
  exact (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ m*(q^2/(9*π^2)))).trans hi

/-- A finite-time energy test with a signed virial error. All
constants are explicit. Neither energy sign nor return is assumed. -/
theorem ruler_virial_bound (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hk : 0 < k) (read : 1 / 2 ≤ rulerReading ψ 0 k)
    (hr : 0 < r) (n : ℕ) (time : 4 ^ n * r ≤ P)
    (hl : 0 ≤ L) (budget : ∀ i ∈ Finset.range n, let t := 4 ^ i * r
      (∫ z, actionDensity q a ψ z ∂slabBetween t (4 * t)) ≤ L * (3 * t))
    (hi : ∀ i : Fin 3, Integrable (fun x : Space => x i *
      (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) :
    m * (q^2/(9*π^2)) * ((n:ℝ) * (m / √(m^2+L))) ≤
      8*((m^2-E^2)*P + 2*E*virialChange (totalStress q a ψ) P) + m^2/(8*k^2*r) := by
  rw [← energyDefect_virial eq src ha hψ hd (lt_of_lt_of_le (by positivity) time) hi energy]
  exact ruler_block_bound eq src ha hψ charge hd hv energy hm hk read hr n time hl budget

/-- At a return the energy deficit must accommodate all n scales
between r and P. In mass units the initial error is m/(64k²r). -/
theorem recurrent_log_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hk : 0 < k) (read : 1 / 2 ≤ rulerReading ψ 0 k)
    (hr : 0 < r) (n : ℕ) (time : 4 ^ n * r ≤ P)
    (hl : 0 ≤ L) (budget : ∀ i ∈ Finset.range n, let t := 4 ^ i * r
      (∫ z, actionDensity q a ψ z ∂slabBetween t (4 * t)) ≤ L * (3 * t))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x) :
    q^2/(72*π^2) * ((n:ℝ) * (m / √(m^2+L))) ≤
      m*P*(1-(E/m)^2) + m/(64*k^2*r) := by
  have h := ruler_block_bound eq src ha hψ charge hd hv energy hm hk read hr n time hl budget
  rw [energyDefect_return eq src ha hψ hd (lt_of_lt_of_le (by positivity) time) ret energy] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 8*m by positivity)).mp
  rw [div_pow E m]
  field_simp at h ⊢
  linarith only [h]

end Zitter.SelfField
