/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FiniteVirial
import Zitter.StrictEnergy

/-!
# What a non-repeating wave must do

A field may evade the return hypothesis. With bounded changes in
momentum density and bounded average absolute stress, a persistent
excess of |E| over the trace bound then requires stress at distances
proportional to the duration. This is about stress, not charge flux.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Real Filter Topology CorrelationCircle

private abbrev Spinor := Spacetime → Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime

variable {T : Tensor} {ψ : Spinor} {a : Pot} {P m q E B K ε : ℝ}

/-- During a finite positive interval, V is the mean squared speed
weighted by the charge. The magnitude of the mean scalar is at most √(1−V). -/
theorem slab_speed (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    {V : ℝ} (speed : (∫ z, speedDensity (profile ψ z) ∂slab P) / P = V) :
    0 ≤ V ∧ V ≤ 1 ∧
    |∫ z, scalarDensity (profile ψ z) ∂slab P| ≤ P * √(1 - V) := by
  let S := (∫ z, scalarDensity (profile ψ z) ∂slab P) / P
  have e : P * S = 1 * ∫ z, scalarDensity (profile ψ z) ∂slab P := by
    rw [one_mul, mul_div_cancel₀ _ hp.ne']
  have h := slab_split hψ charge hp e
  have hr : 0 ≤ ∫ z, scalarRemainder 1 S (profile ψ z) ∂slab P :=
    integral_nonneg fun _ => remainder_nonneg _ _ _
  have p := (div_eq_iff hp.ne').mp speed
  rw [p, one_pow, one_mul] at h
  have d : V ≤ 1 - S^2 := (mul_le_mul_iff_right₀ hp).mp (by linarith)
  have v : 0 ≤ V := by
    rw [← speed]
    exact div_nonneg (integral_nonneg fun _ => (speed_range _).1) hp.le
  refine ⟨v, by nlinarith, ?_⟩
  have hs : |S| ≤ √(1 - V) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  rw [one_mul] at e
  rw [← e, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hs hp.le

/-- At arbitrary coupling and without a return, a gap ε between the
observed absolute energy and the finite-time speed ceiling forces a
quantitative spatial tail in the diagonal stresses. -/
theorem coupled_escape (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hb : 0 < B) (hk : 0 < K) (hε : 0 < ε)
    (change : momentumChange (totalStress q a ψ) P ≤ B)
    (size : diagonalSize (totalStress q a ψ) P ≤ K * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    {V : ℝ} (speed : (∫ z, speedDensity (profile ψ z) ∂slab P) / P = V)
    (gap : |m| * √(1 - V) + ε ≤ |E|) :
    ε * P / 4 ≤ outerStress (totalStress q a ψ) P (√(ε/(2*K)) * (ε*P/(4*B))) := by
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  refine stress_escape hd hc hp hb hk hε change size
    (s := fun z => m * scalarDensity (profile ψ z))
    (coupled_trace eq (hψ.differentiable (by decide))) ?_
  have h := (slab_speed hψ.continuous charge hp speed).2.2
  rw [energy, integral_const_mul]
  refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hp]
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg m), mul_le_mul_of_nonneg_left gap hp.le]

/-- Nonzero energy of a traceless tensor forces a linearly growing tail
under the stated momentum and stress budgets. No charge assumption. -/
theorem traceless_escape (hd : ∀ i j, Decaying (T i j)) (hc : Conserved T)
    (tr : Traceless T) (hp : 0 < P) (hb : 0 < B) (hk : 0 < K)
    (change : momentumChange T P ≤ B) (size : diagonalSize T P ≤ K * P)
    (energy : (∫ x, T 0 0 0 x) = E) (he : E ≠ 0) :
    |E| * P / 4 ≤ outerStress T P (√(|E|/(2*K)) * (|E| * P/(4*B))) := by
  refine stress_escape hd hc hp hb hk (abs_pos.mpr he) change size (s := fun _ => 0)
    (fun t x => sub_eq_zero.mpr (tr t x)) ?_
  rw [energy, integral_zero, sub_zero, abs_mul, abs_of_pos hp, mul_comm]

/-- A traceless state for which the absolute stress beyond cP is o(P)
for every c > 0 has zero signed energy. There is no recurrence assumption. -/
theorem confined_traceless (hd : ∀ i j, Decaying (T i j)) (hc : Conserved T)
    (tr : Traceless T) (hb : 0 < B) (hk : 0 < K)
    (change : ∀ P : ℝ, 0 < P → momentumChange T P ≤ B)
    (size : ∀ P : ℝ, 0 < P → diagonalSize T P ≤ K * P)
    (tail : ∀ c : ℝ, 0 < c → Tendsto (fun P => outerStress T P (c*P) / P) atTop (𝓝 0)) :
    (∫ x, T 0 0 0 x) = 0 := by
  by_contra he
  let E := ∫ x, T 0 0 0 x
  have en : 0 < |E| := abs_pos.mpr he
  let c := √(|E|/(2*K)) * (|E|/(4*B))
  have h := (tail c (by unfold c; positivity)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < |E|/4))
  obtain ⟨P, hP, hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  have w := traceless_escape hd hc tr hp hb hk (change P hp) (size P hp) (E := E) rfl he
  have d : √(|E|/(2*K)) * (|E| * P/(4*B)) = c*P := by unfold c; ring
  rw [d] at w
  linarith [(div_lt_iff₀ hp).mp hP]

/-- Even without periodicity, purely electromagnetic self-coupling
cannot produce nonzero total energy at m = 0 under these bounds. -/
theorem massless_confined (eq : DiracMatrixA 0 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hb : 0 < B) (hk : 0 < K)
    (change : ∀ P : ℝ, 0 < P → momentumChange (totalStress q a ψ) P ≤ B)
    (size : ∀ P : ℝ, 0 < P → diagonalSize (totalStress q a ψ) P ≤ K * P)
    (tail : ∀ c : ℝ, 0 < c → Tendsto
      (fun P => outerStress (totalStress q a ψ) P (c*P) / P) atTop (𝓝 0)) :
    (∫ x, totalStress q a ψ 0 0 0 x) = 0 := by
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  refine confined_traceless hd hc ?_ hb hk change size tail
  intro t x
  exact sub_eq_zero.mp ((coupled_trace eq (hψ.differentiable (by decide)) t x).trans (zero_mul _))

end Zitter.SelfField
