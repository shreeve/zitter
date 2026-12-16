/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracContinuity

/-!
# Transport and the integrated size of the spatial current

J(P) = ∫ |j| is the integrated charge-weighted speed. Tests with
bounded spatial gradient control the change in charge by J(P).
On any interval the square of the increment in J is at most the
elapsed time times the integrated charge-weighted squared speed.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {Q : ℝ}

/-- The spatial norm here is Euclidean, as in the Fierz identity. -/
def travel (ψ : Spinor) (P : ℝ) : ℝ := ∫ z, ‖current3 (profile ψ z)‖ ∂slab P

theorem slab_le (h : Q ≤ P) : slab Q ≤ slab P :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right h)) le_rfl

theorem current_norm_integrable (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) : Integrable (fun z => ‖current3 (profile ψ z)‖) (slab P) := by
  have c : Continuous (fun z => current3 (profile ψ z)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (current_continuous i.succ).comp (profile_continuous hψ))
  apply (slab_charge hψ charge hp).1.mono' c.norm.aestronglyMeasurable
  filter_upwards with z
  rw [norm_norm]
  exact causal_current _

private theorem current_norm_slice (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (t : ℝ) : Integrable (fun x => ‖current3 (profile ψ (t, x))‖) := by
  have c : Continuous (fun z => current3 (profile ψ z)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (current_continuous i.succ).comp (profile_continuous hψ))
  have i : Integrable (fun x => waveCurrent (profile ψ (t, x)) 0) :=
    Integrable.of_integral_ne_zero (((profile_charge ψ t).trans (charge t)).trans_ne one_ne_zero)
  apply i.mono' (c.norm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  filter_upwards with x
  change ‖‖current3 (profile ψ (t, x))‖‖ ≤ _
  rw [norm_norm]
  exact causal_current _

private theorem current_integral_bound (hψ : Continuous ψ)
    {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {b : ℝ} (hb : 0 ≤ b)
    (grad : ∀ x, ∑ i, pd f i x ^ 2 ≤ b ^ 2) (t : ℝ)
    (hi : Integrable (fun x => ‖current3 (profile ψ (t, x))‖)) :
    ‖∑ i : Fin 3, ∫ x, pd f i x * waveCurrent (profile ψ (t, x)) i.succ‖ ≤
      b * ∫ x, ‖current3 (profile ψ (t, x))‖ := by
  have i (j : Fin 3) : Integrable (fun x => pd f j x * waveCurrent (profile ψ (t, x)) j.succ) :=
    ((continuous_pd hf j).mul ((current_continuous j.succ).comp (hψ.comp
      (smooth_slice t).continuous))).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hc j).mul_right
  rw [← integral_const_mul, ← integral_finsetSum _ (fun j _ => i j)]
  apply norm_integral_le_of_norm_le (hi.const_mul b)
  filter_upwards with x
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => pd f i x)
    (fun i : Fin 3 => waveCurrent (profile ψ (t, x)) i.succ)).trans
  exact mul_le_mul_of_nonneg_right (grad x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A Euclidean gradient bound controls transport with constant one. -/
theorem transport_euclidean (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) (hq : 0 ≤ Q) (h : Q ≤ P)
    {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {b : ℝ} (hb : 0 ≤ b)
    (grad : ∀ x, ∑ i, pd f i x ^ 2 ≤ b ^ 2) :
    |(∫ x, f x * waveCurrent (profile ψ (Q, x)) 0) -
      (∫ x, f x * waveCurrent (profile ψ (0, x)) 0)| ≤ b * travel ψ P := by
  have hi := current_norm_integrable hψ.continuous charge hp
  have hj := hi.mono_measure (slab_le h)
  rw [charge_transport eq hψ hq hf hc, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.integral_prod_left.const_mul b)
    (Eventually.of_forall fun t => current_integral_bound hψ.continuous hf hc hb grad t
      (current_norm_slice hψ.continuous charge t))).trans ?_
  rw [integral_const_mul, ← integral_prod _ hj]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure (slab_le h) (Eventually.of_forall fun _ => norm_nonneg _) hi) hb

/-- No spatial moment is needed for a compact test. The observation
time Q can be anywhere between zero and P. -/
theorem transport_bound (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) (hq : 0 ≤ Q) (h : Q ≤ P)
    {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {b : ℝ} (hb : 0 ≤ b)
    (grad : ∀ x k, ‖pd f k x‖ ≤ b) :
    |(∫ x, f x * waveCurrent (profile ψ (Q, x)) 0) -
      (∫ x, f x * waveCurrent (profile ψ (0, x)) 0)| ≤ 3*b * travel ψ P := by
  apply transport_euclidean eq hψ charge hp hq h hf hc (by positivity)
  intro x
  have step (i) : pd f i x ^ 2 ≤ b^2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (grad x i) _
  rw [Fin.sum_univ_three]
  linarith only [step 0, step 1, step 2, sq_nonneg b]

private theorem convex_speed (u : Col) (r : ℝ) :
    0 ≤ waveCurrent u 0 * (r*r) + 2 * ‖current3 u‖ * r + speedDensity u := by
  rcases (density_nonneg u).eq_or_lt with h | h
  · have e := (norm_nonneg _).antisymm ((causal_current u).trans_eq h.symm)
    rw [← h, ← e, zero_mul, mul_zero, zero_mul, add_zero, zero_add]
    exact (speed_range u).1
  apply nonneg_of_mul_nonneg_right _ h
  have e : waveCurrent u 0 * speedDensity u = ‖current3 u‖^2 := by
    rw [current3_sq, speedDensity, mul_div_cancel₀ _ h.ne']
  rw [mul_add, e]
  nlinarith only [sq_nonneg (waveCurrent u 0 * r + ‖current3 u‖)]

private theorem slab_polynomial (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (r : ℝ) :
    let f := fun z => waveCurrent (profile ψ z) 0 * (r*r) +
      2 * ‖current3 (profile ψ z)‖ * r + speedDensity (profile ψ z)
    Integrable f (slab P) ∧
    (∫ z, f z ∂slab P) = P * (r*r) + 2 * travel ψ P * r +
      (∫ z, speedDensity (profile ψ z) ∂slab P) := by
  obtain ⟨hi, n⟩ := slab_charge hψ charge hp
  have hj := current_norm_integrable hψ charge hp
  have hs := speed_integrable hψ charge hp
  have h : Integrable (fun z => waveCurrent (profile ψ z) 0 * (r*r) +
      2 * ‖current3 (profile ψ z)‖ * r) (slab P) :=
    (hi.mul_const _).add ((hj.const_mul _).mul_const _)
  refine ⟨h.add hs, ?_⟩
  dsimp only
  rw [integral_add h hs, integral_add (hi.mul_const _) ((hj.const_mul _).mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul, n, travel]

/-- Cauchy–Schwarz for the **increment**, so each interval spends
only its own share of the integrated squared speed. -/
theorem travel_increment (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hq : 0 < Q) (h : Q ≤ P) :
    (travel ψ P - travel ψ Q)^2 ≤ (P-Q) *
      ((∫ z, speedDensity (profile ψ z) ∂slab P) - ∫ z, speedDensity (profile ψ z) ∂slab Q) := by
  have w (r : ℝ) : 0 ≤ (P-Q)*(r*r) + (2 * (travel ψ P - travel ψ Q))*r +
      ((∫ z, speedDensity (profile ψ z) ∂slab P) - ∫ z, speedDensity (profile ψ z) ∂slab Q) := by
    obtain ⟨i, a⟩ := slab_polynomial hψ charge (hq.trans_le h) r
    have b := integral_mono_measure (slab_le h)
      (Eventually.of_forall fun z => convex_speed (profile ψ z) r) i
    rw [a, (slab_polynomial hψ charge hq r).2] at b
    linarith only [b]
  have d := discrim_le_zero w
  unfold discrim at d
  linarith only [d]


/-- Whole-slab version of the travel estimate, including zero as the
initial time. The total charge is normalized at each instant. -/
theorem travel_sq (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) :
    travel ψ P ^ 2 ≤ P * ∫ z, speedDensity (profile ψ z) ∂slab P := by
  have w (r : ℝ) : 0 ≤ P*(r*r) + (2 * travel ψ P)*r +
      ∫ z, speedDensity (profile ψ z) ∂slab P := by
    rw [← (slab_polynomial hψ charge hp r).2]
    exact integral_nonneg fun z => convex_speed (profile ψ z) r
  have d := discrim_le_zero w
  unfold discrim at d
  linarith only [d]

end Zitter.SelfField
