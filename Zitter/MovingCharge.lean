/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BallCapacity

/-!
# Charge measured in an arbitrarily moving cube

The spatial cutoff may be chosen independently at each time. Fubini
is applied only to the measured charge and the field energy, never to
the cutoffs. Thus even the centers need no regularity.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

/-- Electromagnetic energy density on the product space. -/
def fieldDensity (a : Pot) (z : ℝ × Space) : ℝ :=
  radiationStress a 0 0 (slice z.1 z.2)

private theorem integrate_slices {u f : ℝ × Space → ℝ} (hp : 0 < P)
    (hu : Integrable u (slab P)) (hf : Integrable f (slab P)) (b d : ℝ)
    (ineq : ∀ᵐ t ∂volume.restrict (Ioc 0 P),
      b * (∫ x, u (t, x)) ≤ d + 2 * ∫ x, f (t, x)) :
    b * ((∫ z, u z ∂slab P) / P) ≤ d + 2 * ((∫ z, f z ∂slab P) / P) := by
  unfold slab at *
  have hd : Integrable (fun _ : ℝ => d) (volume.restrict (Ioc 0 P)) := integrable_const _
  have w := integral_mono_ae (hu.integral_prod_left.const_mul b)
    (hd.add (hf.integral_prod_left.const_mul 2)) ineq
  rw [integral_prod _ hu, integral_prod _ hf]
  have hc : (∫ _t in Ioc 0 P, d) = P * d := by
    rw [← intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_const]
    simp
  simp only [Pi.add_apply] at w
  rw [integral_add hd (hf.integral_prod_left.const_mul 2), hc, integral_const_mul,
    integral_const_mul] at w
  field_simp
  linarith only [w]

private theorem charge_bound {b u f q : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (h : ∀ v : ℝ, 0 ≤ v * q → 2*(v*q)*u ≤ v^2*b + 2*f) :
    q^2*u^2 ≤ 2*b*f := by
  have e : 0 ≤ q*u/b*q := by
    rw [div_mul_eq_mul_div, mul_right_comm, ← sq]
    positivity
  have s := h _ e
  field_simp at s
  linarith only [s]

open Real

private theorem ball_cost (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : Continuous ψ) (t : ℝ) (he : Integrable (fun x => fieldDensity a (t, x)))
    {R : ℝ} (hr : 0 < R) (y : Space) {u : Space → ℝ} (hu : Integrable u)
    (le : ∀ x, u x ≤ waveCurrent (profile ψ (t, x)) 0)
    (outside : ∀ x, R < radius3 (x - y) → u x = 0)
    (v : ℝ) (hv : 0 ≤ v * q) :
    2*(v*q) * (∫ x, u x) ≤ v^2 * (4*π*R) + 2 * ∫ x, fieldDensity a (t, x) := by
  have w : Continuous (fun d : ℝ => v^2 * (4*π*d) + 2 * ∫ x, fieldDensity a (t, x)) := by
    exact (continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const
  apply ge_of_tendsto (w.continuousWithinAt (x := R) (s := Ioi R))
  filter_upwards [self_mem_nhdsWithin] with d hd
  obtain ⟨f, hf, cp, fn, one, grad⟩ := ball_tests hr hd y
  have ct : Continuous (fun x => waveCurrent (profile ψ (t, x)) 0) :=
    (current_continuous 0).comp (hψ.comp (smooth_slice t).continuous)
  have i : Integrable (fun x => f x * waveCurrent (profile ψ (t, x)) 0) :=
    (hf.continuous.mul ct).integrable_of_hasCompactSupport cp.mul_right
  have lo : (∫ x, u x) ≤ ∫ x, f x * waveCurrent (profile ψ (t, x)) 0 := by
    apply integral_mono hu i
    intro x
    change u x ≤ f x * waveCurrent (profile ψ (t, x)) 0
    rcases le_or_gt (radius3 (x - y)) R with e | e
    · rw [one x e, one_mul]
      exact le x
    · rw [outside x e]
      exact mul_nonneg (fn x) (density_nonneg _)
  have g := gauss_test src ha t he hf cp v
  apply (mul_le_mul_of_nonneg_left lo (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)).trans
  rw [← mul_assoc 2 v, mul_assoc (2*v)]
  exact g.trans (add_le_add_left (mul_le_mul_of_nonneg_left grad (sq_nonneg v)) _)

/-- Gauss's law on a single slice. Any integrable portion of the
number density in a Euclidean ball costs at least Q²/(8πR) in field
energy, with Q its signed electric charge. No normalization needed. -/
theorem charge_in_ball (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : Continuous ψ) (t : ℝ) (he : Integrable (fun x => fieldDensity a (t, x)))
    {R : ℝ} (hr : 0 < R) (y : Space) {u : Space → ℝ} (hu : Integrable u)
    (pos : ∀ x, 0 ≤ u x) (le : ∀ x, u x ≤ waveCurrent (profile ψ (t, x)) 0)
    (outside : ∀ x, R < radius3 (x - y) → u x = 0) :
    (q * ∫ x, u x)^2 ≤ 8*π*R * ∫ x, fieldDensity a (t, x) := by
  rw [mul_pow, show 8*π*R = 2*(4*π*R) by ring]
  exact charge_bound (by positivity) (integral_nonneg pos)
    (ball_cost src ha hψ t he hr y hu le outside)

/-- The same energy cost for the time-averaged charge in an
arbitrarily moving Euclidean ball. One may select the region S
after fixing P and only S must be measurable. -/
theorem moving_ball_charge (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (he : Integrable (fieldDensity a) (slab P)) {R : ℝ} (hr : 0 < R)
    (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ R) :
    q^2 * ((∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P)^2 ≤
      8*π*R * ((∫ z, fieldDensity a z ∂slab P) / P) := by
  let ρ (z) := waveCurrent (profile ψ z) 0
  have hi : Integrable (S.indicator ρ) (slab P) :=
    (slab_charge hψ charge hp).1.indicator hs
  rw [show 8*π*R = 2*(4*π*R) by ring]
  apply charge_bound (by positivity) (div_nonneg (integral_nonneg fun z => density_nonneg _) hp.le)
  intro v hv
  rw [← integral_indicator hs]
  refine integrate_slices hp hi he _ _ ?_
  filter_upwards [hi.prod_right_ae, he.prod_right_ae] with t ht ht'
  refine ball_cost src ha hψ t ht' hr (y t) ht ?_ ?_ v hv
  · intro x
    exact indicator_le_self' (fun _ _ => density_nonneg _) _
  · intro x h
    exact indicator_of_notMem (show (t, x) ∉ S from fun e => h.not_ge (sub (t,x) e)) _

/-- A cube of half-width R fits inside a Euclidean ball of radius √3 R. -/
theorem moving_charge_bound (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (he : Integrable (fieldDensity a) (slab P)) {R : ℝ} (hr : 0 < R)
    (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, ‖z.2 - y z.1‖ ≤ R) :
    q^2 * ((∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P)^2 ≤
      8*π*(√3*R) * ((∫ z, fieldDensity a z ∂slab P) / P) := by
  apply moving_ball_charge src ha hψ charge hp he (by positivity) y S hs
  intro z hz
  exact (radius3_compare _).2.trans (mul_le_mul_of_nonneg_left (sub z hz) (sqrt_nonneg _))

end Zitter.SelfField
