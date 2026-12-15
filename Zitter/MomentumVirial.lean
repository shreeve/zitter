/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapGrowth

/-!
# The change in the signed spatial moment of momentum

Only the first moment of the change in momentum density enters.
Either endpoint may individually lack such a moment. The bounded
sine test still yields an exact identity for the difference.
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

variable {T : Tensor} {E L : ℝ}

/-- Signed moment of the change, with both tensor indices raised.
Use only when the indicated weighted differences are integrable. -/
def virialChange (T : Tensor) (P : ℝ) : ℝ :=
  ∑ i : Fin 3, ∫ x : Space, x i * (T 0 i.succ P x - T 0 i.succ 0 x)

private theorem sine_pair {f g : Space → ℝ} (hi : Integrable f) (hj : Integrable g)
    (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    (∫ x, r * sin (r⁻¹ * x i) * f x) - (∫ x, r * sin (r⁻¹ * x i) * g x) =
      ∫ x, sinc (r⁻¹ * x i) * (x i * (f x - g x)) := by
  let u (x : Space) := r * sin (r⁻¹ * x i)
  have hu : Continuous u := by unfold u; fun_prop
  have hb (x) : ‖u x‖ ≤ r := by
    unfold u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_sin_le_one _)
  have l := hi.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hb)
  have k := hj.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← integral_sub l k]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x i = 0
  · simp [u, h]
  rw [sinc_of_ne_zero (mul_ne_zero (inv_ne_zero hr.ne') h)]
  unfold u
  field_simp

private theorem sinc_test_limit (i : Fin 3) {f : Space → ℝ} (hi : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x, sinc ((↑(n+1) : ℝ)⁻¹ * x i) * f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hi.norm ?_ ?_
  · intro n
    have c : Continuous (fun x : Space => sinc ((↑(n+1) : ℝ)⁻¹ * x i)) :=
      continuous_sinc.comp (continuous_const.mul (continuous_apply i))
    exact c.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sinc_le_one _)
  · filter_upwards with x
    have lim : Tendsto (fun n : ℕ => (↑(n+1) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h := (continuous_sinc.tendsto _).comp (lim.mul_const (x i))
    simpa [Function.comp_def] using h.mul_const (f x)

/-- A single component of the finite-time virial theorem with only
the weighted momentum change assumed integrable at the two times. -/
theorem component_virial (hd : ∀ i j, Decaying (T i j)) (hc : Conserved T)
    (hp : 0 < P) (i : Fin 3) (j : Fin 4)
    (hi : Integrable (fun x : Space => x i * (T 0 j P x - T 0 j 0 x))) :
    (∫ z, T i.succ j z.1 z.2 ∂slab P) = ∫ x : Space, x i * (T 0 j P x - T 0 j 0 x) := by
  have w := cosine_test_limit ((hd i.succ j).bulk P hp.le) i
  apply tendsto_nhds_unique w
  refine (sinc_test_limit i hi).congr' (Eventually.of_forall fun n => ?_)
  have r : 0 < (↑(n+1) : ℝ) := by positivity
  exact ((sine_window hd hc hp.le i j r).trans
    (sine_pair ((hd 0 j).space P) ((hd 0 j).space 0) i r)).symm

/-- The signed virial change equals the finite-time mismatch in the
trace formula. A first moment of the charge is never needed. -/
theorem coupled_virial (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hi : ∀ i : Fin 3, Integrable (fun x : Space => x i *
      (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x)))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    virialChange (totalStress q a ψ) P =
      P * E - m * ∫ z, scalarDensity (profile ψ z) ∂slab P := by
  let T := totalStress q a ψ
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  have h (k : Fin 3) : Integrable (fun z => T k.succ k.succ z.1 z.2) (slab P) :=
    (hd _ _).bulk P hp.le
  have he := slab_constant hp.le ((hd 0 0).bulk P hp.le) (fun _ => decaying_energy hd hc)
  have e (z : ℝ × Space) : m * scalarDensity (profile ψ z) =
      T 0 0 z.1 z.2 - ∑ k : Fin 3, T k.succ k.succ z.1 z.2 :=
    (coupled_trace eq (hψ.differentiable (by decide)) z.1 z.2).symm
  rw [← integral_const_mul]
  simp_rw [e]
  rw [integral_sub ((hd 0 0).bulk P hp.le) (integrable_finsetSum _ (fun k _ => h k)),
    he, energy, sub_sub_cancel, integral_finsetSum _ (fun k _ => h k)]
  exact Finset.sum_congr rfl fun i _ => (component_virial hd hc hp i _ (hi i)).symm

private theorem excess_gap (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hm : 0 < m) (hp : 0 < P) :
    P * (|E| - m) ≤ traceGap m E ψ P := by
  obtain ⟨hi, n⟩ := slab_charge hψ charge hp
  have s : |∫ z, scalarDensity (profile ψ z) ∂slab P| ≤ P := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hi
      (Eventually.of_forall fun z => scalar_le_density (profile ψ z))).trans_eq n
  have h := abs_sub_abs_le_abs_sub (P*E) (m * ∫ z, scalarDensity (profile ψ z) ∂slab P)
  rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hp] at h
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left s hm.le]) h

private theorem large_energy (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (big : m ≤ |E|) :
    Tendsto (traceGap m E ψ) atTop atTop := by
  rcases big.eq_or_lt with sat | gt
  · exact traceGap_unbounded eq src ha hψ charge hd hl action energy hm hq sat.symm
  apply tendsto_atTop.2
  intro y
  have b := sub_pos.mpr gt
  filter_upwards [eventually_ge_atTop (y/(|E|-m)), eventually_gt_atTop (0:ℝ)] with P hy hp
  exact ((div_le_iff₀ b).mp hy).trans (excess_gap hψ.continuous charge hm hp)

/-- A charged wave with |E| ≥ m moves the signed virial arbitrarily
far from its initial value. The statement with a first moment uses
only weighted differences. The trace estimate itself needs no weight. -/
theorem virial_diverges (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (big : m ≤ |E|)
    (hi : ∀ P : ℝ, 0 < P → ∀ i : Fin 3, Integrable (fun x : Space => x i *
      (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) :
    Tendsto (fun P => |virialChange (totalStress q a ψ) P|) atTop atTop := by
  have h := large_energy eq src ha hψ charge hd hl action energy hm hq big
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with P hp
  rw [coupled_virial eq src ha hψ hd hp (hi P hp) energy]
  rfl

/-- A strict energy gap with NO recurrence and NO stress-tail
condition. It is enough for the signed virial to be bounded along
some sequence of times tending to infinity, with integrable weighted
momentum differences at those times alone. -/
theorem bounded_virial_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) {Y : ℝ}
    (late : ∀ t : ℝ, ∃ P : ℝ, t ≤ P ∧
      (∀ i : Fin 3, Integrable (fun x : Space => x i *
        (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) ∧
      |virialChange (totalStress q a ψ) P| ≤ Y) :
    |E| < m := by
  by_contra! big
  have h := large_energy eq src ha hψ charge hd hl action energy hm hq big
  obtain ⟨t, ht⟩ := eventually_atTop.1
    ((h.eventually (eventually_gt_atTop Y)).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨P, hp, hi, b⟩ := late t
  obtain ⟨w, p⟩ := ht P hp
  rw [coupled_virial eq src ha hψ hd p hi energy] at b
  exact w.not_ge b

end Zitter.SelfField
