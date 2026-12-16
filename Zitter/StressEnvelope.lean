/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ConfinedMotion

/-!
# A sufficient condition for the nonperiodic confinement tests

A fixed integrable spatial envelope on the momentum density and
diagonal stress implies both uniform bounds and the tail condition.
The field may extend to infinity. Only forward times enter.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

variable {T : Tensor} {P d : ℝ} {H : Space → ℝ}

private theorem tail_tendsto (h : Integrable H) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P : ℝ => ∫ x in {x | c*P < ‖x‖}, H x) atTop (𝓝 0) := by
  let F (P : ℝ) := {x | c*P < ‖x‖}.indicator H
  have ms (P : ℝ) : MeasurableSet {x : Space | c*P < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have ht : Tendsto (fun P => ∫ x, F P x) atTop (𝓝 (∫ _x : Space, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖H x‖)
      (Eventually.of_forall fun P => (h.indicator (ms P)).aestronglyMeasurable) ?_ h.norm ?_
    · refine Eventually.of_forall fun P => Eventually.of_forall fun x => ?_
      by_cases hx : c*P < ‖x‖ <;> simp [F, hx]
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (‖x‖/c)] with P hp
      have hx : ¬ c * P < ‖x‖ := not_lt.mpr (by linarith [(div_lt_iff₀ hc).mp hp])
      exact (indicator_of_notMem (show x ∉ {x | c*P < ‖x‖} from hx) H).symm
  simpa only [F, integral_indicator (ms _), integral_zero] using ht

private theorem slab_majorant {F : ℝ → Space → ℝ} (hf : Decaying F) (h : Integrable H)
    (bound : ∀ t, 0 ≤ t → ∀ x, |F t x| ≤ H x) (hp : 0 < P)
    (S : Set Space) (ms : MeasurableSet S) :
    (∫ z in {z : ℝ × Space | z.2 ∈ S}, |F z.1 z.2| ∂slab P) ≤
      P * ∫ x in S, H x := by
  have hS : MeasurableSet {z : ℝ × Space | z.2 ∈ S} := measurable_snd ms
  have hi : Integrable (fun z => S.indicator H z.2) (slab P) :=
    (h.indicator ms).comp_snd (volume.restrict (Ioc 0 P))
  have hi' := ((hf.bulk P hp.le).abs.indicator hS)
  have e := slab_constant hp.le hi (C := ∫ x in S, H x) (fun _ _ => integral_indicator ms)
  rw [← integral_indicator hS, ← e]
  refine integral_mono_ae hi' hi ?_
  have hm : ∀ᵐ z ∂slab P, z.1 ∈ Ioc 0 P :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with z hz
  by_cases hx : z.2 ∈ S
  · rw [indicator_of_mem (show z ∈ {z : ℝ × Space | z.2 ∈ S} from hx), indicator_of_mem hx]
    exact bound z.1 hz.1.le z.2
  · rw [indicator_of_notMem (show z ∉ {z : ℝ × Space | z.2 ∈ S} from hx), indicator_of_notMem hx]

/-- Uniform domination by H gives the budgets and the tail limit
needed by massless_confined and confined_rest. L is any positive upper
bound on the spatial integral of H. -/
theorem uniform_envelope (hd : ∀ i j, Decaying (T i j))
    (h : Integrable H) {L : ℝ} (limit : (∫ x, H x) ≤ L)
    (momentum : ∀ i : Fin 3, ∀ t, 0 ≤ t → ∀ x, |T 0 i.succ t x| ≤ H x)
    (stress : ∀ i : Fin 3, ∀ t, 0 ≤ t → ∀ x, |T i.succ i.succ t x| ≤ H x) :
    (∀ P : ℝ, 0 < P → momentumChange T P ≤ 6 * L) ∧
    (∀ P : ℝ, 0 < P → diagonalSize T P ≤ 3 * L * P) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun P => outerStress T P (c*P) / P) atTop (𝓝 0) := by
  have sum3 (f : Fin 3 → ℝ) {x : ℝ} (hf : ∀ i, f i ≤ x) : (∑ i, f i) ≤ 3*x := by
    rw [Fin.sum_univ_three]
    linarith [hf 0, hf 1, hf 2]
  refine ⟨?_, ?_, ?_⟩
  · intro P hp
    unfold momentumChange
    rw [show 6 * L = 3 * (L + L) by ring]
    refine sum3 _ fun i => ?_
    have u := hd 0 i.succ
    refine le_trans (integral_mono ((u.space P).sub (u.space 0)).abs (h.add h) ?_) ?_
    · intro x
      simp only [Pi.add_apply]
      exact (abs_sub _ _).trans (add_le_add (momentum i P hp.le x) (momentum i 0 le_rfl x))
    · simp only [Pi.add_apply, integral_add h h]
      exact add_le_add limit limit
  · intro P hp
    unfold diagonalSize
    rw [mul_assoc, mul_comm L P]
    refine sum3 _ fun i => ?_
    have e := slab_majorant (hd _ _) h (stress i) hp univ MeasurableSet.univ
    simp only [mem_univ, ofPred_true, setIntegral_univ] at e
    exact e.trans (mul_le_mul_of_nonneg_left limit hp.le)
  · intro c hc
    have ht := (tail_tendsto h hc).const_mul 3
    rw [mul_zero] at ht
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (gt_mem_nhds he)] with P hp hε
    have hn : 0 ≤ outerStress T P (c*P) := Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn hp.le), div_lt_iff₀ hp]
    let S := {x : Space | c*P < ‖x‖}
    have ms : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
    have e : outerStress T P (c*P) ≤ 3 * (P * ∫ x in S, H x) :=
      sum3 _ (fun i => slab_majorant (hd _ _) h (stress i) hp S ms)
    exact e.trans_lt (by
      rw [show 3 * (P * ∫ x in S, H x) = (3 * ∫ x in S, H x) * P by ring]
      exact mul_lt_mul_of_pos_right hε hp)

end Zitter.SelfField
