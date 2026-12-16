/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainAccuracy

/-!
# A single extremal polynomial for the signed density

Choose a monic polynomial minimizing the absolute integral against a
given signed density. Finite dimensionality is used in the image in
L1, so neither strict positivity nor an injectivity assumption is needed.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial Metric

private theorem nearest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (y : E) :
    ∃ u : V, ∀ v : V, ‖y - u.val‖ ≤ ‖y - v.val‖ := by
  let _ := FiniteDimensional.proper_real V
  let B := closedBall (0 : V) (2 * ‖y‖)
  have z : (0 : V) ∈ B := mem_closedBall_self (by positivity)
  have c : Continuous (fun v : V => ‖y - v.val‖) :=
    (continuous_const.sub continuous_subtypeVal).norm
  obtain ⟨u,_,b⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,z⟩ c.continuousOn
  refine ⟨u,fun v => ?_⟩
  by_cases h : v ∈ B
  · exact b h
  have a : ‖y - u.val‖ ≤ ‖y‖ := by simpa using b z
  have l : 2 * ‖y‖ < ‖v.val‖ := by
    simpa [B,mem_closedBall] using h
  have m := norm_le_norm_sub_add v.val y
  rw [norm_sub_rev] at m
  linarith

variable {g : ℝ → ℝ} (i : IntegrableOn g (Icc 0 1))

include i in
private theorem prod_int (p : ℝ[X]) :
    Integrable (fun v => p.eval v * g v) (volume.restrict (Icc (0 : ℝ) 1)) :=
  i.continuousOn_mul p.continuous.continuousOn isCompact_Icc

private def embed (i : IntegrableOn g (Icc 0 1)) :
    ℝ[X] →ₗ[ℝ] (ℝ →₁[volume.restrict (Icc (0 : ℝ) 1)] ℝ) where
  toFun p := Integrable.toL1 _ (prod_int i p)
  map_add' p q := by
    rw [← Integrable.toL1_add,Integrable.toL1_eq_toL1_iff]
    filter_upwards with v
    simp only [Pi.add_apply,eval_add,add_mul]
  map_smul' t p := by
    rw [RingHom.id_apply,← Integrable.toL1_smul,Integrable.toL1_eq_toL1_iff]
    filter_upwards with v
    simp only [eval_smul,smul_eq_mul,mul_assoc]

private theorem norm_embed (p : ℝ[X]) :
    ‖embed i p‖ = variation (fun v => p.eval v * g v) := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(i.continuousOn_mul p.continuous.continuousOn
    isCompact_Icc).coeFn_toL1] with v hv
  exact (congrArg (fun t => ‖t‖) hv).trans (Real.norm_eq_abs _)

include i in
/-- Minimize over every monic polynomial of degree n. This is a
weighted L1 problem with the absolute density as the weight. -/
theorem least_monic (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.degree = n ∧
      ∀ r : ℝ[X], r.degree < n →
        variation (fun v => p.eval v * g v) ≤
        variation (fun v => (p + r).eval v * g v) := by
  let L := (embed i).domRestrict (degreeLT ℝ n)
  let _ := Module.Finite.range L
  obtain ⟨⟨u,hu⟩,h⟩ := nearest L.range (embed i (X^n))
  obtain ⟨q,rfl⟩ := hu
  have d := mem_degreeLT.mp q.property
  refine ⟨X^n - q.val,monic_X_pow_sub d,?_,?_⟩
  · rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow];exact d),degree_X_pow]
  intro r hr
  let b : degreeLT ℝ n := q - ⟨r,mem_degreeLT.mpr hr⟩
  have z := h ⟨L b,LinearMap.mem_range_self L b⟩
  change ‖embed i (X^n) - embed i q.val‖ ≤ ‖embed i (X^n) - embed i (q.val - r)‖ at z
  rw [← map_sub,← map_sub,sub_sub_eq_add_sub,add_sub_right_comm,norm_embed,norm_embed] at z
  exact z

end Cut

end Zitter.BubbleChain
