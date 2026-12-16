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
    (V : Submodule ℝ (E × ℝ)) [FiniteDimensional ℝ V] (z : E × ℝ)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (proj : ∀ v : V, |v.val.2| ≤ ‖v.val.1‖) :
    ∃ u : V, ∀ v : V, ‖z.1 + u.val.1‖ - t * (z.2 + u.val.2) ≤
      ‖z.1 + v.val.1‖ - t * (z.2 + v.val.2) := by
  let _ := FiniteDimensional.proper_real V
  let R := 2 * ‖z.1‖ / (1-t)
  let B := closedBall (0 : V) R
  have m := sub_pos.mpr ht.2
  have a : (0 : V) ∈ B := mem_closedBall_self (by unfold R; positivity)
  let F (v : V) := ‖z.1 + v.val.1‖ - t * (z.2 + v.val.2)
  have c : Continuous F := by unfold F; fun_prop
  obtain ⟨u,_,b⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,a⟩ c.continuousOn
  refine ⟨u,fun v => ?_⟩
  by_cases h : v ∈ B
  · exact b h
  refine le_trans (b a) ?_
  have l : R < ‖v.val.1‖ := by
    have y : R < ‖v.val‖ := by simpa [B,mem_closedBall] using h
    rwa [Prod.norm_def,Real.norm_eq_abs,max_eq_left (proj v)] at y
  have j := (div_lt_iff₀ m).mp l
  have k := norm_add_le (z.1+v.val.1) (-z.1)
  rw [add_right_comm,add_neg_cancel,zero_add,norm_neg] at k
  have w := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (proj v)) ht.1
  change ‖z.1 + 0‖ - t * (z.2 + 0) ≤ _
  rw [add_zero,add_zero]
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
/-- Existence for a tilted weighted absolute integral. The linear
functional is dominated in absolute value by the weighted norm.
A tilt less than one retains coercivity on the graph of the map. -/
theorem tilted_minimum (L : ℝ[X] →ₗ[ℝ] ℝ)
    (bound : ∀ q, |L q| ≤ variation (fun v => q.eval v * g v))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (base : ℝ[X]) (n : ℕ) :
    ∃ u : ℝ[X], u.degree < n ∧ ∀ r : ℝ[X], r.degree < n →
      variation (fun v => (base + u).eval v * g v) - t * L (base + u) ≤
        variation (fun v => (base + u + r).eval v * g v) - t * L (base + u + r) := by
  let G := ((embed i).prod L).domRestrict (degreeLT ℝ n)
  let _ := Module.Finite.range G
  have h (v : G.range) : |v.val.2| ≤ ‖v.val.1‖ := by
    obtain ⟨u,e⟩ := v.property
    rw [← e]
    change |L u.val| ≤ ‖embed i u.val‖
    rw [norm_embed]
    exact bound _
  obtain ⟨⟨x,hx⟩,b⟩ := nearest G.range (embed i base,L base) t ht h
  obtain ⟨u,rfl⟩ := hx
  refine ⟨u.val,mem_degreeLT.mp u.property,fun r hr => ?_⟩
  let w : degreeLT ℝ n := u + ⟨r,mem_degreeLT.mpr hr⟩
  have z := b ⟨G w,LinearMap.mem_range_self G w⟩
  change ‖embed i base + embed i u.val‖ - t * (L base + L u.val) ≤
    ‖embed i base + embed i (u.val+r)‖ - t * (L base + L (u.val+r)) at z
  rw [← map_add,← map_add,← map_add,← map_add,← add_assoc,norm_embed,norm_embed] at z
  exact z

include i in
/-- Minimize over every monic polynomial of degree n. This is a
weighted L1 problem with the absolute density as the weight. -/
theorem least_monic (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.degree = n ∧
      ∀ r : ℝ[X], r.degree < n →
        variation (fun v => p.eval v * g v) ≤
        variation (fun v => (p + r).eval v * g v) := by
  have h (p : ℝ[X]) : |(0 : ℝ[X] →ₗ[ℝ] ℝ) p| ≤ variation (fun v => p.eval v * g v) := by
    rw [LinearMap.zero_apply,abs_zero]
    exact integral_nonneg fun _ => abs_nonneg _
  obtain ⟨u,d,b⟩ := tilted_minimum i 0 h (show (0:ℝ) ∈ Ico 0 1 by simp) (X^n) n
  refine ⟨X^n + u,?_,?_,fun r hr => ?_⟩
  · simpa only [sub_neg_eq_add] using monic_X_pow_sub (p := -u) (by rw [degree_neg]; exact d)
  · rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow];exact d),degree_X_pow]
  simpa only [zero_mul,sub_zero] using b r hr

end Cut

end Zitter.BubbleChain
