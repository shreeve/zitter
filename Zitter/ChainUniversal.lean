/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainAnnihilator
import Zitter.ChainAccuracy

/-!
# Every universal reweighting is a polynomial on the pair interval

Require exactness for every supported signed density obeying the
same cancellations. Recover the multiplier as one plus the linear
denominator times a combination of the known zero moments.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial

variable {w g : ℝ → ℝ} {n : ℕ} {x B : ℝ}

/-- One multiplier must work for *all* integrable densities supported
on the pair interval with the prescribed n zero moments. It may depend
on x and on the physical parameters. No shape or degree is assumed. -/
def ExactWeight (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  IntegrableOn w (Icc 0 (1 / 4)) ∧
  ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) → (∀ v > 1 / 4, g v = 0) →
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v^k) = 0) →
    IntegrableOn (fun v => w v * (g v / (v + 1/x))) (Icc 0 1) ∧
    (∫ v in Icc (0 : ℝ) 1, w v * (g v / (v + 1/x))) =
      ∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x)

private theorem insert_zero (F : ℝ → ℝ → ℝ) (h : ∀ v, F v 0 = 0) (g : ℝ → ℝ) :
    (∫ v in Icc (0 : ℝ) 1, F v ((Icc (0 : ℝ) (1 / 4)).indicator g v)) =
      ∫ v in Icc (0 : ℝ) (1 / 4), F v (g v) := by
  have s : Icc (0 : ℝ) (1 / 4) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have eq (v : ℝ) : F v ((Icc (0 : ℝ) (1 / 4)).indicator g v) =
      (Icc (0 : ℝ) (1 / 4)).indicator (fun u => F u (g u)) v := by
    by_cases e : v ∈ Icc (0 : ℝ) (1 / 4)
    · rw [indicator_of_mem e,indicator_of_mem e]
    rw [indicator_of_notMem e,indicator_of_notMem e,h]
  simp_rw [eq]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right s]

private theorem bounded_test (h : ExactWeight w n x) (mg : Measurable g)
    (b : ∀ v, ‖g v‖ ≤ B)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) (1 / 4), v ^ k * g v) = 0) :
    (∫ v in Icc (0 : ℝ) (1 / 4), w v * (g v / (v + 1/x))) =
      ∫ v in Icc (0 : ℝ) (1 / 4), g v / (v + 1/x) := by
  let J := Icc (0 : ℝ) (1 / 4)
  have i : IntegrableOn g J := by
    have a : IntegrableOn (fun _ => (1 : ℝ)) J :=
      continuous_const.continuousOn.integrableOn_Icc
    simpa only [IntegrableOn,one_mul] using
      a.mul_bdd mg.aestronglyMeasurable (Eventually.of_forall b)
  have j := (integrable_indicator_iff measurableSet_Icc).mpr i
  have a (v : ℝ) (hv : 1 / 4 < v) : J.indicator g v = 0 :=
    indicator_of_notMem (show v ∉ J from fun e => hv.not_ge e.2) _
  have l (k : ℕ) (hk : k < n) : (∫ v in Icc (0 : ℝ) 1, J.indicator g v * v^k) = 0 := by
    refine (insert_zero (fun v y => y * v^k) (fun _ => zero_mul _) g).trans ?_
    simpa only [mul_comm] using z k hk
  have e := (h.2 _ j.integrableOn a l).2
  exact (insert_zero (fun v y => w v * (y / (v + 1/x))) (by simp) g).symm.trans
    (e.trans (insert_zero (fun v y => y / (v + 1/x)) (by simp) g))

private theorem quotient (hx : 0 < x) (h : ExactWeight w n x) :
    ∃ c : Fin n → ℝ, ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) (1 / 4)),
      w v * (1 / (v + 1/x)) - 1 / (v + 1/x) = ∑ k : Fin n, c k * v ^ k.val := by
  have a : ContinuousOn (fun v : ℝ => 1 / (v + 1/x)) (Icc 0 (1 / 4)) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const) fun v hv =>
      (add_pos_of_nonneg_of_pos hv.1 (one_div_pos.mpr hx)).ne'
  have i := h.1.mul_continuousOn a isCompact_Icc
  have j := a.integrableOn_Icc (μ := volume)
  apply annihilator (i.sub j) (fun k _ =>
    (continuous_id.pow k).continuousOn.integrableOn_Icc)
  rintro g mg ⟨B,b⟩ z
  have p := bounded_test h mg b z
  have u := i.mul_bdd mg.aestronglyMeasurable (Eventually.of_forall b)
  have l := j.mul_bdd mg.aestronglyMeasurable (Eventually.of_forall b)
  rw [← sub_eq_zero,← integral_sub _ _] at p
  · refine Eq.trans ?_ p
    apply integral_congr_ae
    filter_upwards with v
    simp only [Pi.sub_apply]
    ring
  · simpa only [mul_assoc,div_eq_mul_inv,one_mul,mul_comm,mul_one,mul_left_comm] using u
  · simpa only [div_eq_mul_inv,one_mul,mul_comm,mul_one] using l

/-- The multiplier is forced by the moment data up to a null set.
The degree bound and the exterior normalization are conclusions. -/
theorem forced_polynomial (hx : 0 < x) (h : ExactWeight w n x) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.eval (-1/x) = 1 ∧
      w =ᵐ[volume.restrict (Icc (0 : ℝ) (1 / 4))] fun v => p.eval v := by
  obtain ⟨c,e⟩ := quotient hx h
  let r (k : Fin n) := (X + C (1/x)) * (C (c k) * X ^ k.val)
  refine ⟨1 + ∑ k, r k, natDegree_add_le .. |>.trans (max_le (by simp)
    (natDegree_sum_le_of_forall_le _ r ?_)),?_,?_⟩
  · intro k _
    refine (natDegree_mul_le ..).trans ?_
    rw [natDegree_X_add_C]
    exact (Nat.add_le_add_left ((natDegree_C_mul_le ..).trans
      (natDegree_X_pow _).le) _).trans (by omega)
  · simp [r,eval_finsetSum,neg_div]
  filter_upwards [e,ae_restrict_mem measurableSet_Icc] with v hv hJ
  have hv' := hJ.1
  simp only [r,eval_add,eval_one,eval_finsetSum,eval_mul,eval_X,eval_C,eval_pow,← Finset.mul_sum]
  rw [← hv]
  field_simp
  ring

/-- Transfer an a.e. equality on the pair interval to a product
on the entire integration interval, including its zero region. -/
theorem on_support {p : ℝ → ℝ}
    (h : w =ᵐ[volume.restrict (Icc (0 : ℝ) (1 / 4))] p)
    (s : ∀ v > 1 / 4, g v = 0) :
    (fun v => w v * g v) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun v => p v * g v := by
  have l := ae_restrict_of_ae (s := Icc (0 : ℝ) 1) ((ae_restrict_iff' measurableSet_Icc).mp h)
  filter_upwards [l,interior_ae] with v hv a
  by_cases e : 1 / 4 < v
  · simp [s v e]
  rw [hv ⟨a.1.le,le_of_not_gt e⟩]

/-- Necessary and sufficient characterization of every exact multiplier. -/
theorem exact_iff (hx : 0 < x) :
    ExactWeight w n x ↔ ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.eval (-1/x) = 1 ∧
      w =ᵐ[volume.restrict (Icc (0 : ℝ) (1 / 4))] fun v => p.eval v := by
  refine ⟨forced_polynomial hx,?_⟩
  rintro ⟨p,hp,e,r⟩
  refine ⟨p.continuous.continuousOn.integrableOn_Icc.congr_fun_ae r.symm,?_⟩
  intro g i s z
  have l := on_support (g := fun v => g v / (v + 1/x)) r (fun v hv => by simp [s v hv])
  refine ⟨((kernel_int i hx).continuousOn_mul p.continuous.continuousOn
    isCompact_Icc).congr_fun_ae l.symm,?_⟩
  rw [integral_congr_ae l,at_polynomial i hx z hp,e,one_mul]

/-- The same Chebyshev bound is optimal even for measurable weights
and an essential supremum. -/
theorem exact_bound (hx : 0 < x) (h : ExactWeight w n x)
    (b : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) (1 / 4)), |w v| ≤ B) :
    (amplification n x)⁻¹ ≤ B := by
  obtain ⟨p,hp,e,r⟩ := forced_polynomial hx h
  have a : (fun v => max |p.eval v| B) =ᵐ[volume.restrict (Icc (0 : ℝ) (1 / 4))]
      fun _ => B := by
    filter_upwards [r,b] with v hv l
    exact max_eq_right (hv ▸ l)
  have c := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1 / 4)
    a (p.continuous.abs.max continuous_const).continuousOn continuousOn_const
  exact minimax hx hp e fun _ hv => max_eq_right_iff.mp (c hv)

/-- The optimum is attained, including the case of no moment data. -/
theorem exact_minimum (hx : 0 < x) (n : ℕ) :
    IsLeast {B : ℝ | ∃ w : ℝ → ℝ, ExactWeight w n x ∧
      ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) (1 / 4)), |w v| ≤ B}
      (amplification n x)⁻¹ := by
  refine ⟨⟨fun v => (filterPoly n x).eval v,
    (exact_iff hx).mpr ⟨_,filter_degree n x,filter_outside n hx,EventuallyEq.rfl⟩,
    ae_restrict_of_forall_mem measurableSet_Icc (fun _ hv => filter_bound n hx hv)⟩,?_⟩
  rintro B ⟨w,h,b⟩
  exact exact_bound hx h b

/-- A zero multiplier is excluded even though every known moment vanishes. -/
theorem zero_fails (hx : 0 < x) (n : ℕ) : ¬ ExactWeight (fun _ => 0) n x := by
  intro h
  exact (inv_pos.mpr (amplification_pos n hx)).not_ge
    (exact_bound hx h (B := 0) (by simp))

end Cut

end Zitter.BubbleChain
