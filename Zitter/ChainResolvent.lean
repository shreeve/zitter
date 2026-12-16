/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainIntegral

/-!
# Splitting a product of Cauchy transforms before taking boundary values

For distinct heights the simple partial fractions have no coincident
poles. Integrate one variable at a time, using only Fubini on a compact
square. The measure can be the same in every factor.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Complex (ofReal_re ofReal_im)

variable {f : ℝ → ℝ} {a b : ℂ}

/-- Cauchy transform in the inverse squared mass, away from the cut [0,1]. -/
def cauchy (f : ℝ → ℝ) (z : ℂ) :=
  ∫ u in Icc (0 : ℝ) 1, (f u : ℂ) / (u - z)

theorem avoid_im (h : a.im ≠ b.im) (u v : ℝ) : (u : ℂ) ≠ v + (a-b) := by
  intro e
  have k := congrArg Complex.im e
  simp only [Complex.add_im, Complex.sub_im, ofReal_im, zero_add] at k
  exact h (sub_eq_zero.mp k.symm)

set_option maxHeartbeats 600000 in
-- Dominated convergence for a complex integral over a real interval.
theorem cauchy_cont (hf : Continuous f) (hz : a.im ≠ 0) :
    Continuous (fun v : ℝ => cauchy f (v+a)) := by
  have q (u v : ℝ) : |a.im| ≤ ‖(u : ℂ) - (v+a)‖ := by
    simpa using Complex.abs_im_le_norm ((u : ℂ) - (v+a))
  have z (u v : ℝ) := norm_pos_iff.mp ((abs_pos.mpr hz).trans_le (q u v))
  refine continuous_iff_continuousAt.mpr fun v => ?_
  refine continuousAt_of_dominated (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun (x u : ℝ) => (f u : ℂ) / (u - (x+a))) (bound := fun u => ‖f u‖ / |a.im|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun x => Eventually.of_forall (fun u => ?_)
    rw [norm_div, Complex.norm_real]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz) (q u x)
  · exact (hf.norm.div_const _).continuousOn.integrableOn_Icc
  refine Eventually.of_forall fun u => ?_
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (f u : ℂ)) v).div
    (by fun_prop) (z u v)

private theorem shift_ne (h : a.im ≠ b.im) : (a-b).im ≠ 0 := by
  rw [Complex.sub_im]
  exact sub_ne_zero.mpr h

private theorem shifted_cont {g : ℝ → ℂ} (hg : Continuous g) (h : a.im ≠ b.im) :
    Continuous (fun x : ℝ × ℝ => g x.1 / (x.1 - (x.2+(b-a)))) := by
  have c : Continuous (fun x : ℝ × ℝ => (x.1:ℂ) - (x.2+(b-a))) :=
    (Complex.continuous_ofReal.comp continuous_fst).sub
      ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
  exact (hg.comp continuous_fst).div c (fun x => sub_ne_zero.mpr (avoid_im h.symm x.1 x.2))

set_option maxHeartbeats 320000 in
-- Rewriting and integrating the partial fraction at fixed v.
private theorem cross_at (hf : Continuous f) {v : ℝ} {B : ℂ}
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) ≠ a)
    (hb : (v : ℂ) ≠ b) (h : a.im ≠ b.im)
    (s : IntegrableOn (fun u : ℝ => (f u : ℂ) / (u-a) * (B / (v - (u+(b-a))))) (Icc 0 1)) :
    cauchy f a * (B / (v-b)) = B * cauchy f (v+(a-b)) / (v-b) +
      ∫ u in Icc (0 : ℝ) 1, (f u : ℂ) / (u-a) * (B / (v - (u+(b-a)))) := by
  have d : Continuous (fun u : ℝ => (u : ℂ) - (v+(a-b))) :=
    Complex.continuous_ofReal.sub continuous_const
  have r : IntegrableOn (fun u : ℝ => (f u : ℂ) / (u-(v+(a-b)))) (Icc 0 1) :=
    ((Complex.continuous_ofReal.comp hf).div d
      (fun u => sub_ne_zero.mpr (avoid_im h u v))).continuousOn.integrableOn_Icc
  rw [cauchy, cauchy, ← integral_mul_const,
    show B * (∫ u in Icc (0 : ℝ) 1, (f u : ℂ) / (u-(v+(a-b)))) / (v-b) =
      (B / (v-b)) * (∫ u in Icc (0 : ℝ) 1, (f u : ℂ) / (u-(v+(a-b)))) by ring,
    ← integral_const_mul, ← integral_add (r.const_mul _) s]
  refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
  have za := sub_ne_zero.mpr (ha u hu)
  have zb := sub_ne_zero.mpr (hb)
  have z := sub_ne_zero.mpr (avoid_im h u v)
  rw [show (v:ℂ) - (u+(b-a)) = -((u : ℂ) - (v+(a-b))) by ring]
  field_simp
  ring

set_option maxHeartbeats 380000 in
-- Fubini on the compact square plus a complex partial fraction identity.
private theorem cross (hf : Continuous f) {g : ℝ → ℂ} (hg : Continuous g)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) ≠ a)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) ≠ b) (h : a.im ≠ b.im) :
    IntegrableOn (fun u : ℝ => (f u : ℂ) / (u-a) *
      (∫ v in Icc (0 : ℝ) 1, g v / (v - (u+(b-a))))) (Icc 0 1) ∧
    cauchy f a * (∫ v in Icc (0 : ℝ) 1, g v / (v-b)) =
    (∫ v in Icc (0 : ℝ) 1, (g v * cauchy f (v+(a-b))) / (v-b)) +
    ∫ u in Icc (0 : ℝ) 1, (f u : ℂ) / (u-a) *
      (∫ v in Icc (0 : ℝ) 1, g v / (v - (u+(b-a)))) := by
  let j (v u : ℝ) := (f u : ℂ) / (u-a) * (g v / (v - (u+(b-a))))
  have cj : ContinuousOn (Function.uncurry j) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have c : ContinuousOn (fun x : ℝ × ℝ => (f x.2 : ℂ) / (x.2-a))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp (hf.comp continuous_snd)).continuousOn.div
        ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).continuousOn
        (fun x hx => sub_ne_zero.mpr (ha x.2 hx.2))
    exact c.mul (shifted_cont hg h).continuousOn
  have ij := cj.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at ij
  rw [← Measure.prod_restrict] at ij
  have i : IntegrableOn (fun v : ℝ => g v * cauchy f (v+(a-b)) / (v-b)) (Icc 0 1) := by
    have cv : Continuous (fun v : ℝ => (v:ℂ) - b) :=
      Complex.continuous_ofReal.sub continuous_const
    exact ((hg.mul (cauchy_cont hf (shift_ne h))).continuousOn.div cv.continuousOn
      (fun v hv => sub_ne_zero.mpr (hb v hv))).integrableOn_Icc
  have fold (u : ℝ) : (f u : ℂ) / (u-a) *
      (∫ v in Icc (0 : ℝ) 1, g v / (v - (u+(b-a)))) = ∫ v in Icc (0 : ℝ) 1, j v u :=
    (integral_const_mul _ (fun v : ℝ => g v / (v - (u+(b-a))))).symm
  simp_rw [fold]
  have t : IntegrableOn (fun u => ∫ v in Icc (0 : ℝ) 1, j v u) (Icc 0 1) :=
    ij.integral_prod_right
  constructor
  · exact t
  have w : IntegrableOn (fun v => ∫ u in Icc (0 : ℝ) 1, j v u) (Icc 0 1) :=
    ij.integral_prod_left
  rw [← integral_integral_swap ij, ← integral_add i w,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ij.prod_right_ae] with v hv sv
  exact cross_at (a := a) (b := b) (v := v) (B := g v) hf ha (hb v hv) h sv

variable {z : ℕ → ℂ} {s : Finset ℕ} {k : ℕ}

/-- Density belonging to a single simple fraction prior to taking the limit. -/
def slice (f : ℝ → ℝ) (z : ℕ → ℂ) (s : Finset ℕ) (k : ℕ) (v : ℝ) :=
  (f v : ℂ) * ∏ j ∈ s.erase k, cauchy f (v+(z j-z k))

private theorem slice_cont (hf : Continuous f)
    (sep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → (z j).im ≠ (z k).im) (hk : k ∈ s) :
    Continuous (slice f z s k) := by
  unfold slice
  refine (Complex.continuous_ofReal.comp hf).mul (continuous_finsetProd _ fun j hj => ?_)
  have m := Finset.mem_erase.mp hj
  exact cauchy_cont hf (shift_ne (sep j m.2 k hk m.1))

private theorem slice_shift (f : ℝ → ℝ) (z : ℕ → ℂ) (s : Finset ℕ) (k : ℕ) (a : ℂ) (u : ℝ) :
    slice f (fun j => u+(z j-a)) s k = slice f z s k := by
  funext v
  have e (j : ℕ) : (u+(z j-a))-(u+(z k-a)) = z j-z k := by ring
  simp only [slice,e]

/-- A product of integrals decomposes without multiple poles when the evaluation
points have pairwise distinct imaginary parts. No positivity assumption on f. -/
theorem split_product (hf : Continuous f) (hs : s.Nonempty)
    (off : ∀ j ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) ≠ z j)
    (sep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → (z j).im ≠ (z k).im) :
    (∏ j ∈ s, cauchy f (z j)) =
      ∑ k ∈ s, ∫ v in Icc (0 : ℝ) 1, slice f z s k v / (v-z k) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases non : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      simp [cauchy, slice]
    have left := Finset.mem_insert_self a s
    have right : ∀ {j : ℕ}, j ∈ s → j ∈ insert a s := fun hj => Finset.mem_insert_of_mem hj
    have hj (j : ℕ) (h : j ∈ s) : (z a).im ≠ (z j).im :=
      sep a left j (right h) (fun e => ha (e.symm ▸ h))
    have old (j : ℕ) (h : j ∈ s) (k : ℕ) (q : k ∈ s) :=
      sep j (right h) k (right q)
    have part (k : ℕ) (hk : k ∈ s) :=
      cross hf (slice_cont hf old hk) (off a left) (off k (right hk)) (hj k hk)
    have inner (u : ℝ) :
        (∏ j ∈ s, cauchy f (u + (z j-z a))) =
        ∑ k ∈ s, ∫ v in Icc (0 : ℝ) 1, slice f z s k v / (v - (u+(z k-z a))) := by
      have aux := ih (z := fun j => u+(z j-z a)) non
        (fun j h v _ => avoid_im (hj j h).symm v u)
        (fun j h k q l => by simpa using old j h k q l)
      simpa only [slice_shift] using aux
    rw [Finset.prod_insert ha, ih non (fun j h => off j (right h)) old,
      Finset.mul_sum, Finset.sum_insert ha, add_comm]
    have main : (∫ v in Icc (0 : ℝ) 1, slice f z (insert a s) a v / (v-z a)) =
        ∑ k ∈ s, ∫ u in Icc (0 : ℝ) 1, (f u : ℂ) / (u-z a) *
          (∫ v in Icc (0 : ℝ) 1, slice f z s k v / (v - (u+(z k-z a)))) := by
      rw [← integral_finsetSum _ (fun k hk => (part k hk).1)]
      refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
      rw [slice, Finset.erase_insert ha, inner, ← Finset.mul_sum]
      ring
    rw [main, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [(part k hk).2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc (fun v _ => ?_)
    have d : a ≠ k := fun e => ha (e.symm ▸ hk)
    rw [slice, slice, Finset.erase_insert_of_ne d,
      Finset.prod_insert (show a ∉ s.erase k from fun h => ha (Finset.mem_erase.mp h).2)]
    ring

end Cut

end Zitter.BubbleChain
