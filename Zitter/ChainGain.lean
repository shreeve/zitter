/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainOriented

/-!
# Reading the next moment in both observables

The polynomial q has degree n+1 with top term opposite to X times
the degree n polynomial p. The first n centered moments vanish.
One more sample corrects the resulting extra subtraction, both for
the ordinary Cauchy integral and for the full magnetic kernel.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p q : ℝ[X]} {g : ℝ → ℝ} {n : ℕ} {x : ℝ}

private theorem row_sum (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (d : p.degree = n) (l : (q + X * p).natDegree ≤ n) (hx : 0 < x) :
    (∫ v in Icc (0 : ℝ) 1, q.eval v * (g v / (v + 1/x))) + readout p.eval g =
      q.eval (-1/x) * ∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) := by
  let r := q + X*p + C (1/x)*p
  have j : r.natDegree ≤ n :=
    (natDegree_add_le ..).trans (max_le l ((natDegree_C_mul_le ..).trans
      (natDegree_le_of_degree_le d.le)))
  have e : r.eval (-1/x) = q.eval (-1/x) := by
    simp only [r,eval_add,eval_mul,eval_X,eval_C]
    ring
  have m := Cut.at_polynomial i hx z j
  rw [e] at m
  refine Eq.trans ?_ m
  rw [readout,← integral_add ((Cut.kernel_int i hx).continuousOn_mul
    q.continuous.continuousOn isCompact_Icc)
    (i.continuousOn_mul p.continuous.continuousOn isCompact_Icc)]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have a := hv.1
  simp only [r,eval_add,eval_mul,eval_X,eval_C]
  field_simp
  ring

theorem add_sample_point (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (d : p.degree = n) (l : (q + X * p).natDegree ≤ n)
    (b : ∀ y ≤ 0, 0 < q.eval y) (hx : 0 < x) :
    readout (spacelike q x) g + (1 / q.eval (-1/x)) * readout p.eval g =
      readout (spacelike 1 x) g := by
  have w := b (-1/x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have e : (fun v => spacelike q x v * g v) =
      fun v => q.eval v * (g v / (v + 1/x)) / q.eval (-1/x) := by
    ext v
    unfold spacelike
    ring
  rw [ordinary,readout,e,integral_div,div_mul_eq_mul_div,one_mul,
    ← add_div,row_sum i z d l hx,mul_div_cancel_left₀ _ w.ne']

/-- Coefficient of the scaled moment of p for the magnetic kernel. -/
def magneticGain (q : ℝ[X]) : ℝ :=
  ∫ r in Ioo (0 : ℝ) 1, (1-r) / q.eval (-1 / transfer r)

theorem gain_pos (b : ∀ y ≤ 0, 0 < q.eval y) : 0 < magneticGain q := by
  obtain ⟨a,ha,m⟩ := Cut.exterior_floor b
  let f (r : ℝ) := (1-r) / q.eval (-1 / transfer r)
  have bound (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : f r ∈ Ioc (0 : ℝ) (1/a) := by
    have l := transfer_pos hr
    have w := m (-1 / transfer r) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have z := sub_pos.mpr hr.2
    exact ⟨div_pos z (ha.trans_le w),div_le_div₀ zero_le_one (sub_le_self 1 hr.1.le) ha w⟩
  have j : IntegrableOn f (Ioo 0 1) := by
    have c : IntegrableOn (fun _ => 1/a) (Ioo (0 : ℝ) 1) :=
      continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have v : Measurable f := by
      unfold f transfer
      have u := q.continuous.measurable
      fun_prop
    refine c.mono' v.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (bound r hr).1.le]
    exact (bound r hr).2
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ j).mpr
  · have s : Ioo (0 : ℝ) 1 ⊆ Function.support f :=
      fun r hr => (bound r hr).1.ne'
    simp [inter_eq_self_of_subset_right s]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (bound r hr).1.le

theorem add_sample_static (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (d : p.degree = n) (l : (q + X * p).natDegree ≤ n)
    (b : ∀ y ≤ 0, 0 < q.eval y) :
    readout (Static.kernel q) g + magneticGain q * readout p.eval g =
      readout (Static.kernel 1) g := by
  have u := Static.magnetic_fold (p := 1) (by simp) i
  have w := Static.magnetic_fold b i
  apply eq_sub_iff_add_eq'.mp
  unfold readout
  rw [magneticGain,← integral_mul_const,u.2,w.2,← integral_sub u.1 w.1]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have y := transfer_pos hr
  have a := b (-1 / transfer r) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  simp only [eval_one,one_mul,div_one]
  have m := row_sum i z d l y
  unfold readout at m
  have algebra {c w u x y : ℝ} (hc : 0 < c) (he : y + u = c * x) :
      w / c * u = w * x - w / c * y := by
    field_simp
    linear_combination w * he
  exact algebra a m

end Recovery

end Zitter.BubbleChain
