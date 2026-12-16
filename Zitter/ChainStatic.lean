/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainExterior

/-!
# A positive transform for the static magnetic kernel

The same polynomial that normalizes each spacelike integrand gives
an explicit kernel for the entire magnetic contribution. Its sign is
fixed by the polynomial on the pair interval.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Static
open Polynomial


variable {p : ℝ[X]} {g : ℝ → ℝ} {v r b : ℝ}

private def factor (p : ℝ[X]) (v r : ℝ) :=
  (1-r) / (v + 1 / transfer r) / p.eval (-1 / transfer r)

/-- A single kernel in the inverse spectral mass variable.
At p = 1 this is the original magnetic kernel. -/
def kernel (p : ℝ[X]) (v : ℝ) :=
  p.eval v * ∫ r in Ioo (0 : ℝ) 1, factor p v r

private theorem factor_bounds (hb : 0 < b) (h : ∀ z ≤ 0, b ≤ p.eval z)
    (hv : 0 ≤ v) (hr : r ∈ Ioo (0 : ℝ) 1) :
    factor p v r ∈ Ioc 0 (1/b) := by
  have a := sub_pos.mpr hr.2
  have l := transfer_pos hr
  have z := h (-1 / transfer r) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have w := hb.trans_le z
  unfold factor
  refine ⟨by positivity,div_le_div₀ (by norm_num) ?_ hb z⟩
  refine (div_le_div_of_nonneg_left a.le (one_div_pos.mpr l)
    (le_add_of_nonneg_left hv)).trans ?_
  rw [one_div,div_inv_eq_mul,transfer,
    show (1-r) * (r^2 / (1-r)) = r^2 by field_simp]
  exact pow_le_one₀ hr.1.le hr.2.le

private theorem factor_meas (p : ℝ[X]) :
    Measurable (Function.uncurry (factor p)) := by
  unfold Function.uncurry factor transfer
  have c := p.continuous.measurable
  fun_prop

private theorem factor_int (h : ∀ z ≤ 0, 0 < p.eval z) (hv : 0 ≤ v) :
    IntegrableOn (factor p v) (Ioo 0 1) := by
  obtain ⟨b,hb,l⟩ := Cut.exterior_floor h
  have i : IntegrableOn (fun _ => 1/b) (Ioo (0 : ℝ) 1) :=
    continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have m : Measurable (factor p v) := by
    unfold factor transfer
    have c := p.continuous.measurable
    fun_prop
  refine i.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have a := factor_bounds hb l hv hr
  rw [Real.norm_of_nonneg a.1.le]
  exact a.2

private theorem factor_positive (h : ∀ z ≤ 0, 0 < p.eval z) (hv : 0 ≤ v) :
    0 < ∫ r in Ioo (0 : ℝ) 1, factor p v r := by
  obtain ⟨b,hb,l⟩ := Cut.exterior_floor h
  have a {r : ℝ} (hr : r ∈ Ioo 0 1) := factor_bounds hb l hv hr
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ _).mpr
  · have e : Ioo (0 : ℝ) 1 ⊆ Function.support (factor p v) :=
      fun r hr => (a hr).1.ne'
    simp [inter_eq_self_of_subset_right e]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (a hr).1.le
  · exact factor_int h hv

/-- The kernel has exactly the sign of its numerator polynomial. -/
theorem sign (h : ∀ z ≤ 0, 0 < p.eval z) (hv : 0 ≤ v) (y : ℝ) :
    0 ≤ kernel p v * y ↔ 0 ≤ p.eval v * y := by
  rw [kernel,mul_right_comm]
  have t := factor_positive h hv
  exact ⟨fun a => nonneg_of_mul_nonneg_left a t,fun a => mul_nonneg a t.le⟩

private theorem joint_int (h : ∀ z ≤ 0, 0 < p.eval z) (i : IntegrableOn g (Icc 0 1)) :
    Integrable (fun a : ℝ × ℝ => factor p a.1 a.2 * (p.eval a.1 * g a.1))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  obtain ⟨b,hb,l⟩ := Cut.exterior_floor h
  have j := i.continuousOn_mul p.continuous.continuousOn isCompact_Icc
  refine ((j.norm.const_mul (1/b)).comp_fst _).mono'
    ((factor_meas p).aestronglyMeasurable.mul j.aestronglyMeasurable.comp_fst) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with a ha
  have m := factor_bounds hb l ha.1.1 ha.2
  rw [norm_mul,Real.norm_of_nonneg m.1.le]
  exact mul_le_mul_of_nonneg_right m.2 (norm_nonneg _)

private theorem at_mass (p : ℝ[X]) (g : ℝ → ℝ) (v : ℝ) :
    kernel p v * g v =
      ∫ r in Ioo (0 : ℝ) 1, factor p v r * (p.eval v * g v) := by
  rw [integral_mul_const,kernel]
  ring

/-- The magnetic readout exists even on noisy data. No exact
cancellations in the data are required for absolute convergence. -/
theorem magnetic_int (h : ∀ z ≤ 0, 0 < p.eval z) (i : IntegrableOn g (Icc 0 1)) :
    IntegrableOn (fun v => kernel p v * g v) (Icc 0 1) :=
  (joint_int h i).integral_prod_left.congr
    (Eventually.of_forall fun v => (at_mass p g v).symm)

/-- Exchange the magnetic and inverse-mass integrals, even when
the measured density g fails all the required cancellations. -/
theorem magnetic_fold (h : ∀ z ≤ 0, 0 < p.eval z) (i : IntegrableOn g (Icc 0 1)) :
    let row := fun r => (1-r) / p.eval (-1 / transfer r) *
      ∫ v in Icc (0 : ℝ) 1, p.eval v * (g v / (v + 1 / transfer r))
    IntegrableOn row (Ioo 0 1) ∧
      (∫ v in Icc (0 : ℝ) 1, kernel p v * g v) = ∫ r in Ioo (0 : ℝ) 1, row r := by
  let F (a : ℝ × ℝ) := factor p a.1 a.2 * (p.eval a.1 * g a.1)
  have j := joint_int h i
  have per (r : ℝ) : (∫ v in Icc (0 : ℝ) 1, F (v,r)) =
      (1-r) / p.eval (-1 / transfer r) *
        ∫ v in Icc (0 : ℝ) 1, p.eval v * (g v / (v + 1 / transfer r)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only [F,factor]
    ring
  refine ⟨j.integral_prod_right.congr (Eventually.of_forall per),?_⟩
  simp_rw [at_mass p g]
  change (∫ v in Icc (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) 1, F (v,r)) = _
  rw [integral_integral_swap j]
  exact integral_congr_ae (Eventually.of_forall per)

/-- Absolute convergence justifies folding the polynomial through the
magnetic integral. This identity holds for every test density with the
specified moments, independently of any model for the spectrum. -/
theorem integrate {n : ℕ} (h : ∀ z ≤ 0, 0 < p.eval z) (d : p.natDegree ≤ n)
    (i : IntegrableOn g (Icc 0 1))
    (m : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) :
    IntegrableOn (fun v => kernel p v * g v) (Icc 0 1) ∧
    (∫ v in Icc (0 : ℝ) 1, kernel p v * g v) =
      ∫ r in Ioo (0 : ℝ) 1, (1-r) *
        ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / transfer r) := by
  refine ⟨magnetic_int h i,(magnetic_fold h i).2.trans ?_⟩
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have l := transfer_pos hr
  have w := h (-1 / transfer r) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  rw [Cut.at_polynomial i l m d,← mul_assoc,div_mul_cancel₀ _ w.ne']

/-- The plain static kernel gives the same answer at every degree.
This supplies the reference independent of any subtraction. -/
theorem plain (i : IntegrableOn g (Icc 0 1)) :
    IntegrableOn (fun v => kernel 1 v * g v) (Icc 0 1) ∧
    (∫ v in Icc (0 : ℝ) 1, kernel 1 v * g v) =
      ∫ r in Ioo (0 : ℝ) 1, (1-r) *
        ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / transfer r) :=
  integrate (n := 0) (by simp) (by simp) i (by simp)

/-- This folded integral is the chain contribution, including its
normalization in the anomaly. -/
theorem magnetic (S : Species) (α : ℝ) (n : ℕ) :
    α / π * (∫ v in Icc (0 : ℝ) 1, kernel 1 v * spectrum S α (n+1) v) =
      contribution S α (n+1) := by
  rw [(plain (spectral_int S α _)).2,chain_rule]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← chain_dispersion S α (Nat.succ_pos n) (transfer_pos hr)]
  rfl

variable {nodes : Finset ℝ}

private theorem sample_rows (d : p.natDegree ≤ nodes.card)
    (h : ∀ z ≤ 0, 0 < p.eval z)
    (zeros : ∀ u ∈ nodes, 0 ≤ u ∧ p.eval u = 0)
    (hv : 0 ≤ v) (hr : r ∈ Ioo (0 : ℝ) 1) :
    factor 1 v r - p.eval v * factor p v r =
      ∑ u ∈ nodes, factor 1 u r * (Lagrange.basis nodes id u).eval v := by
  let a := 1 / transfer r
  have ha : 0 < a := one_div_pos.mpr (transfer_pos hr)
  have hw := h (-a) (neg_nonpos.mpr ha.le)
  have root : (C (p.eval (-a)) - p).IsRoot (-a) := by simp [IsRoot]
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr root
  let l := C ((1-r)/p.eval (-a)) * q
  have deg : l.degree < nodes.card := by
    by_cases m : q = 0
    · simp [l,m]
    have b : (C (p.eval (-a)) - p).natDegree ≤ nodes.card :=
      (natDegree_sub_le ..).trans (max_le (by simp) d)
    rw [e,natDegree_mul (X_sub_C_ne_zero _) m,natDegree_X_sub_C] at b
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp (natDegree_C_mul_le _ q))
      (by exact_mod_cast (show q.natDegree < nodes.card by omega))
  have y (t : ℝ) (ht : 0 ≤ t) :
      l.eval t = factor 1 t r - p.eval t * factor p t r := by
    have w := congrArg (Polynomial.eval t) e
    simp only [eval_sub,eval_C,eval_mul,eval_X,sub_neg_eq_add] at w
    have pos := add_pos_of_nonneg_of_pos ht ha
    simp only [l,eval_mul,eval_C,factor,eval_one,div_one,neg_div]
    change (1-r) / p.eval (-a) * q.eval t =
      (1-r) / (t+a) - p.eval t * ((1-r) / (t+a) / p.eval (-a))
    field_simp
    linear_combination -(1-r) * w
  have eq : l = Lagrange.interpolate nodes id (fun u => factor 1 u r) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ a => a) deg ?_
    intro u hu
    obtain ⟨k,j⟩ := zeros u hu
    simpa only [id_eq,j,zero_mul,sub_zero] using y u k
  rw [← y v hv,eq]
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]

/-- The optimal folded kernel can be computed by sampling the original
one at the roots and subtracting its Lagrange interpolating polynomial.
This identity also holds for any candidate with the stated roots. -/
theorem interpolation (d : p.natDegree ≤ nodes.card) (h : ∀ z ≤ 0, 0 < p.eval z)
    (zeros : ∀ u ∈ nodes, 0 ≤ u ∧ p.eval u = 0)
    (hv : 0 ≤ v) :
    kernel p v = kernel 1 v - (Lagrange.interpolate nodes id (kernel 1)).eval v := by
  have t : ∀ z ≤ 0, 0 < (1 : ℝ[X]).eval z := by simp
  have j := factor_int t hv
  have w := (factor_int h hv).const_mul (p.eval v)
  have a : (∫ r in Ioo (0 : ℝ) 1, factor 1 v r - p.eval v * factor p v r) =
      (Lagrange.interpolate nodes id (kernel 1)).eval v := by
    have q := setIntegral_congr_fun (μ := volume) measurableSet_Ioo
      (fun r hr => sample_rows d h zeros hv hr)
    rw [q,integral_finsetSum _ (fun u hu =>
      (factor_int t (zeros u hu).1).mul_const ((Lagrange.basis nodes id u).eval v))]
    simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,kernel,
      eval_one,one_mul,integral_mul_const]
  rw [integral_sub j w,integral_const_mul] at a
  rw [← a,kernel,kernel,eval_one,one_mul]
  ring

end Static

end Zitter.BubbleChain
