/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleFubini

/-!
# The full regulated polarization tensor

The limit of the finite-ball result has only the transverse bilinear
form. The scalar multiplier and the normalization follow from averaging
the logarithms against the Feynman parameter.
-/

noncomputable section
namespace Zitter.Polarization
open Vertex Set MeasureTheory Metric Real Filter Topology MassScale
open scoped RealInnerProductSpace

variable {C : Fin 4 → SpinMatrix 4} {m d U v : ℝ}

private theorem cut (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : 0 ≤ R) :
    (∫ l in ball (0 : FourSpace) R, centered (gammaOf C) d U a b q v l) =
      twice (surface R) (shiftMass d q v) U * ⟪a,b⟫ -
        8 * vpPair v * transverse a b q * twice (logBlock R) (shiftMass d q v) U := by
  let f := fun D => parameter (gammaOf C) D a b q v
  have i (D : ℝ) (hD : 0 < D) : IntegrableOn (f D) (ball 0 R) :=
    ((parameter_cont h hm hD a b q hv).continuousOn.integrableOn_compact
      (isCompact_closedBall _ R)).mono_set ball_subset_closedBall
  have p := i d hd
  have r := i (d+U) (by positivity)
  have s := i (d+2*U) (by positivity)
  change (∫ l in ball (0 : FourSpace) R, f d l - 2*f (d+U) l + f (d+2*U) l) = _
  rw [integral_add (f := fun l => f d l - 2*f (d+U) l) (Integrable.sub p (r.const_mul 2)) s,
    integral_sub p (r.const_mul 2), integral_const_mul]
  unfold f twice
  rw [finite_bubble h hm hd a b q hv hR,
    finite_bubble h hm (show 0 < d+U by positivity) a b q hv hR,
    finite_bubble h hm (show 0 < d+2*U by positivity) a b q hv hR]
  unfold shiftMass
  ring_nf

private theorem centered_value (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ l, centered (gammaOf C) d U a b q v l) =
      8*π^2/6 * transverse a b q * (6 * vpPair v * twice log (shiftMass d q v) U) := by
  have t := (aecover_ball (x := (0 : FourSpace)) (tendsto_id : Tendsto id atTop atTop))
    |>.integral_tendsto_of_countably_generated (centered_int h hm hd hU a b q hv)
  have e := shift_pos hd q hv
  have s := ((double_surface e hU).mul_const ⟪a,b⟫).sub
    ((double_log e hU).const_mul (8*vpPair v*transverse a b q))
  rw [show 8*π^2/6 * transverse a b q * (6 * vpPair v * twice log (shiftMass d q v) U) =
      0 * ⟪a,b⟫ - 8*vpPair v*transverse a b q * (-π^2 * twice log (shiftMass d q v) U) by ring]
  apply tendsto_nhds_unique t
  apply s.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (cut h hm hd hU a b q hv hR).symm

private def weightedLog (d : ℝ) (q : FourSpace) (v : ℝ) :=
  6 * vpPair v * log (shiftMass d q v)

private theorem log_int (hd : 0 < d) (q : FourSpace) :
    IntegrableOn (weightedLog d q) (Ioo 0 1) ∧
    (∫ v : ℝ in Ioo 0 1, weightedLog d q v) = log d + vpLog (‖q‖^2/d) := by
  have b : Continuous (fun v => 6 * vpPair v) := by fun_prop
  have c : Continuous (shiftMass d q) := by unfold shiftMass; fun_prop
  have e : ContinuousOn (weightedLog d q) (Icc 0 1) :=
    b.continuousOn.mul (c.continuousOn.log (fun _ hv => (shift_pos hd q hv).ne'))
  refine ⟨(e.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self, ?_⟩
  have j := (b.intervalIntegrable 0 1 (μ := volume)).mul_const (log d)
  have i := (vp_integrable (show 0 ≤ ‖q‖^2/d by positivity)).1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have u : (∫ v in (0 : ℝ)..1, 6 * vpPair v * log d) = log d := by
    rw [intervalIntegral.integral_mul_const, vp_normalization, one_mul]
  refine Eq.trans ?_ (congrArg (fun a => a + vpLog (‖q‖^2/d)) u)
  rw [vpLog, ← intervalIntegral.integral_add j i]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro v hv
  have a := (vpPair_range (Ioo_subset_Icc_self hv)).1
  have h : shiftMass d q v = d * (1 + ‖q‖^2/d * vpPair v) := by
    unfold shiftMass
    field_simp
  rw [weightedLog, h, log_mul hd.ne' (by positivity), mul_add]

private theorem log_value (hd : 0 < d) (hU : 0 ≤ U) (q : FourSpace) :
    (∫ v : ℝ in Ioo 0 1, 6 * vpPair v * twice log (shiftMass d q v) U) =
      twice (fun D => log D + vpLog (‖q‖^2/D)) d U := by
  obtain ⟨i,x⟩ := log_int hd q
  obtain ⟨j,y⟩ := log_int (show 0 < d+U by positivity) q
  obtain ⟨k,z⟩ := log_int (show 0 < d+2*U by positivity) q
  have e (v : ℝ) : 6 * vpPair v * twice log (shiftMass d q v) U =
      weightedLog d q v - 2*weightedLog (d+U) q v + weightedLog (d+2*U) q v := by
    unfold twice weightedLog shiftMass
    rw [add_right_comm d _ U, add_right_comm d (vpPair v * ‖q‖^2) (2*U)]
    ring
  simp_rw [e]
  rw [integral_add (f := fun v => weightedLog d q v - 2*weightedLog (d+U) q v)
    (Integrable.sub i (j.const_mul 2)) k, integral_sub i (j.const_mul 2), integral_const_mul,
    x, y, z, twice]

/-- The Euclidean electron polarization bilinear form, in the screening
sign convention. The input normalization is e²/(2π)⁴. -/
def tensor (G : Fin 4 → SpinMatrix 4) (d U α : ℝ) (a b q : FourSpace) :=
  (4*π*α)/(2*π)^4 * ∫ l, regulatedBubble G d U a b q l

/-- All directions and transfers, before the charge subtraction. -/
theorem bubble_tensor (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (α : ℝ) (a b q : FourSpace) :
    tensor (gammaOf C) d U α a b q = transverse a b q *
      (α/(3*π) * twice (fun D => log D + vpLog (‖q‖^2/D)) d U) := by
  rw [tensor, (bubble_fubini h hm hd hU a b q).2, ← log_value hd hU q]
  have e := setIntegral_congr_fun (μ := volume) measurableSet_Ioo
    (fun v hv => centered_value h hm hd hU a b q (Ioo_subset_Icc_self hv))
  rw [e, integral_const_mul]
  have := pi_pos
  field_simp
  ring

/-- The two Ward contractions vanish separately even before charge
normalization. No transverse ansatz was used in the tensor definition. -/
theorem bubble_ward (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (α : ℝ) (a q : FourSpace) :
    tensor (gammaOf C) d U α q a q = 0 ∧ tensor (gammaOf C) d U α a q q = 0 := by
  simp only [bubble_tensor h hm hd hU, transverse, real_inner_self_eq_norm_sq,
    real_inner_comm q a, mul_comm (‖q‖^2), sub_self, zero_mul, and_self]

end Zitter.Polarization
