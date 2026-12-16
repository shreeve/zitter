/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleTensor
import Zitter.PairLogarithm

/-!
# Zero-momentum charge subtraction from a regulated tensor

Read the scalar coefficient at nonzero transverse momentum, then take
its low-momentum limit. The physical normalization subtracts this value.
Removing the auxiliary masses leaves the spacelike polarization, whose
spectral representation was independently proved from the pair density.
-/

noncomputable section
namespace Zitter.Polarization
open Vertex Set MeasureTheory Real Filter Topology MassScale ElectronLoop
open scoped RealInnerProductSpace

variable {C : Fin 4 → SpinMatrix 4} {m d U t : ℝ}

private def axis (i : Fin 4) (r : ℝ) : FourSpace := EuclideanSpace.single i r

/-- Read the coefficient of the transverse tensor with q = √t e₁ and
both polarizations equal to e₀. Only used for t>0. -/
def scalar (G : Fin 4 → SpinMatrix 4) (d U α t : ℝ) :=
  tensor G d U α (axis 0 1) (axis 0 1) (axis 1 (√t)) / t

/-- Charge normalization is the zero-transfer subtraction. -/
def reference (G : Fin 4 → SpinMatrix 4) (d U α : ℝ) :=
  limUnder (𝓝[>] 0) (scalar G d U α)

def renormalized (G : Fin 4 → SpinMatrix 4) (d U α : ℝ) (a b q : FourSpace) :=
  tensor G d U α a b q - transverse a b q * reference G d U α

theorem scalar_eq (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (α : ℝ) (ht : 0 < t) :
    scalar (gammaOf C) d U α t = α/(3*π) * twice (fun D => log D + vpLog (t/D)) d U := by
  have e : ‖axis 1 (√t)‖^2 = t := by
    rw [← real_inner_self_eq_norm_sq]
    simp [axis, sq_sqrt ht.le]
  have r : transverse (axis 0 1) (axis 0 1) (axis 1 (√t)) = t := by
    rw [transverse, e]
    simp [axis, EuclideanSpace.inner_single_left]
  rw [scalar, bubble_tensor h hm hd hU, r, e, mul_div_cancel_left₀ _ ht.ne']

private theorem log_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ f i) :
    Tendsto (fun i => vpLog (f i)) l (𝓝 0) := by
  have t := (vp_log_cont 0 (mem_Ici.mpr le_rfl)).tendsto
  rw [vp_at_zero.1] at t
  exact t.comp (tendsto_nhdsWithin_iff.mpr ⟨hf,hn⟩)

theorem reference_limit (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U) (α : ℝ) :
    Tendsto (scalar (gammaOf C) d U α) (𝓝[>] 0) (𝓝 (α/(3*π)*twice log d U)) := by
  have t (D : ℝ) (p : 0 < D) :
      Tendsto (fun x => log D + vpLog (x/D)) (𝓝[>] (0 : ℝ)) (𝓝 (log D)) := by
    have a : Tendsto (fun x : ℝ => x/D) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id (x := (0 : ℝ))) (s := Ioi 0)).div_const D
    have b : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 ≤ x/D := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_nonneg (show 0 < x from hx).le p.le
    simpa only [add_zero] using (log_zero a b).const_add (log D)
  have j := (((t d hd).sub ((t (d+U) (by positivity)).const_mul 2)).add
    (t (d+2*U) (by positivity))).const_mul (α/(3*π))
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (scalar_eq h hm hd hU α hx).symm

theorem charge_subtraction (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (α : ℝ) (a b q : FourSpace) :
    renormalized (gammaOf C) d U α a b q =
      transverse a b q * (α/(3*π) * twice (fun D => vpLog (‖q‖^2/D)) d U) := by
  rw [renormalized, reference, bubble_tensor h hm hd hU, (reference_limit h hm hd hU α).limUnder_eq]
  unfold twice
  ring

private theorem decoupling (hd : 0 < d) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    Tendsto (fun U : ℝ => vpLog (x/(d+c*U))) atTop (𝓝 0) := by
  apply log_zero
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ d
      (tendsto_id.const_mul_atTop hc))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  positivity

/-- The fully renormalized spacelike tensor from the Euclidean electron
propagators and the low-energy definition of charge. -/
theorem polarization_limit (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d)
    (α : ℝ) (a b q : FourSpace) :
    Tendsto (fun U => renormalized (gammaOf C) d U α a b q) atTop
      (𝓝 (transverse a b q * (α/(3*π) * vpLog (‖q‖^2/d)))) := by
  have t := decoupling hd one_pos (sq_nonneg ‖q‖)
  simp only [one_mul] at t
  have e := (((tendsto_const_nhds (x := vpLog (‖q‖^2/d))).sub
    (t.const_mul 2)).add (decoupling hd zero_lt_two (sq_nonneg ‖q‖))).const_mul (α/(3*π))
  rw [mul_zero, sub_zero, add_zero] at e
  apply (e.const_mul (transverse a b q)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  exact (charge_subtraction h hm hd hU α a b q).symm

/-- The physical screening coefficient at finite t after subtracting
the zero-transfer value, with a finite regulator mass spacing. -/
def screening (G : Fin 4 → SpinMatrix 4) (d U α t : ℝ) :=
  scalar G d U α t - reference G d U α

theorem screening_eq (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (α : ℝ) (ht : 0 < t) :
    screening (gammaOf C) d U α t = α/(3*π) * twice (fun D => vpLog (t/D)) d U := by
  rw [screening, reference, scalar_eq h hm hd hU α ht, (reference_limit h hm hd hU α).limUnder_eq]
  unfold twice
  ring

/-- The logarithm is obtained before using the dispersion relation. -/
theorem screening_limit (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d)
    (α : ℝ) (ht : 0 < t) :
    Tendsto (fun U => screening (gammaOf C) d U α t) atTop (𝓝 (α/(3*π)*vpLog (t/d))) := by
  have u := decoupling hd one_pos ht.le
  simp only [one_mul] at u
  have e := (((tendsto_const_nhds (x := vpLog (t/d))).sub
    (u.const_mul 2)).add (decoupling hd zero_lt_two ht.le)).const_mul (α/(3*π))
  rw [mul_zero, sub_zero, add_zero] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  exact (screening_eq h hm hd hU α ht).symm

/-- The once-subtracted dispersion identity for the lepton loop. The
right side uses the independent phase-space derivative and spin trace. -/
theorem cut_representation (h : Relativistic C m) (hm : 0 < m)
    (α : ℝ) (ht : 0 < t) :
    Tendsto (fun U => screening (gammaOf C) (m^2) U α t) atTop
      (𝓝 (∫ z : ℝ in Ioo 0 1, densityWeight (gammaOf C) m α z *
        (t / (t + pairRatio z*m^2)))) := by
  have e : (∫ z : ℝ in Ioo 0 1, densityWeight (gammaOf C) m α z *
      (t / (t + pairRatio z*m^2))) = α/(3*π)*vpLog (t/m^2) := by
    rw [← polarization_dispersion (by positivity), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    dsimp only
    rw [density_weight h hm hz, pair_weight h hm hz, response, spectral, pairRatio]
    have p := speed_gap hz
    field_simp
    ring
  rw [e]
  exact screening_limit h hm.ne' (sq_pos_of_pos hm) α ht

/-- A nonzero spacelike response for every positive charge and transfer. -/
theorem screening_positive {α : ℝ} (hα : 0 < α) (hd : 0 < d) (ht : 0 < t) :
    0 < α/(3*π)*vpLog (t/d) := by
  rw [← polarization_dispersion (by positivity)]
  apply mul_pos (by positivity)
  have c := response_cont (show 0 ≤ t/d by positivity)
  have w (z : ℝ) (hz : z ∈ Ioo 0 1) : 0 < response (t/d) z := by
    have p := speed_gap hz
    have a : 0 < 3-z^2 := by linarith
    have b := hz.1
    unfold response
    positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ _).mpr
  · have e : Ioo (0 : ℝ) 1 ⊆ Function.support (response (t/d)) :=
      fun z hz => (w z hz).ne'
    simp [inter_eq_self_of_subset_right e]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (w z hz).le
  · exact (c.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

end Zitter.Polarization
