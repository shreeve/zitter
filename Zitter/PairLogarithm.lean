/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronDispersion
import Zitter.PairDensity

/-!
# The complex logarithm of the subtracted vacuum polarization

Start with the same Feynman-parameter logarithm at spacelike and
timelike transfer. Approach the negative real axis from below in the
argument of the logarithm. The branch and the sign are essential.
-/

noncomputable section
namespace Zitter.ElectronLoop
open MeasureTheory Real Set Filter Topology MassScale

variable {s ε x : ℝ}

private def argument (s ε v : ℝ) : ℂ :=
  ((1 - s * vpPair v : ℝ) : ℂ) - ε*Complex.I

/-- Unnormalized subtracted one-loop polarization. The dimensionless
variable s is the timelike invariant in units of the pair mass squared
per particle. For spacelike transfer s = -x. -/
def polarization (s ε : ℝ) : ℂ :=
  ∫ v : ℝ in Ioo 0 1, ((6*vpPair v : ℝ) : ℂ) * Complex.log (argument s ε v)

/-- The very same logarithm gives the dispersive response on the spacelike axis. -/
theorem spacelike_log (hx : 0 ≤ x) :
    polarization (-x) 0 = ((∫ z : ℝ in Ioo 0 1, response x z : ℝ) : ℂ) := by
  rw [polarization, polarization_dispersion hx, vpLog, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have a := (vpPair_range (Ioo_subset_Icc_self hv)).1
  dsimp only [argument]
  rw [Complex.ofReal_zero, zero_mul, sub_zero, neg_mul, sub_neg_eq_add,
    Complex.ofReal_mul (6*vpPair v), Complex.ofReal_log (by positivity)]

private theorem im_integral (s : ℝ) (hε : 0 < ε) :
    (polarization s ε).im =
      ∫ v : ℝ in Ioo 0 1, 6*vpPair v * Complex.arg (argument s ε v) := by
  have c : Continuous (fun v => Complex.log (argument s ε v)) := by
    apply Continuous.clog (by unfold argument vpPair; fun_prop)
    intro v
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa [argument] using hε.ne'
  have d : Continuous (fun v => ((6*vpPair v : ℝ) : ℂ) * Complex.log (argument s ε v)) :=
    Continuous.mul (by unfold vpPair; fun_prop) c
  have i := (d.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).mono_set Ioo_subset_Icc_self
  refine Eq.trans (Complex.imCLM.integral_comp_comm i).symm ?_
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change (((6*vpPair v : ℝ) : ℂ) * Complex.log (argument s ε v)).im = _
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, Complex.log_im]

private theorem edge {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ => Complex.arg (y - ε*Complex.I))
      (𝓝[>] 0) (𝓝 (if y < 0 then -π else 0)) := by
  have p : Tendsto (fun ε : ℝ => (y : ℂ) - ε*Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
    simpa using ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const Complex.I
      |>.const_sub (y : ℂ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  split
  next h =>
    refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := (y : ℂ)) h (Complex.ofReal_im _)).comp (tendsto_nhdsWithin_iff.mpr ⟨p,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using (show 0 < ε from hε)
  next h =>
    have a : 0 < y := (le_of_not_gt h).lt_of_ne (Ne.symm hy)
    have t := (Complex.continuousAt_arg (x := (y : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl a))).tendsto.comp p
    rwa [Complex.arg_ofReal_of_nonneg a.le] at t

private theorem edge_integral (s : ℝ) (h : ∀ᵐ v : ℝ ∂volume.restrict (Ioo 0 1),
    1 - s * vpPair v ≠ 0) :
    Tendsto (fun ε => (polarization s ε).im) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ioo 0 1, 6*vpPair v * (if 1 - s * vpPair v < 0 then -π else 0))) := by
  let f := fun ε v => 6*vpPair v * Complex.arg (argument s ε v)
  have a : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (f ε) (volume.restrict (Ioo 0 1)) := by
    apply Eventually.of_forall
    intro ε
    have g : Measurable (fun v => 6 * vpPair v) := by unfold vpPair; fun_prop
    exact (g.mul (Complex.measurable_arg.comp
      (show Measurable (argument s ε) by unfold argument vpPair; fun_prop))).aestronglyMeasurable
  have b : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ v : ℝ ∂volume.restrict (Ioo 0 1), ‖f ε v‖ ≤ 6*π := by
    apply Eventually.of_forall
    intro ε
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    obtain ⟨l,r⟩ := vpPair_range (Ioo_subset_Icc_self hv)
    rw [show f ε v = _ from rfl, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 6*vpPair v),
      Real.norm_eq_abs]
    exact mul_le_mul (by linarith) (Complex.abs_arg_le_pi _) (abs_nonneg _) (by norm_num)
  apply Tendsto.congr' (f₁ := fun ε => ∫ v in Ioo (0 : ℝ) 1, f ε v)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (im_integral s hε).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 6*π) a b
    (integrableOn_const (by simp)) ?_
  filter_upwards [h] with v hv
  exact (edge hv).const_mul _

private theorem ae_except (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
  rw [ae_iff]
  simp

private theorem roots {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) (v : ℝ) :
    1 - pairRatio z * vpPair v = (2*v-(1-z)) * (2*v-(1+z)) / (1-z^2) := by
  have a : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  unfold pairRatio vpPair
  field_simp
  ring

private theorem jump {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    (∫ v : ℝ in Ioo 0 1, 6*vpPair v * (if 1 - pairRatio z * vpPair v < 0 then -π else 0)) =
      -π * (z*(3-z^2)/2) := by
  let a := (1-z)/2
  let b := (1+z)/2
  have z0 := hz.1
  have z1 := hz.2
  have e : a ≤ b := by unfold a b; linarith
  have f : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by unfold a; linarith)
    (by unfold b; linarith)
  have d (v : ℝ) : 1 - pairRatio z * vpPair v < 0 ↔ v ∈ Ioo a b := by
    rw [roots hz, div_lt_iff₀ (by nlinarith), zero_mul, mul_neg_iff, mem_Ioo]
    unfold a b
    constructor
    · rintro (⟨p,q⟩|⟨p,q⟩) <;> constructor <;> linarith
    · rintro ⟨p,q⟩
      exact Or.inl ⟨by linarith,by linarith⟩
  have r (v : ℝ) : 6*vpPair v * (if 1 - pairRatio z * vpPair v < 0 then -π else 0) =
      (Ioo a b).indicator (fun u => 6*vpPair u*(-π)) v := by
    by_cases h : v ∈ Ioo a b <;> simp [d, h, indicator]
  have der (v : ℝ) (_ : v ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => 3*t^2-2*t^3) (6*vpPair v) v := by
    apply (((hasDerivAt_id' v).fun_pow 2).const_mul 3 |>.sub
      (((hasDerivAt_id' v).fun_pow 3).const_mul 2)).congr_deriv
    norm_num [vpPair]
    ring
  have c : Continuous (fun v => 6 * vpPair v) := by unfold vpPair; fun_prop
  simp_rw [r]
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right f,
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le e,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der (c.intervalIntegrable _ _)]
  unfold a b
  ring

/-- Across the timelike cut, the negative portion of the logarithm's
argument has endpoints (1±z)/2. At threshold z=0 the limit vanishes. -/
theorem logarithm_cut {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun ε => (polarization (pairRatio z) ε).im) (𝓝[>] 0)
      (𝓝 (-π * (z*(3-z^2)/2))) := by
  rw [← jump hz]
  apply edge_integral
  filter_upwards [ae_restrict_of_ae (ae_except ((1-z)/2)),
    ae_restrict_of_ae (ae_except ((1+z)/2))] with v h₁ h₂
  rw [roots hz]
  exact div_ne_zero (mul_ne_zero (by intro t; apply h₁; linarith)
    (by intro t; apply h₂; linarith)) (by nlinarith [hz.1,hz.2])

/-- Below threshold the absorptive part is zero, including spacelike s. -/
theorem logarithm_closed (hs : s < 4) :
    Tendsto (fun ε => (polarization s ε).im) (𝓝[>] 0) (𝓝 0) := by
  have pos (v : ℝ) (hv : v ∈ Ioo 0 1) : 0 < 1 - s * vpPair v := by
    have t : 0 < vpPair v := mul_pos hv.1 (sub_pos.mpr hv.2)
    have a : vpPair v ≤ 1/4 := by unfold vpPair; nlinarith [sq_nonneg (v-1/2)]
    linarith [mul_lt_mul_of_pos_right hs t]
  have h : (∫ v : ℝ in Ioo 0 1, 6*vpPair v * (if 1 - s * vpPair v < 0 then -π else 0)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    simp [(pos v hv).not_gt]
  suffices a : ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), 1 - s * vpPair v ≠ 0 by
    simpa only [h] using edge_integral s a
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact (pos v hv).ne'

/-- The timelike logarithm and the independently computed spin-weighted
two-particle density give the same polarization cut with this convention. -/
theorem optical_check {C : Fin 4 → SpinMatrix 4} {m z : ℝ}
    (h : Relativistic C m) (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    Tendsto (fun ε => -α/(3*π^2) * (polarization (pairRatio z) ε).im) (𝓝[>] 0)
      (𝓝 (density (gammaOf C) m α (pairEnergy m z))) := by
  rw [density_cut h hm hz, pair_cut h hm hz]
  have e : -α/(3*π^2) * (-π * (z*(3-z^2)/2)) = α/(3*π)*z*(3-z^2)/2 := by
    have := pi_pos
    field_simp
  rw [← e]
  exact (logarithm_cut (Ioo_subset_Ico_self hz)).const_mul _
end Zitter.ElectronLoop
