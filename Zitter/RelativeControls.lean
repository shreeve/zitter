/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.NoRelativeClock

/-!
# Controls for the relative clock theorem

Recover the exact rest clock of the free opposite-momentum pair.
A real, spatially varying envelope can localize it and preserve the
relative rate, but it cannot provide a coupled charged solution.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
open Real

private theorem smooth_column (k : Spacetime) (u : Col) :
    ContDiff ℝ 2 (columnWave k 1 u) := by
  have h : ContDiff ℝ 2 (fun x : Spacetime => ∑ i, k i * x i) := by fun_prop
  have w : ContDiff ℝ 2 (fun x : Spacetime => (↑(∑ i, k i * x i) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h
  exact (((contDiff_const (c := -Complex.I / (↑(1:ℝ) : ℂ))).mul w).cexp).smul contDiff_const

theorem paired_smooth (m : ℝ) : ContDiff ℝ 2 (pairedWave m 1 0) :=
  (smooth_column _ _).add (smooth_column _ _)

private theorem paired_matrix (hm : 0 < m) :
    DiracMatrixA m 1 0 0 (pairedWave m 1 0) := by
  intro x
  obtain ⟨D,h,e⟩ := paired_solution hm one_ne_zero 0 x
  exact ⟨D,h,by rw [zero_smul, sub_zero, e]⟩

theorem paired_rest_current (m : ℝ) (x : Spacetime) :
    waveCurrent (pairedWave m 1 0 x) = (2:ℝ) • zitterVel (2*m) (x 0) := by
  have h (v : Spacetime) : lorentz (boost_mem_spin 0) v = v := by
    apply vec_injective
    rw [vec_lorentz, show boost 0 = 1 by simp [boost]]
    simp
  rw [paired_current_field, h, h]
  simp [mdot, basis]

private theorem paired_spatial (m : ℝ) (i : Fin 3) (x : Spacetime) :
    firstD (pairedWave m 1 0) i.succ x = 0 := by
  have e (r : ℝ) : pairedWave m 1 0 (x + r • basis i.succ) = pairedWave m 1 0 x := by
    simp [pairedWave, columnWave, Fin.sum_univ_succ, basis]
  apply (first_line ((paired_smooth m).differentiable (by decide)) x i.succ).unique
  simp_rw [e]
  exact hasDerivAt_const _ _

/-- The actual free Dirac pair realizes the exact kinetic rates
±m. Its density is constant in space. -/
theorem paired_rest_clock (hm : 0 < m) :
    DiracMatrixA m 1 0 0 (pairedWave m 1 0) ∧
    (∀ x, kineticColumn 0 0 (pairedWave m 1 0) 0 x =
      m • β₀.mulVec (pairedWave m 1 0 x)) ∧
    (∀ t, ¬ Integrable (fun y => waveCurrent (pairedWave m 1 0 (slice t y)) 0)) := by
  refine ⟨paired_matrix hm, fun x => ?_, fun t hi => ?_⟩
  · have v := spatialAction_time (paired_matrix hm)
      ((paired_smooth m).differentiable (by decide)) x
    have z : spatialAction 0 0 (pairedWave m 1 0) x = 0 := by
      simp [spatialAction, kineticColumn, paired_spatial]
    exact sub_eq_zero.mp (v.symm.trans z)
  simp only [paired_rest_current, Pi.smul_apply, zitterVel, Matrix.cons_val_zero, smul_eq_mul,
    mul_one, integrable_const_iff] at hi
  have := hi.resolve_left (by norm_num)
  have e := measure_lt_top (volume : Measure Space) univ
  simp [Space, volume_pi] at e

private theorem normalized_envelope :
    ∃ f : Spacetime → ℝ, ContDiff ℝ 2 f ∧ (∀ z, firstD f 0 z = 0) ∧
      (∀ t, ∫ y, 2 * f (slice t y) ^ 2 = 1) := by
  let b : ContDiffBump (0:Space) := ⟨1,2,one_pos,one_lt_two⟩
  let R := ∫ y : Space, b y ^ 2
  have h : 0 < R := by
    have n : ∀ y, 0 ≤ b y ^ 2 := fun y => sq_nonneg _
    have i : Integrable (fun y => b y ^ 2) :=
      (b.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa only [sq] using (b.hasCompactSupport.mul_right (f' := (b : Space → ℝ))))
    refine (integral_nonneg n).lt_of_ne fun h => ?_
    have e := (integral_eq_zero_iff_of_nonneg n i).mp h.symm
    have z := congrFun (Measure.eq_of_ae_eq e (b.continuous.pow 2) continuous_zero) 0
    have one : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
    simp [one] at z
  let r := √(1/(2*R))
  let F (x : Spacetime) : Space := fun i => x i.succ
  let f x := r * b (F x)
  have hd : ContDiff ℝ 2 F := contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) i.succ
  have c : ContDiff ℝ 2 f := contDiff_const.mul (b.contDiff.comp hd)
  refine ⟨f,c,fun z => ?_, fun t => ?_⟩
  · have w (s : ℝ) : f (z + s • basis 0) = f z := by
      have e : F (z + s • basis 0) = F z := by funext i; simp [F,basis]
      unfold f
      rw [e]
    apply (first_line (c.differentiable (by decide)) z 0).unique
    simp_rw [w]
    exact hasDerivAt_const _ _
  have k (z : Space) : F (slice t z) = z := by funext i; fin_cases i <;> rfl
  simp only [f, k, mul_pow, integral_const_mul]
  change 2 * (r^2 * R) = 1
  rw [show r^2 = 1 / (2 * R) by exact Real.sq_sqrt (by positivity)]
  field_simp

/-- A smooth unit-charge trial wave keeps the exact relative
clock even with an arbitrary scalar potential. Coupled dynamics
with any nonzero charge parameter rule out that trial. -/
theorem normalized_clock_trial (hm : 0 < m) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ q a x, ∃ c : ℝ, kineticColumn q a ψ 0 x =
        c • ψ x + m • β₀.mulVec (ψ x)) ∧
      (∀ q a, q ≠ 0 → ContDiff ℝ 2 a → MaxwellSource q a ψ → ¬ DiracMatrixA m 1 q a ψ) := by
  obtain ⟨f,hf,h0,hn⟩ := normalized_envelope
  let φ := pairedWave m 1 0
  let ψ (z) := f z • φ z
  have hφ := paired_smooth m
  have hψ : ContDiff ℝ 2 ψ := hf.smul hφ
  have charge (t) : chargeAt ψ t = 1 := by
    rw [← profile_charge, ← hn t]
    apply integral_congr_ae
    filter_upwards with y
    simp [profile, ψ, φ, current_smul, paired_rest_current, zitterVel, mul_comm]
  have clock (q a x) : ∃ c : ℝ, kineticColumn q a ψ 0 x =
      c • ψ x + m • β₀.mulVec (ψ x) := by
    have d : firstD ψ 0 x = f x • firstD φ 0 x := by
      have w := ((hf.differentiable (by decide) x).hasFDerivAt.smul
        (hφ.differentiable (by decide) x).hasFDerivAt)
      have e := h0 x
      unfold firstD at e ⊢
      unfold ψ φ
      erw [w.fderiv]
      simp [e]
    have v := (paired_rest_clock hm).2.1 x
    simp only [kineticColumn, zero_mul, zero_smul, sub_zero] at v
    refine ⟨-(q * η 0 * a x 0), ?_⟩
    rw [kineticColumn, d, smul_comm Complex.I, show Complex.I • firstD φ 0 x = _ from v,
      show ψ x = f x • φ x by rfl, Matrix.mulVec_smul]
    unfold φ
    module
  refine ⟨ψ,hψ,charge,clock,?_⟩
  intro q a hq ha src eq
  exact no_relative_clock eq src ha hψ hq hm.ne' one_pos (left_mem_Icc.mpr zero_le_one)
    ((charge 0).trans_ne one_ne_zero) (fun z _ => clock q a z)

end Zitter.SelfField
