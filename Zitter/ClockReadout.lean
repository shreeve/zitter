/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.NoRelativeClock

/-!
# A test with local density matrix entries

A shared phase disappears from every entry ψᵢ conj(ψⱼ), even
when the phase depends on space-time. The relative clock law
therefore admits a test with no potential or gauge choice in it.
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
private abbrev plus := CorrelationCircle.P
private abbrev minus : M := 1 - CorrelationCircle.P

/-- A matrix entry of the local, unnormalized density operator. -/
def coherence (u : Col) (i j : Fin 4) : ℂ := u i * star (u j)

/-- The corresponding entry of the commutator with the mass matrix. -/
def clockArm (u : Col) (i j : Fin 4) : ℂ :=
  β₀.mulVec u i * star (u j) - u i * star (β₀.mulVec u j)

/-- i times the time derivative of that matrix entry. -/
def clockSignal (ψ : Spinor) (x : Spacetime) (i j : Fin 4) : ℂ :=
  Complex.I * firstD (fun z => coherence (ψ z) i j) 0 x

theorem coherence_examples :
    coherence ![1,0,0,0] 0 3 = 0 ∧ coherence ![1,0,0,1] 0 3 = 1 ∧
    clockArm ![1,0,0,0] 0 3 = 0 ∧ clockArm ![1,0,0,1] 0 3 = 2 := by
  norm_num [coherence, clockArm, β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]

theorem coherence_phase (u : Col) (r : ℂ) (h : r * star r = 1) (i j : Fin 4) :
    coherence (r • u) i j = coherence u i j ∧ clockArm (r • u) i j = clockArm u i j := by
  simp only [coherence, clockArm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, star_mul]
  constructor
  · linear_combination u i * star (u j) * h
  · linear_combination (β₀.mulVec u i * star (u j) - u i * star (β₀.mulVec u j)) * h

theorem clockSignal_phase {r : Spacetime → ℂ} (h : ∀ x, r x * star (r x) = 1)
    (ψ : Spinor) (x : Spacetime) (i j : Fin 4) :
    clockSignal (fun z => r z • ψ z) x i j = clockSignal ψ x i j := by
  simp only [clockSignal, fun z => (coherence_phase (ψ z) (r z) (h z) i j).1]

private theorem coherence_derivative (hψ : ContDiff ℝ 1 ψ) (x : Spacetime) (i j : Fin 4) :
    firstD (fun z => coherence (ψ z) i j) 0 x =
      firstD ψ 0 x i * star (ψ x j) + ψ x i * star (firstD ψ 0 x j) := by
  have c : ContDiff ℝ 1 (fun z => coherence (ψ z) i j) :=
    (contDiff_pi.mp hψ i).mul (Complex.conjCLE.contDiff.comp (contDiff_pi.mp hψ j))
  have u := hasDerivAt_pi.mp (first_line (hψ.differentiable one_ne_zero) x 0)
  have h := (u i).mul (u j).star
  simp only [zero_smul, add_zero] at h
  exact (first_line (c.differentiable one_ne_zero) x 0).unique h

private theorem real_multiple {u v : Col} (hu : u ≠ 0) :
    (∀ i j, v i * star (u j) - u i * star (v j) = 0) ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hu
    change u k ≠ 0 at hk
    let b := star (v k) / star (u k)
    have e (i) : v i = b * u i := by
      unfold b
      apply mul_right_cancel₀ (star_ne_zero.mpr hk)
      rw [mul_right_comm (star (v k) / star (u k)), div_mul_cancel₀ _ (star_ne_zero.mpr hk)]
      linear_combination h i k
    have eb : star b = b := by
      apply mul_right_cancel₀ (star_ne_zero.mpr hk)
      conv_lhs => rw [← star_mul', ← e]
      rw [show b * star (u k) = star (v k) from div_mul_cancel₀ _ (star_ne_zero.mpr hk)]
    have re : (↑b.re : ℂ) = b := by
      apply Complex.ext
      · rfl
      have z := congrArg Complex.im eb
      simp only [Complex.star_def, Complex.conj_im] at z
      simp only [Complex.ofReal_im]
      linarith
    refine ⟨b.re, ?_⟩
    funext i
    rw [e, Pi.smul_apply, Complex.real_smul, re]
  rintro ⟨r,rfl⟩ i j
  simp [Complex.real_smul]
  ring

private theorem coherence_residual (hψ : ContDiff ℝ 1 ψ) (q d : ℝ) (a : Pot)
    (x : Spacetime) (i j : Fin 4) :
    let v := kineticColumn q a ψ 0 x - d • β₀.mulVec (ψ x)
    v i * star (ψ x j) - ψ x i * star (v j) =
      clockSignal ψ x i j - d • clockArm (ψ x) i j := by
  simp only [kineticColumn, Pi.sub_apply, Pi.smul_apply, clockSignal, clockArm,
    coherence_derivative hψ, Complex.real_smul, smul_eq_mul, star_sub, star_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The rate law at a nonzero column is equivalent to a condition
on the local density matrix alone. Neither the charge nor the
potential occurs on the observable side. -/
theorem clock_readout_iff (hψ : ContDiff ℝ 1 ψ) (hu : ψ x ≠ 0) (q d : ℝ) (a : Pot) :
    (∀ i j, clockSignal ψ x i j = d • clockArm (ψ x) i j) ↔
    ∃ c : ℝ, kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x) := by
  let v := kineticColumn q a ψ 0 x - d • β₀.mulVec (ψ x)
  have e := real_multiple (v := v) hu
  simp only [v, coherence_residual hψ q d a, sub_eq_iff_eq_add, zero_add] at e
  exact e

private theorem node_velocity (hψ : ContDiff ℝ 1 ψ)
    (sig : ∀ z : Spacetime, z 0 ∈ Ioo 0 P → ∀ i j, clockSignal ψ z i j =
      d • clockArm (ψ z) i j)
    (ht : t ∈ Ioo 0 P) (zero : ψ (slice t y) = 0) : firstD ψ 0 (slice t y) = 0 := by
  let n s := waveCurrent (ψ (slice s y)) 0
  have h (s) (hs : s ∈ Ioo 0 P) : HasDerivAt n 0 s := by
    have v := slice_time (((smooth_current 0).comp hψ).differentiable one_ne_zero) s y
    simp only [Function.comp_def] at v
    by_cases a : ψ (slice s y) = 0
    · rw [current_derivative hψ, a] at v
      simp only [columnPair, star_zero, zero_dotProduct, Complex.zero_re, mul_zero] at v
      exact v
    obtain ⟨k,p⟩ := (clock_readout_iff hψ a 0 d 0).mp (sig _ hs)
    rw [rate_density hψ p] at v
    exact v
  have e : (fun s => ψ (slice s y)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    apply density_zero
    exact (interval_static h hs ht).trans (by simp [n,zero,waveCurrent])
  exact (slice_time (hψ.differentiable one_ne_zero) t y).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

/-- A density-matrix clock on the slab actually implies the kinetic
clock there, including at zeros of the wave. -/
theorem clock_readout_rates (hψ : ContDiff ℝ 1 ψ)
    (sig : ∀ z : Spacetime, z 0 ∈ Ioo 0 P → ∀ i j, clockSignal ψ z i j =
      d • clockArm (ψ z) i j)
    (q : ℝ) (a : Pot) (x : Spacetime) (hx : x 0 ∈ Ioo 0 P) :
    ∃ c : ℝ, kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x) := by
  by_cases h : ψ x = 0
  · have e : firstD ψ 0 x = 0 := by
      have v := node_velocity (y := fun i => x i.succ) hψ sig hx
      rw [slice_space] at v
      exact v h
    exact ⟨0, by simp [kineticColumn,h,e]⟩
  exact (clock_readout_iff hψ h q d a).mp (sig x hx)

/-- For every nonzero candidate rate, some density-matrix entry
fails the rotation law somewhere inside the slab. -/
theorem no_density_matrix_clock (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : d ≠ 0) (hP : 0 < P)
    (hr : r ∈ Icc 0 P) (charge : chargeAt ψ r ≠ 0) :
    ¬ ∀ z : Spacetime, z 0 ∈ Ioo 0 P → ∀ i j, clockSignal ψ z i j =
      d • clockArm (ψ z) i j := by
  intro sig
  exact no_relative_clock eq src ha hψ hq hd hP hr charge
    (clock_readout_rates (hψ.of_le (by decide)) sig q a)

private theorem arm_zero {u : Col} (h : ∀ i j, clockArm u i j = 0) :
    upperWeight u * lowerWeight u = 0 := by
  by_cases n : u = 0
  · simp [n, upper_projection, waveCurrent]
  obtain ⟨k,p⟩ := (real_multiple (v := β₀.mulVec u) n).mp h
  have e := beta_density u
  change waveCurrent (β₀.mulVec u) 0 = _ at e
  rw [p, current_smul, Pi.smul_apply, smul_eq_mul] at e
  have b : scalarDensity u = k * waveCurrent u 0 := by
    change columnPair u (β₀.mulVec u) = _
    rw [p, columnPair_swap, columnPair_smul, columnPair_self]
  obtain ⟨w,v⟩ := sector_weights u
  rw [← w] at e b
  have z : (upperWeight u - lowerWeight u)^2 = (upperWeight u + lowerWeight u)^2 := by
    rw [v, b, mul_pow, sq (upperWeight u + lowerWeight u), ← mul_assoc, e]
  linarith

/-- The commutator with β is genuinely visible somewhere inside
every charged slab. No time law is assumed. -/
theorem nonzero_clock_arm (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hP : 0 < P) (hr : r ∈ Icc 0 P) (charge : chargeAt ψ r ≠ 0) :
    ∃ z : Spacetime, z 0 ∈ Ioo 0 P ∧ ∃ i j, clockArm (ψ z) i j ≠ 0 := by
  by_contra! h
  have z (y : Space) : ψ (slice r y) = 0 := by
    have v : EqOn (fun s => ψ (slice s y)) (fun _ => 0) (Ioo 0 P) := by
      intro s hs
      apply pure_patch_zero eq src ha hψ hq
      have c : Continuous (fun x : Spacetime => x 0) := continuous_apply _
      have t : ∀ᶠ x in 𝓝 (slice s y), x 0 ∈ Ioo 0 P :=
        c.continuousAt (isOpen_Ioo.mem_nhds hs)
      filter_upwards [t] with x hx
      exact arm_zero (h x hx)
    have c : Continuous (fun s => ψ (slice s y)) := continuous_iff_continuousAt.mpr
      fun t => (slice_time (hψ.differentiable (by decide)) t y).continuousAt
    have e := v.closure c continuous_const
    rw [closure_Ioo hP.ne] at e
    exact e hr
  apply charge
  rw [← profile_charge]
  simp [profile, z, waveCurrent]

end Zitter.SelfField
