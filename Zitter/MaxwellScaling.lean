/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairTensor

/-!
# The full classical Maxwell–Dirac equations do not select a mass

Use Lorenz gauge in rationalized units, c = 1. A dilation changes the mass
and leaves the charge, Planck's constant and the spatial normalization fixed.
The fields can depend on time. No virial or stationarity assumption occurs here.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory

private abbrev Wave := Spacetime → Fin 4 → ℂ
private abbrev Potential := Spacetime → Spacetime

/-- Maxwell's equations in Lorenz gauge with Dirac source. D i is the
first partial of the potential, E i its second partial in the same direction.
The equation is □A = q j, with the four-divergence of A zero. -/
def MaxwellSource (q : ℝ) (F : Potential) (ψ : Wave) : Prop :=
  ∃ D : Fin 4 → Potential, ∀ x, ∃ E : Fin 4 → Spacetime,
    (∀ i, HasDerivAt (fun s : ℝ => F (x + s • basis i)) (D i x) 0 ∧
      HasDerivAt (fun s : ℝ => D i (x + s • basis i)) (E i) 0) ∧
    (∑ i, D i x i) = 0 ∧ ∑ i, η i • E i = q • waveCurrent (ψ x)

/-- Wave dilation. The factor has square r³ for positive r. -/
def dilateWave (r : ℝ) (ψ : Wave) : Wave :=
  fun x => (r * Real.sqrt r) • ψ (r • x)

/-- A potential has one inverse length in these units. -/
def dilatePotential (r : ℝ) (F : Potential) : Potential := fun x => r • F (r • x)

private def event (t : ℝ) (x : Fin 3 → ℝ) : Spacetime :=
  Fin.cons (α := fun _ => ℝ) t x

/-- Space integral of the time component of the number current. Requiring
this to equal one enforces integrability, since Lean's fallback integral is zero. -/
def chargeAt (ψ : Wave) (t : ℝ) : ℝ :=
  ∫ x : Fin 3 → ℝ, waveCurrent (ψ (event t x)) 0

theorem current_smul (a : ℝ) (u : Fin 4 → ℂ) :
    waveCurrent (a • u) = a^2 • waveCurrent u := by
  funext i
  fin_cases i <;>
    simp [waveCurrent, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      pow_two, mul_assoc]

theorem dilate_current {r : ℝ} (hr : 0 < r) (ψ : Wave) (x : Spacetime) :
    waveCurrent (dilateWave r ψ x) = r^3 • waveCurrent (ψ (r • x)) := by
  rw [dilateWave, current_smul, mul_pow, Real.sq_sqrt hr.le, pow_succ r 2]

/-- The spatial Jacobian cancels the entire change in density at every time. -/
theorem dilate_charge {r : ℝ} (hr : 0 < r) (ψ : Wave) (t : ℝ) :
    chargeAt (dilateWave r ψ) t = chargeAt ψ (r*t) := by
  have he (x : Fin 3 → ℝ) : r • event t x = event (r*t) (r • x) := by
    funext i
    cases i using Fin.cases <;> simp [event]
  let f := fun x => waveCurrent (ψ (event (r*t) x)) 0
  simp only [chargeAt, dilate_current hr, he, Pi.smul_apply, smul_eq_mul]
  change (∫ x, r^3 * f (r • x)) = ∫ x, f x
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
    Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- Restrict a scaled field to a coordinate line and differentiate. -/
theorem scale_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} {x : Spacetime} {i : Fin 4} {d : E} (a r : ℝ)
    (h : HasDerivAt (fun s : ℝ => f (r • x + s • basis i)) d 0) :
    HasDerivAt (fun s : ℝ => a • f (r • (x + s • basis i))) ((a*r) • d) 0 := by
  have h' : HasDerivAt (fun s : ℝ => r*s) r 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul r
  have k := h.scomp_of_eq 0 h' (by simp)
  simpa only [Pi.smul_def, Function.comp_def, smul_add, smul_smul] using k.const_smul a

/-- Direct rescaling of the minimally coupled matrix equation. -/
theorem dilate_dirac {m ħ q : ℝ} {F : Potential} {ψ : Wave}
    (h : DiracMatrixA m ħ q F ψ) (r : ℝ) :
    DiracMatrixA (r*m) ħ q (dilatePotential r F) (dilateWave r ψ) := by
  intro x
  obtain ⟨D, hd, e⟩ := h (r • x)
  let a := r * Real.sqrt r
  refine ⟨fun i => (a*r) • D i, fun i => scale_partial a r (hd i), ?_⟩
  have p (i : Fin 4) : dilatePotential r F x i • (γhat i).mulVec (dilateWave r ψ x) =
      (a*r) • F (r • x) i • (γhat i).mulVec (ψ (r • x)) := by
    simp only [dilateWave, dilatePotential, a, Pi.smul_apply, Matrix.mulVec_smul,
      smul_eq_mul, smul_smul]
    congr 1
    ring
  simp only [p, Matrix.mulVec_smul, ← Finset.smul_sum]
  rw [smul_comm ħ, smul_comm Complex.I, smul_comm q, ← smul_sub, e]
  unfold dilateWave a
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- The source, including the spatial current, scales exactly as the wave
operator on the potential. The Lorenz gauge condition is preserved as well. -/
theorem MaxwellSource.dilate {q r : ℝ} {F : Potential} {ψ : Wave}
    (h : MaxwellSource q F ψ) (hr : 0 < r) :
    MaxwellSource q (dilatePotential r F) (dilateWave r ψ) := by
  obtain ⟨D, hd⟩ := h
  refine ⟨fun i x => (r*r) • D i (r • x), fun x => ?_⟩
  obtain ⟨E, hE, div, wave⟩ := hd (r • x)
  refine ⟨fun i => (r*r*r) • E i, fun i =>
    ⟨scale_partial r r (hE i).1, scale_partial (r*r) r (hE i).2⟩, ?_, ?_⟩
  · simp only [Pi.smul_apply, ← Finset.smul_sum, div, smul_zero]
  · simp only [smul_comm (η _) (r*r*r), ← Finset.smul_sum, wave, dilate_current hr]
    rw [smul_comm q, pow_succ, pow_two]

/-- A solution at one positive mass gives one at every positive mass, with
the same q and ħ and with spatial normalization preserved for all times. -/
theorem coupled_change_mass {m m' ħ q : ℝ} {F : Potential} {ψ : Wave}
    (hm : 0 < m) (hm' : 0 < m') (hd : DiracMatrixA m ħ q F ψ)
    (hw : MaxwellSource q F ψ) (hn : ∀ t, chargeAt ψ t = 1) :
    ∃ G u, DiracMatrixA m' ħ q G u ∧ MaxwellSource q G u ∧ ∀ t, chargeAt u t = 1 := by
  have hr := div_pos hm' hm
  refine ⟨_, _, ?_, hw.dilate hr, fun t => (dilate_charge hr ψ t).trans (hn _)⟩
  simpa only [div_mul_cancel₀ _ hm.ne'] using dilate_dirac hd (m'/m)

/-- The coupled equations plus normalization can never pick out exactly
one positive mass. This does not assume existence at any mass. -/
theorem coupled_mass_not_unique (ħ q : ℝ) :
    ¬ ∃! m : ℝ, 0 < m ∧ ∃ F ψ, DiracMatrixA m ħ q F ψ ∧
      MaxwellSource q F ψ ∧ ∀ t, chargeAt ψ t = 1 := by
  rintro ⟨m, ⟨hm, F, ψ, hd, hw, hn⟩, unique⟩
  have h2 : 0 < 2*m := by positivity
  have e := unique (2*m) ⟨h2, coupled_change_mass hm h2 hd hw hn⟩
  linarith

/-- A nonzero lightlike source and its actual coupled potential. The constant
column is massless and the potential grows quadratically in a transverse
coordinate. This tests both PDEs, without spatial normalization or decay. -/
theorem null_source_example (q ħ : ℝ) :
    let u : Fin 4 → ℂ := ![1, 0, 0, -1]
    let j : Spacetime := ![2, 2, 0, 0]
    let F : Potential := fun x => (-q * x 2 ^ 2 / 2) • j
    waveCurrent u = j ∧ MaxwellSource q F (fun _ => u) ∧
      DiracMatrixA 0 ħ q F (fun _ => u) := by
  intro u j F
  have hj : waveCurrent u = j := by
    norm_num [u, j, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨hj, ?_, ?_⟩
  · let D : Fin 4 → Potential := fun i x => (-q * x 2 * basis i 2) • j
    let E : Fin 4 → Spacetime := fun i => (-q * basis i 2 * basis i 2) • j
    refine ⟨D, fun x => ⟨E, fun i => ?_, ?_, ?_⟩⟩
    · have h : HasDerivAt (fun s : ℝ => (x + s • basis i) 2) (basis i 2) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (basis i 2)).const_add (x 2))
      constructor
      · have he := ((((h.pow 2).const_mul (-q)).div_const 2).smul_const j)
        simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
        rw [show -q * (2 * x 2 * basis i 2) / 2 = -q * x 2 * basis i 2 by ring] at he
        exact he
      · exact (((h.const_mul (-q)).mul_const (basis i 2)).smul_const j)
    · simp [D, basis, j, Fin.sum_univ_four, Pi.single_apply]
    · simp [E, hj, basis, η, Pi.single_apply]
  · intro x
    refine ⟨fun _ => 0, fun _ => hasDerivAt_const _ _, ?_⟩
    have e : (∑ i, j i • (γhat i).mulVec u) = 0 := by
      ext i
      fin_cases i <;>
        norm_num [j, u, γhat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.real_smul]
    simp only [F, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, e,
      Matrix.mulVec_zero, Finset.sum_const_zero, smul_zero, zero_smul, sub_zero]

/-- The same nonzero current cannot be paired with a zero field at nonzero
charge, even though the constant spinor solves the massless free equation. -/
theorem zero_field_fails {q : ℝ} (hq : q ≠ 0) :
    ¬ MaxwellSource q (fun _ => 0) (fun _ => ![1, 0, 0, -1]) := by
  rintro ⟨D, h⟩
  have hd : D = 0 := by
    funext i x
    obtain ⟨E, e, _⟩ := h x
    exact (e i).1.unique (hasDerivAt_const _ _)
  subst D
  obtain ⟨E, e, _, wave⟩ := h 0
  have he : E = 0 := funext fun i => (e i).2.unique (hasDerivAt_const _ _)
  rw [he, (null_source_example q 1).1] at wave
  have c := congrFun wave 0
  exact hq (by simpa using c)

/-- A compactly supported test profile has unit charge at every time. The
zero profile does not. Neither is offered as a normalized coupled solution. -/
theorem charge_examples :
    (∃ ψ : Wave, ∀ t, chargeAt ψ t = 1) ∧ ∀ t, chargeAt (fun _ => 0) t = 0 := by
  classical
  let U : Set (Fin 3 → ℝ) := Set.Icc 0 1
  let ψ : Wave := fun x => if (fun i : Fin 3 => x i.succ) ∈ U then spinUp else 0
  refine ⟨⟨ψ, fun t => ?_⟩, by simp [chargeAt, waveCurrent]⟩
  have e : (fun x => waveCurrent (ψ (event t x)) 0) = U.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases h : x ∈ U <;>
      simp [ψ, event, h, Set.indicator, waveCurrent, spinUp, dotProduct, Fin.sum_univ_four]
  unfold chargeAt
  rw [e, integral_indicator_const _ measurableSet_Icc]
  simp [Measure.real, Real.volume_Icc_pi]

end Zitter.SelfField
