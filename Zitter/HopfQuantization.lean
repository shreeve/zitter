/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfPhase

/-!
# Allowed positive amplitudes

A nonzero transported scalar must be single-valued on its closed
field line. The resulting integer is nonnegative by the lower
bound from the projected equation. This is necessity only.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

theorem hopf_transport_line
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    {j : Fin 4} (hj : j = 0 ∨ j = 2) (ht : x 0 = t) (hx : hopfU x ≠ 0) (s : ℝ) :
    let F (r : ℝ) := (Real.sqrt (lossDen (hopfOrbit x r)) : ℂ) *
      spinComponents ψ (hopfOrbit x r) j
    HasDerivAt F (↑(g-3) * Complex.I * F s) s := by
  intro F
  have d := hopfOrbit_line hx s
  have h : Differentiable ℝ (spinComponents ψ) :=
    (frame_spatial_smooth hψ).differentiable (by decide)
  have b := hasDerivAt_pi.mp ((h _).hasFDerivAt.comp_hasDerivAt s d) j
  rw [hopf_velocity hq hg hψ zero hi hj ((hopfOrbit_time x s).trans ht)] at b
  have a := (orbit_radius d).ofReal_comp.mul b
  convert a using 1
  · rfl
  dsimp [F, Function.comp_def]
  push_cast
  ring

theorem periodic_phase_integer {z : ℝ → ℂ} {w : ℝ}
    (d : ∀ s, HasDerivAt z (w * Complex.I * z s) s)
    (period : z Real.pi = z 0) (nz : z 0 ≠ 0) :
    ∃ n : ℤ, w = 2 * n := by
  let c : ℂ := w * Complex.I
  let f (s : ℝ) := Complex.exp (-c * s) * z s
  have k (s : ℝ) : HasDerivAt f 0 s := by
    have p : HasDerivAt z (c * z s) s := d s
    have e := (((hasDerivAt_id' s).ofReal_comp.const_mul (-c)).cexp).mul p
    rw [show Complex.exp (-c * (s:ℂ)) * (-c * (↑(1:ℝ))) * z s +
        Complex.exp (-c * s) * (c * z s) = 0 by push_cast; ring] at e
    exact e
  have e : f Real.pi = f 0 := is_const_of_deriv_eq_zero
    (fun s => (k s).differentiableAt) (fun s => (k s).deriv) _ _
  have b : Complex.exp (-c * Real.pi) = 1 := by
    apply mul_right_cancel₀ nz
    simpa only [f, period, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using e
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp b
  have p := congrArg Complex.im hn
  simp [c, Complex.mul_im, Complex.mul_re] at p
  refine ⟨-n, ?_⟩
  apply mul_right_cancel₀ Real.pi_pos.ne'
  push_cast
  linarith

/-- Necessity at positive amplitude. C² and one nonzero finite slice
suffice. The full time-dependent equation is not required. -/
theorem hopf_positive_amplitude
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) : ∃ k : ℕ, g = 3 + 2 * k := by
  have hi := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  obtain ⟨y,hy,j,hj,ne⟩ := hopf_nonzero_component hq hg hψ zero charge
  let z := slice t y
  let F (r : ℝ) := (Real.sqrt (lossDen (hopfOrbit z r)) : ℂ) *
    spinComponents ψ (hopfOrbit z r) j
  have e : hopfOrbit z Real.pi = z := by
    simpa only [zero_add, hopfOrbit_initial] using hopfOrbit_periodic z 0
  have d (s) : HasDerivAt F (↑(g-3) * Complex.I * F s) s :=
    hopf_transport_line hq hg hψ zero hi hj (x := z) rfl (hopfU_ne_zero hy) s
  have p : F Real.pi = F 0 := by simp only [F, e, hopfOrbit_initial]
  have a : F 0 ≠ 0 := by
    simp only [F, hopfOrbit_initial]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (lossDen_pos _)).ne') ne
  obtain ⟨n,hn⟩ := periodic_phase_integer d p a
  have b := hopf_lower_bound hq hg hψ zero charge
  have h : 0 ≤ n := by
    by_contra! w
    have u : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  refine ⟨n.toNat, ?_⟩
  rw [show (n.toNat:ℝ) = n by exact_mod_cast Int.toNat_of_nonneg h]
  linarith

end Zitter.SelfField
