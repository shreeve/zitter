/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockMass

/-!
# A finite visible clock cannot keep the speed fixed

The Fierz identity reads the squared spatial current through the
imaginary part of the sector overlap. The double-angle formula
produces a nonzero harmonic at four times the signed Dirac mass
somewhere in space, even with a prescribed real potential.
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

private theorem phase_square (z : ℂ) (θ : ℝ) :
    (2 * (Complex.exp ((θ:ℂ) * Complex.I) * z).im)^2 =
      2 * ‖z‖ ^ 2 * (1 - Real.cos (2 * (θ + z.arg))) := by
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    ← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg, Real.cos_two_mul_eq_one_sub,
    Real.sin_add]
  ring

/-- The squared spatial current is ρ² minus the displayed quantity.
Both ρ and σ are constant in time. -/
theorem clock_current_square (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (y : Space) :
    let z := sectorOverlap (ψ (slice r y))
    Q (waveCurrent (ψ (slice t y))) = scalarDensity (ψ (slice r y)) ^ 2 +
      2 * ‖z‖ ^ 2 * (1 - Real.cos (4*d*(t-r) + 2*z.arg)) := by
  dsimp only
  rw [current_square, clock_scalar_fixed hψ rate ht hr]
  change _ + (2 * (sectorOverlap (ψ (slice t y))).im) ^ 2 = _
  rw [overlap_turn (hψ.differentiable one_ne_zero) rate ht hr, phase_square]
  congr 4
  ring

private theorem cos_changes {k : ℝ} (hk : k ≠ 0) (ht : t ∈ Ioo 0 P) (θ : ℝ) :
    ∃ u ∈ Ioo 0 P, Real.cos (k*(u-t)+θ) ≠ Real.cos (k*(t-t)+θ) := by
  by_contra! h
  let f (u : ℝ) := k*(u-t)+θ
  have d (u : ℝ) : HasDerivAt f k u := by
    simpa [f] using ((((hasDerivAt_id' u).sub_const t).const_mul k).add_const θ)
  have z (u : ℝ) (hu : u ∈ Ioo 0 P) : Real.sin (f u) = 0 := by
    have c : HasDerivAt (fun v => Real.cos (f v)) 0 u := by
      apply (hasDerivAt_const u (Real.cos (f t))).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact h v hv
    exact neg_eq_zero.mp ((mul_eq_zero.mp ((d u).cos.unique c)).resolve_right hk)
  have s : HasDerivAt (fun v => Real.sin (f v)) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
    exact z v hv
  have c := (mul_eq_zero.mp ((d t).sin.unique s)).resolve_right hk
  have a := Real.sin_sq_add_cos_sq (f t)
  norm_num [z t ht, c] at a

/-- At some fixed spatial point the squared speed must vary.
The time component of the current is constant there. In particular
no finite visible relative clock can have an everywhere null current. -/
theorem clock_speed_varies (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hr : r ∈ Icc 0 P) (hi : Integrable (fun y => waveCurrent (ψ (slice r y)) 0))
    (hx : x 0 ∈ Ioo 0 P) (hu : upperWeight (ψ x) * lowerWeight (ψ x) ≠ 0)
    (ht : t ∈ Ioo 0 P) :
    ∃ y : Space, ∃ u ∈ Ioo 0 P,
      waveCurrent (ψ (slice u y)) 0 = waveCurrent (ψ (slice t y)) 0 ∧
      Q (waveCurrent (ψ (slice u y))) ≠ Q (waveCurrent (ψ (slice t y))) := by
  have h : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  obtain ⟨v,hv⟩ := clock_visible_overlap eq hψ hd rate hr hi hx hu ht
  let z := sectorOverlap (ψ (slice t v))
  obtain ⟨u,w,ne⟩ := cos_changes (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hd) ht (2*z.arg)
  refine ⟨v,u,w,clock_density_fixed h rate w ht v,fun e => ne ?_⟩
  rw [clock_current_square h rate w ht, clock_current_square h rate ht ht] at e
  have hn := mul_ne_zero (two_ne_zero (α := ℝ)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  exact sub_right_inj.mp (mul_left_cancel₀ hn (add_left_cancel e))

end Zitter.SelfField
