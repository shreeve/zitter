/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseCrossing

/-!
# A signed bound before radial integration

Combine the response primitive, the shell primitive and the ordinary
seed tests. The crossing value t = p(a) cancels the weighted kinetic
term on either side of the same radius a.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

/-- Completing the square for the second lower spinor slot. The
constant is attained at c = b/5, h = bf/20. -/
theorem angular_bound {b c : ℝ} (lo : b / 5 ≤ c) (hi : c ≤ b / 2) (f h : ℝ) :
    (b ^ 2 / 5 - b * c / 3) * f ^ 2 + 2 / 15 * ((b / 2 - 2 * c) * f * h - h ^ 2) ≤
      401 / 3000 * b ^ 2 * f ^ 2 := by
  have m := mul_nonneg (mul_nonneg (show 0 ≤ 5 * c - b by linarith)
    (show 0 ≤ 14 * b - 5 * c by linarith)) (sq_nonneg f)
  linarith only [m, sq_nonneg (h - (b / 4 - c) * f)]

/-- The elementary bound becomes false without control of the second
radial potential. Setting c = 0 would give a positive excess here. -/
theorem angular_control :
    let cost := fun c h : ℝ => ((1:ℝ) / 5 - c / 3) + 2 / 15 * ((1 / 2 - 2 * c) * h - h ^ 2)
    cost (1 / 5) (1 / 20) = 401 / 3000 ∧ 401 / 3000 < cost 0 (1 / 4) := by
  norm_num

/-- Linear combination of the eigenvalue, norm-preserving dilation
and Newton shell tests. The constant t will be fixed at the crossing. -/
def seedFlux (t r : ℝ) (s : RadialResponse) : ℝ :=
  (943 / 94500 - 5 * t / 168) * (s.f * s.z) +
  (5 * t / 42 - 943 / 94500) *
    (s.z ^ 2 - r ^ 2 * (1 - 2 * s.p) * s.f ^ 2 + 3 * s.f * s.z) / 2 +
  (-5 * t / 84 - 13 / 3375) * s.b * (s.p - s.b)

private def tests (t r : ℝ) (s : RadialResponse) : ℝ :=
  (943 / 94500 - 5 * t / 168) * (s.z ^ 2 + r ^ 2 * s.f ^ 2 * (1 - 2 * s.p)) +
  (5 * t / 42 - 943 / 94500) * (s.z ^ 2 - r ^ 2 * s.f ^ 2 * s.b) +
  (-5 * t / 84 - 13 / 3375) * r ^ 2 * s.f ^ 2 * (s.p - 2 * s.b)

private theorem seed_flux (hr : 0 < r) (eq : Follows s r) (t : ℝ) :
    HasDerivAt (fun x => x * seedFlux t x (s x)) (tests t r (s r)) r := by
  refine (unscale (u := fun x => x * seedFlux t x (s x))
    (a := r * tests t r (s r)) hr ?_).congr_deriv (mul_div_cancel_left₀ _ hr.ne')
  cases eq
  unfold seedFlux
  apply HasDerivAt.congr_deriv
  · with_reducible response_diff
  simp only [rate, tests, mul_one]
  ring

private theorem remaining (s : RadialResponse) (t : ℝ)
    (low : s.b / 5 ≤ s.c) (high : s.c ≤ s.b / 2)
    (angular : (r ^ 2 * (1 - 2 * s.p) * s.f - 3 * s.z) * s.L ≤ 0)
    (cross : (s.p - t) * (s.z ^ 2 - r ^ 2 * s.f ^ 2 / 3) ≤ 0) :
    reduced r s ≤ tests t r s +
      9 / 28 * (r ^ 2 * s.f ^ 2 * (s.b ^ 2 - 4 * s.b / 9 + s.p / 6 -
        7 * s.f ^ 2 / 36) - 5 * s.p * s.z ^ 2 / 18) -
      1093 / 189000 * (r ^ 2 * s.f ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (angular_bound low high s.f s.h) (sq_nonneg r)
  have hvar := sq_nonneg (r * s.f * (s.b - 1 / 3))
  unfold reduced tests
  linarith only [angular, cross, h, hvar]

/-- The flux used on integrating the signed bound. Regularity of
the seed and of its perturbations sets its value to zero at both ends. -/
def boundaryTerm (t : ℝ) (s : ℝ → RadialResponse) (r : ℝ) : ℝ :=
  r * flux r (s r) + (r * seedFlux t r (s r) + 9 / 28 * (r * shellFlux r (s r)))

/-- At each radius the raw fourth-order integrand lies below a total
derivative by at least 1093/189000 times the radial charge density.
The input sign of L follows from the two Wronskian comparisons. -/
theorem local_deficit (eq : ∀ r, 0 < r → Follows s r) (ends : SeedEnds s)
    (shear : ∀ r, 0 < r → (s r).L ≤ 0) :
    ∃ t : ℝ, ∀ r, 0 < r → ∃ d, HasDerivAt (boundaryTerm t s) d r ∧
      raw r (s r) + 1093 / 189000 * (r ^ 2 * (s r).f ^ 2) ≤ d := by
  obtain ⟨a, _, _, bounds⟩ := slope_crossing eq ends
  refine ⟨(s a).p, ?_⟩
  intro x hx
  have h := eq x hx
  have d := (response_flux hx h).fun_add ((seed_flux hx h (s a).p).fun_add
    ((shell_flux hx h).const_mul (9 / 28)))
  refine ⟨_, d, ?_⟩
  obtain ⟨_, low, high⟩ := seed_shape eq ends hx
  have ha := mul_nonpos_of_nonneg_of_nonpos (seed_hessian eq ends hx) (shear x hx)
  linarith only [remaining (s x) (s a).p low high ha (bounds x hx)]

end RadialResponse
end Zitter.SelfField
