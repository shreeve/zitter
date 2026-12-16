/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfCurvature

/-!
# Exact geometry of the straight and circular lines

A single conserved expression with the endpoint fixed integrates
the tangent and curvature equations. Off the axis the two
orthogonal unit directions are T and A/κ, where κ = |ξ|.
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

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

private theorem curved_integral {X T A : ℝ → ℝ} {κ : ℝ}
    (a : ∀ r, HasDerivAt X (T r) r)
    (b : ∀ r, HasDerivAt T (A r) r)
    (c : ∀ r, HasDerivAt A (-(κ ^ 2) * T r) r) (s : ℝ) :
    κ^2 * (X s - X 0) = κ * sin (κ*s) * T 0 + (1 - cos (κ*s)) * A 0 := by
  let u := fun r => κ * (s-r)
  let f := fun r => κ^2 * X r + κ * sin (u r) * T r + (1 - cos (u r)) * A r
  have d (r) : HasDerivAt f 0 r := by
    have p : HasDerivAt u (-κ) r := by
      simpa only [mul_neg_one] using ((hasDerivAt_id' r).const_sub s).const_mul κ
    have e := (((a r).const_mul (κ^2)).add ((p.sin.const_mul κ).mul (b r))).add
      ((p.cos.const_sub 1).mul (c r))
    convert e using 1
    ring
  have e : f s = f 0 := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) s 0
  simp only [f, u, sub_self, mul_zero, sin_zero, zero_mul, add_zero, cos_zero, sub_zero] at e
  linarith

theorem hopfArc_straight (h : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r)
    (hx : hopfU (σ 0) = 0) (s : ℝ) : σ s = σ 0 + s • basis 3 := by
  have e (r) : hopfU (σ r) = 0 := by
    have b := hopfArc_curvature h r 0
    rwa [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), sq_eq_zero_iff, norm_eq_zero] at b
  have d (r) : HasDerivAt (fun t => σ t - t • basis 3) 0 r := by
    have p := (h r).sub ((hasDerivAt_id' r).smul_const (basis 3))
    rwa [hopfUnit_axis (e r), one_smul, sub_self] at p
  have a := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) s 0
  rwa [zero_smul, sub_zero, sub_eq_iff_eq_add] at a

theorem hopfArc_circle (h : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r)
    (hx : hopfU (σ 0) ≠ 0) (s : ℝ) (i : Fin 3) :
    let κ := ‖hopfU (σ 0)‖
    σ s i.succ - σ 0 i.succ = sin (κ*s)/κ * hopfUnit (σ 0) i.succ +
      (1 - cos (κ*s))/κ^2 * hopfBend (σ 0) i := by
  have c (r) := hopfBend_deriv (h r) i
  simp_rw [fun r => hopfArc_curvature h r 0] at c
  have p := curved_integral (fun r => hasDerivAt_pi.mp (h r) i.succ)
    (fun r => hopfUnit_deriv (h r) i) c s
  have d := norm_pos_iff.mpr hx
  dsimp only
  field_simp
  linear_combination p

theorem hopfArc_center (h : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r)
    (hx : hopfU (σ 0) ≠ 0) (s : ℝ) :
    let κ := ‖hopfU (σ 0)‖
    let C := fun i : Fin 3 => σ 0 i.succ + hopfBend (σ 0) i / κ^2
    radius3 (fun i => σ s i.succ - C i) = κ⁻¹ := by
  let κ := ‖hopfU (σ 0)‖
  have d : 0 < κ := norm_pos_iff.mpr hx
  have b (i : Fin 3) :
      σ s i.succ - (σ 0 i.succ + hopfBend (σ 0) i / κ^2) =
        sin (κ*s)/κ * hopfUnit (σ 0) i.succ + (-cos (κ*s)/κ^2) * hopfBend (σ 0) i := by
    rw [← sub_sub, hopfArc_circle h hx]
    unfold κ
    ring
  have nr (x) : 0 ≤ radius3 x := norm_nonneg _
  dsimp only
  apply (sq_eq_sq₀ (nr _) (inv_nonneg.mpr d.le)).mp
  rw [radius3_sq]
  simp only [κ] at b d
  simp only [b, hopfBend_unit]
  have p (k t : ℝ) (hk : 0 < k) :
      (sin t / k) ^ 2 + (-cos t / k^2)^2*k^2 = k⁻¹^2 := by
    rw [inv_pow]
    field_simp
    linear_combination sin_sq_add_cos_sq t
  exact p _ _ d

end Zitter.SelfField
