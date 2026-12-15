/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FreePatch
import Zitter.FrameKinetic

/-!
# Curvature of one component density

Compute the spatial Laplacian of the squared norm from the
kinetic momenta. Both derivatives of the complex component and
of its conjugate are essential. No integral or boundary condition
enters here.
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

theorem kinetic_component_slope (hψ : ContDiff ℝ 2 ψ) (q : ℝ) (a : Pot) (i j : Fin 4)
    (x : Spacetime) :
    firstD (fun z => ‖ψ z j‖ ^ 2) i x =
      2 * (star (ψ x j) * kineticColumn q a ψ i x j).im := by
  have d := hasDerivAt_pi.mp (first_line (hψ.differentiable (by decide)) x i) j
  have dd : HasDerivAt (fun s : ℝ =>
      (star (ψ (x + s • basis i) j) * ψ (x + s • basis i) j).re)
      (star (firstD ψ i x j) * ψ (x + (0:ℝ) • basis i) j +
        star (ψ (x + (0:ℝ) • basis i) j) * firstD ψ i x j).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (d.star.mul d)
  have e (u : ℂ) : (star u * u).re = ‖u‖^2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
  simp only [zero_smul, add_zero, e] at dd
  rw [(first_line (((contDiff_pi.mp hψ j).norm_sq ℂ).differentiable (by decide)) x i).unique dd]
  simp [kineticColumn, Complex.real_smul, Complex.mul_im, Complex.mul_re]
  ring

private theorem second_component (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (q : ℝ) (i j : Fin 4) (x : Spacetime) :
    secondD (fun z => ‖ψ z j‖ ^ 2) i i x = 2 * (‖kineticColumn q a ψ i x j‖ ^ 2 -
      (star (ψ x j) * kineticColumn q a (kineticColumn q a ψ i) i x j).re) := by
  let v := kineticColumn q a ψ i
  have d := hasDerivAt_pi.mp (first_line (hψ.differentiable (by decide)) x i) j
  have e := hasDerivAt_pi.mp (first_line
    ((smooth_kineticColumn ha hψ q i).differentiable one_ne_zero) x i) j
  have p : HasDerivAt (fun s : ℝ =>
      (star (ψ (x + s • basis i) j) * v (x + s • basis i) j).im)
      (star (firstD ψ i x j) * v (x + (0:ℝ) • basis i) j +
        star (ψ (x + (0:ℝ) • basis i) j) * firstD v i x j).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (d.star.mul e)
  simp only [zero_smul, add_zero] at p
  have k := second_line ((contDiff_pi.mp hψ j).norm_sq ℂ) x i i
  simp only [kinetic_component_slope hψ q a] at k
  rw [k.unique (p.const_mul 2)]
  simp [v, kineticColumn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.real_smul, Complex.mul_im, Complex.mul_re]
  ring

theorem component_laplacian (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (q t : ℝ) (j : Fin 4) (y : Space) :
    let x := slice t y
    spatialLaplacian (fun z => ‖ψ (slice t z) j‖ ^ 2) y =
      2 * ((∑ i, ‖pauliMomentum q a ψ i x j‖ ^ 2) -
        (star (ψ x j) * (∑ i, pauliMomentum q a (pauliMomentum q a ψ i) i x) j).re) := by
  intro x
  have k := (contDiff_pi.mp hψ j).norm_sq ℂ
  simp only [spatialLaplacian, slice_secondD k, second_component ha hψ q,
    Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

end Zitter.SelfField
