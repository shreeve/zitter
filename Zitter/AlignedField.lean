/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AlignedCurvature

/-!
# A fully aligned massive wave requires axial fields

On a neighborhood of a nonzero point, a nonzero combination of the
two transverse field coefficients would force one of the longitudinal
velocity eigenspaces. Nonzero mass excludes both alternatives.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev A₃ := currentMatrix 3
variable {ψ : Spinor} {a : Pot} {q m s : ℝ} {x : Spacetime}
variable {u : Col}

private theorem modes {c d : ℂ} (h : c • u + d • A₃.mulVec u = 0) :
    (c + d ≠ 0 → A₃.mulVec u = (-1 : ℂ) • u) ∧
    (c - d ≠ 0 → A₃.mulVec u = (1 : ℂ) • u) := by
  have e := congrArg A₃.mulVec h
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    (aligned_matrices u).2.1, Matrix.mulVec_zero] at e
  constructor
  · intro hc
    have a : (c + d) • (A₃.mulVec u + u) = 0 := by
      calc
        _ = (c • A₃.mulVec u + d • u) + (c • u + d • A₃.mulVec u) := by
          rw [add_smul, smul_add, smul_add]
          abel
        _ = 0 := by rw [e, h, zero_add]
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp a).resolve_left hc)
  intro hc
  have a : (c - d) • (A₃.mulVec u - u) = 0 := by
    calc
      _ = (c • A₃.mulVec u + d • u) - (c • u + d • A₃.mulVec u) := by
        rw [sub_smul, smul_sub, smul_sub]
        abel
      _ = 0 := by rw [e, h, sub_self]
  rw [one_smul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp a).resolve_left hc)

private theorem no_modes (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (hm : m ≠ 0) (hs : s = 1 ∨ s = -1)
    (h : ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0)
    (hx : ψ x ≠ 0) {f g : Spacetime → ℂ} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ᶠ y in 𝓝 x, f y • ψ y + g y • A₃.mulVec (ψ y) = 0) :
    f x = 0 ∧ g x = 0 := by
  have a : f x + g x = 0 := by
    by_contra ha
    apply hx
    apply aligned_velocity eq hψ hm hs h (show (-1 : ℂ) ≠ 0 by norm_num)
    filter_upwards [e, (hf.add hg).continuousAt.eventually_ne ha] with y he hy
    exact (modes he).1 hy
  have b : f x - g x = 0 := by
    by_contra hb
    apply hx
    apply aligned_velocity eq hψ hm hs h (one_ne_zero (α := ℂ))
    filter_upwards [e, (hf.sub hg).continuousAt.eventually_ne hb] with y he hy
    exact (modes he).2 hy
  constructor
  · linear_combination (a + b) / 2
  · linear_combination (a - b) / 2

private theorem separate_real {v w : ℝ} (hs : s = 1 ∨ s = -1)
    (h : (v : ℂ) - -(Complex.I * s) * w = 0) : v = 0 ∧ w = 0 := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  rcases hs with rfl | rfl <;> norm_num at a b <;> exact ⟨a, b⟩

/-- At any nonzero point of a fully aligned open patch the transverse
electric and magnetic components vanish. Only the massive charged
Dirac equation in a prescribed real potential is used. -/
theorem aligned_field_zero (eq : DiracMatrixA m 1 q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : ContDiff ℝ 2 ψ) (hm : m ≠ 0) (hq : q ≠ 0) (hs : s = 1 ∨ s = -1)
    (h : ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0)
    (hx : ψ x ≠ 0) :
    (strength a 1 0 x = 0 ∧ strength a 2 0 x = 0) ∧
    (strength a 1 3 x = 0 ∧ strength a 2 3 x = 0) := by
  let f (i : Fin 4) (z : Spacetime) :=
    (strength a 1 i z : ℂ) - -(Complex.I * s) * strength a 2 i z
  have cf (i) : Continuous (f i) :=
    (smooth_strength ha 1 i).continuous.ofReal.sub
      (continuous_const.mul (smooth_strength ha 2 i).continuous.ofReal)
  have w := no_modes eq (hψ.differentiable (by decide)) hm hs h hx (cf 0) (cf 3)
    (h.eventually_nhds.mono fun _ hy =>
      aligned_curvature eq (ha.of_le (by decide)) hψ hq hs hy)
  exact ⟨separate_real hs w.1, separate_real hs w.2⟩

end Zitter.SelfField
