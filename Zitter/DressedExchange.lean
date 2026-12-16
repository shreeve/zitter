/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedPoles

/-!
# The spectral integral inside the original energy contour

At fixed spatial momentum and causal regulator we justify Fubini
between the photon spectrum and the real energy. The UV mass increment
acts on the same analytic line by translation of its argument.
-/

noncomputable section
namespace Zitter.Dressed
open Complex Causal Vertex MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}
  {n : ℕ} {m ε V : ℝ} {p k : Spacetime}

/-- Fubini criterion for a spectral integral where the unweighted
absolute integral decays as the inverse squared mass. -/
theorem weighted_int {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (mf : Measurable f) (pos : ∀ᵐ i ∂μ, 0 < w i) (fin : Integrable (fun i => f i / w i) μ)
    {F : X → Y → ℂ} (mF : Measurable (Function.uncurry F))
    (hF : ∀ᵐ i ∂μ, Integrable (F i) ν)
    {B : ℝ} (decay : ∀ᵐ i ∂μ, (∫ y, ‖F i y‖ ∂ν) ≤ B / w i) :
    Integrable (Function.uncurry fun i y => (f i : ℂ) * F i y) (μ.prod ν) := by
  let J (i : X) (y : Y) := (f i : ℂ) * F i y
  have jm : StronglyMeasurable (Function.uncurry J) :=
    ((measurable_ofReal.comp (mf.comp measurable_fst)).mul mF).stronglyMeasurable
  rw [integrable_prod_iff jm.aestronglyMeasurable]
  constructor
  · filter_upwards [hF] with i hi using hi.const_mul (f i : ℂ)
  have j : StronglyMeasurable (Function.uncurry fun i y => ‖J i y‖) := jm.norm
  refine (fin.norm.mul_const B).mono' j.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [decay,pos] with i di hi
  change ‖∫ y, ‖(f i : ℂ) * F i y‖ ∂ν‖ ≤ ‖f i / w i‖ * B
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul, integral_const_mul, norm_real]
  refine (mul_le_mul_of_nonneg_left di (norm_nonneg _)).trans_eq ?_
  rw [norm_div, Real.norm_eq_abs (w i), abs_of_pos hi]
  ring

theorem line_meas (G : Fin 4 → SpinMatrix n) (m ε : ℝ) (p k : Spacetime)
    (mw : Measurable w) :
    Measurable (fun a : X × Space × ℝ => line G m (w a.1) ε p k a.2.1 a.2.2) := by
  simp only [line_eq, invariant, minkowski, pole]
  apply ((fermions_meas G m ε p k).comp measurable_snd).div
  fun_prop

/-- The photon insertion is a single evaluation of an analytic function,
before any spectral or Feynman parameters are introduced. -/
def inserted (P : ℂ → ℂ) (V : ℝ) (G : Fin 4 → SpinMatrix n) (m ε : ℝ)
    (p k : Spacetime) (q : Space) (x : ℝ) :=
  let z := invariant ε q x
  fermions G m ε p k q x * (P z - P (z - V))

variable [SFinite μ] (mf : Measurable f) (mw : Measurable w) (pos : ∀ᵐ i ∂μ, 0 < w i)
  (fin : Integrable (fun i => f i / w i) μ)
  (G : Fin 4 → SpinMatrix n) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
  (hε : 0 < ε) (hV : 0 ≤ V)
include mf mw pos fin hp hk hε hV

omit [SFinite μ] in
private theorem fixed (q : Space) :
    Integrable (Function.uncurry fun i x => (f i : ℂ) *
      line G m (w i + V) ε p k q x) (μ.prod volume) := by
  obtain ⟨B,hB,d⟩ := energy_decay G hp hk hε q
  have H := line_meas G m ε p k (mw.add_const V)
  apply weighted_int mf pos fin (F := fun i => line G m (w i + V) ε p k q)
    (B := B) (H.comp (f := fun a : X × ℝ => (a.1,q,a.2)) (by fun_prop))
    (Eventually.of_forall fun _ => (line_formula G hp hk hε _ q).1)
  filter_upwards [pos] with i hi
  exact (d _ (add_pos_of_pos_of_nonneg hi hV)).trans
    (div_le_div_of_nonneg_left hB hi (le_add_of_nonneg_right hV))

theorem energy_exchange (q : Space) :
    Integrable (inserted (resolvent μ f w) V G m ε p k q) ∧
    (∫ x, inserted (resolvent μ f w) V G m ε p k q x) =
      ∫ i, (f i : ℂ) * realEnergy G m (w i) (w i + V) ε p k q ∂μ := by
  let H (i : X) (x : ℝ) := (f i : ℂ) * line G m (w i) ε p k q x -
    (f i : ℂ) * line G m (w i+V) ε p k q x
  have a : Integrable (Function.uncurry H) (μ.prod volume) := by
    have b := fixed mf mw pos fin G hp hk hε (le_refl (0:ℝ)) q
    simp only [add_zero] at b
    exact b.sub' (fixed mf mw pos fin G hp hk hε hV q)
  have e : inserted (resolvent μ f w) V G m ε p k q = fun x => ∫ i, H i x ∂μ := by
    funext x
    have r := invariant_mem hε q x 0
    simp only [ofReal_zero, sub_zero] at r
    simp only [inserted, resolvent, ← integral_sub (resolvent_int mf mw pos fin r)
      (resolvent_int mf mw pos fin (invariant_mem hε q x V)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun i => ?_)
    simp only [H, line_eq, ofReal_add, ← sub_sub, sub_right_comm (invariant ε q x) (w i)]
    ring
  rw [e]
  refine ⟨a.integral_prod_right, ?_⟩
  rw [← integral_integral_swap a]
  refine integral_congr_ae (Eventually.of_forall fun i => ?_)
  simp only [H, realEnergy, ← mul_sub, integral_const_mul]

end Zitter.Dressed
