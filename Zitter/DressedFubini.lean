/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedExchange

/-!
# Spacetime integrals with the analytically continued photon line

First the real energy and then the three spatial components are
integrated with ε positive. The resulting amplitude is equal to a
spectral integral of regulated vertices at this same finite ε.
-/

noncomputable section
namespace Zitter.Dressed
open Complex Causal Vertex MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}
  {n : ℕ} {m b ε V : ℝ} {p k : Spacetime}

/-- Substitute the analytic photon line in the Feynman-gauge vertex.
Subtract its translate by V in invariant mass squared for UV convergence.
The +iε prescription is still present in all three lines. -/
def diagram (P : ℂ → ℂ) (V : ℝ) (G : Fin 4 → SpinMatrix n) (m α ε : ℝ)
    (p k : Spacetime) :=
  (4*Real.pi*α) / (2*Real.pi)^4 * (∫ q, ∫ x, inserted P V G m ε p k q x).im

theorem energy_meas (G : Fin 4 → SpinMatrix n) (m ε V : ℝ) (p k : Spacetime)
    (mw : Measurable w) :
    Measurable (Function.uncurry fun i => realEnergy G m (w i) (w i+V) ε p k) := by
  let J (s : X × Space) (x : ℝ) :=
    line G m (w s.1) ε p k s.2 x - line G m (w s.1+V) ε p k s.2 x
  have j : Measurable (Function.uncurry J) :=
    ((line_meas G m ε p k mw).sub (line_meas G m ε p k (mw.add_const V))).comp
      (f := fun a : (X × Space) × ℝ => (a.1.1,a.1.2,a.2)) (by fun_prop)
  exact (j.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem amplitude_meas (G : Fin 4 → SpinMatrix n) (m e2 ε V : ℝ) (p k : Spacetime)
    (mw : Measurable w) :
    Measurable (fun i => amplitude G m e2 (w i) (w i+V) ε p k) := by
  have j := (energy_meas G m ε V p k mw).stronglyMeasurable.integral_prod_right
    (ν := volume)
  exact measurable_const.mul (continuous_im.measurable.comp j.measurable)

variable [SFinite μ] (mf : Measurable f) (mw : Measurable w)
  (hb : 0 < b) (floor : ∀ᵐ i ∂μ, b ≤ w i) (fin : Integrable (fun i => f i / w i) μ)
  (G : Fin 4 → SpinMatrix n) (hm : 0 < m) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
  (ht : Q (k - p) < 0) (hε : 0 < ε) (hV : 0 ≤ V)
include mf mw hb floor fin hm hp hk ht hε hV

/-- Fubini between the spectrum and three-momentum after energy
integration. The bare real four-dimensional integrand is never assumed
absolutely integrable. -/
theorem spatial_exchange (α : ℝ) :
    Integrable (fun q => ∫ x, inserted (resolvent μ f w) V G m ε p k q x) ∧
    diagram (resolvent μ f w) V G m α ε p k =
      ∫ i, f i * amplitude G m (4*Real.pi*α) (w i) (w i+V) ε p k ∂μ := by
  have pos := floor.mono fun _ h => hb.trans_le h
  obtain ⟨B,_,d⟩ := spatial_decay G hm hp hk ht hb hV
  have a := weighted_int mf pos fin (ν := volume) (energy_meas G m ε V p k mw)
    (pos.mono fun _ hi => (rotate_triangle G hm hp hk ht hi
      (le_add_of_nonneg_right hV) hε).1)
    (floor.mono fun _ hi => d _ hi ε hε)
  have e (q : Space) := (energy_exchange mf mw pos fin G hp hk hε hV q).2
  simp only [diagram, e]
  refine ⟨a.integral_prod_right, ?_⟩
  rw [← integral_integral_swap a]
  have g := imCLM.integral_comp_comm a.integral_prod_left
  simp only [imCLM_apply, Function.uncurry] at g
  rw [← g, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun i => ?_)
  simp only [integral_const_mul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, amplitude]
  ring

end Zitter.Dressed
