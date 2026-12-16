/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedAnalytic

/-!
# Separating the fermion lines before a vacuum-polarization insertion

At fixed three-momentum the numerator divided by the two electron
propagator denominators decays at least as fast as (1 + E²)⁻¹.
-/

noncomputable section
namespace Zitter.Dressed
open Complex Causal Vertex MeasureTheory

variable {n : ℕ} {ε m : ℝ} {p k : Spacetime}

def fermions (G : Fin 4 → SpinMatrix n) (m ε : ℝ) (p k : Spacetime) (q : Space) (x : ℝ) :=
  let l := four x q
  numerator G m p k q x / (pole ε (Q (p-l)-m^2) * pole ε (Q (k-l)-m^2))

/-- The invariant on the causal side of the cut. -/
def invariant (ε : ℝ) (q : Space) (x : ℝ) :=
  pole ε (Q (four x q))

theorem invariant_mem (hε : 0 < ε) (q : Space) (x : ℝ) (V : ℝ) :
    invariant ε q x - V ∈ domain := upper (by simpa [invariant, pole] using hε)

theorem line_eq (G : Fin 4 → SpinMatrix n) (m w ε : ℝ) (p k : Spacetime)
    (q : Space) (x : ℝ) :
    line G m w ε p k q x = fermions G m ε p k q x / (invariant ε q x - w) := by
  simp only [line, triple, fermions, invariant, div_div]
  rw [show pole ε (Q (four x q)) - w = pole ε (Q (four x q) - w) by
    simp only [pole, ofReal_sub]; ring]

theorem numerator_cont (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    Continuous (Function.uncurry (numerator G m p k)) := by
  have ha := (project G m p k).continuous_of_finiteDimensional
  have hc := (contract G).continuous_of_finiteDimensional
  have h4 : Continuous (fun t : Space × ℝ => four t.2 t.1) := four_cont.comp continuous_swap
  unfold Function.uncurry numerator triangle photonNumerator
  apply ha.comp
  apply continuous_pi
  intro i
  apply hc.comp
  simp only [fermion, slash, Pi.sub_apply]
  fun_prop

theorem fermions_meas (G : Fin 4 → SpinMatrix n) (m ε : ℝ) (p k : Spacetime) :
    Measurable (Function.uncurry (fermions G m ε p k)) := by
  have h4 : Continuous (fun t : Space × ℝ => four t.2 t.1) := four_cont.comp continuous_swap
  unfold Function.uncurry fermions
  apply (numerator_cont G m p k).measurable.div
  simp only [pole, Q_apply, Pi.sub_apply]
  apply Continuous.measurable
  fun_prop

private theorem fermion_bound (hε : 0 < ε) (p : Spacetime) (q : Space) (m : ℝ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ,
      1 + x^2 ≤ C * ‖pole ε (Q (p-four x q)-m^2)‖ := by
  let H := (p 0)^2 + (magnitude (q - space p) + m^2)
  have pos := magnitude_nonneg (q - space p)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨2 + (1+2*H)/ε, by positivity, ?_⟩
  intro x
  have e : Q (p-four x q) = Q (four x q-p) := by
    simp only [Q_apply, Pi.sub_apply]
    ring
  rw [e, four_sub, minkowski, sub_sub, pole, ofReal_sub, ofReal_pow]
  exact real_bound hε hH le_rfl x

theorem fermions_bound (G : Fin 4 → SpinMatrix n) (m : ℝ) (hε : 0 < ε)
    (p k : Spacetime) (q : Space) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, ‖fermions G m ε p k q x‖ ≤ C / (1+x^2) := by
  obtain ⟨c,hc,l⟩ := fermion_bound hε p q m
  obtain ⟨d,hd,r⟩ := fermion_bound hε k q m
  obtain ⟨a,b,e,h⟩ := time_quadratic G m p k 0 q
  let K := ‖a‖+‖b‖+‖e‖
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K*c*d,by positivity,?_⟩
  intro x
  have u : 0 < 1 + x^2 := by positivity
  have j := (div_le_iff₀' hc).mpr (l x)
  have g := (div_le_iff₀' hd).mpr (r x)
  have pol : numerator G m p k q x = a + b*x + e*(x : ℂ)^2 := by
    simpa only [real_time, zero_add, numerator] using h x
  simp only [fermions, norm_div, norm_mul, pol]
  calc
    _ ≤ K*(1+x^2) / ((1+x^2)/c*((1+x^2)/d)) :=
      div_le_div₀ (by positivity) (by simpa [K] using poly_estimate a b e x)
        (by positivity) (mul_le_mul j g (by positivity) (norm_nonneg _))
    _ = _ := by field_simp

end Zitter.Dressed
