/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalTriangle

/-!
# Interchange the real energy and Feynman parameter integrals

At fixed three-momentum and ε > 0 the energy tail is dominated uniformly
on the whole parameter square. The proof is on the original real axis,
before the shift or any use of Cauchy's theorem.
-/

noncomputable section
namespace Zitter.Causal
open Complex MeasureTheory Vertex Filter

variable {n : ℕ} {m ε : ℝ} {p k : Spacetime}

def numerator (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) (q : Space) (x : ℝ) :=
  project G m p k (triangle G m p k (four x q))

def line (G : Fin 4 → SpinMatrix n) (m w ε : ℝ) (p k : Spacetime) (q : Space) (x : ℝ) :=
  numerator G m p k q x / triple m w ε p k (four x q)

def weighted (G : Fin 4 → SpinMatrix n) (m w ε : ℝ) (p k : Spacetime) (q : Space)
    (u : Param) (x : ℝ) :=
  2 * (u.2 : ℂ) * numerator G m p k q x / combined m w ε p k (four x q) u ^ 3

theorem ae_square {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∀ᵐ a ∂area.prod μ, a.1 ∈ square :=
  Measure.quasiMeasurePreserving_fst.ae in_square

def energySq (m w : ℝ) (p k : Spacetime) (q : Space) (u : Param) :=
  magnitude (q - space (translation p k u)) + delta m (Q (k-p)) w u

theorem energy_denom (m w ε : ℝ) (p k : Spacetime) (q : Space) (u : Param) (x : ℝ) :
    combined m w ε p k (four x q) u =
      ((x - translation p k u 0 : ℝ) : ℂ)^2 - energySq m w p k q u + ε*I := by
  rw [combined, four_sub, minkowski, pole, energySq, sub_sub, ofReal_sub, ofReal_pow]

private theorem weighted_int (G : Fin 4 → SpinMatrix n) (m w : ℝ) (p k : Spacetime)
    (q : Space) (hε : 0 < ε) :
    Integrable (Function.uncurry (weighted G m w ε p k q)) (area.prod volume) := by
  obtain ⟨a,b,c,h⟩ := time_quadratic G m p k 0 q
  have poly (x : ℝ) : numerator G m p k q x = a + b*x + c*(x : ℂ)^2 := by
    simpa only [real_time, zero_add, numerator] using h x
  let f := fun u => (translation p k u 0)^2 + energySq m w p k q u
  have hc : Continuous f := by unfold f energySq; fun_prop
  obtain ⟨H,hH⟩ := compact_square.exists_bound_of_continuousOn hc.continuousOn
  let C := 2 + (1+2*|H|)/ε
  let K := 2 * (‖a‖+‖b‖+‖c‖)
  have hC : 0 < C := by unfold C; positivity
  have meas : Measurable (Function.uncurry (weighted G m w ε p k q)) := by
    unfold Function.uncurry weighted
    simp only [energy_denom, energySq, poly]
    fun_prop
  refine ((integrable_inv_one_add_sq.const_mul (K*C^3)).comp_snd area).mono'
    meas.aestronglyMeasurable ?_
  filter_upwards [ae_square (volume : Measure ℝ)] with s hs
  obtain ⟨u,x⟩ := s
  change u ∈ square at hs
  simp only [Function.uncurry, weighted, energy_denom]
  have d : (translation p k u 0)^2 + energySq m w p k q u ≤ |H| :=
    (le_abs_self (f u)).trans ((hH u hs).trans (le_abs_self H))
  apply propagator_bound hC _ (real_bound hε (abs_nonneg H) d x)
  rw [poly, norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_nonneg hs.2.1,
    show K = 2*(‖a‖+‖b‖+‖c‖) from rfl, mul_assoc 2 (‖a‖+‖b‖+‖c‖)]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hs.2.2)
    (by simpa using poly_estimate a b c x) (norm_nonneg _) (by norm_num)

/-- Fubini for the unrotated single-mass energy integral. No UV claim
about the remaining spatial integral is made at this stage. -/
theorem line_formula (G : Fin 4 → SpinMatrix n) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
    (hε : 0 < ε) (w : ℝ) (q : Space) :
    Integrable (line G m w ε p k q) ∧
    Integrable (fun u => ∫ x, weighted G m w ε p k q u x) area ∧
    (∫ x, line G m w ε p k q x) = ∫ u, ∫ x, weighted G m w ε p k q u x ∂volume ∂area := by
  have h := weighted_int G m w p k q hε
  have e : line G m w ε p k q = fun x => ∫ u, weighted G m w ε p k q u x ∂area := by
    funext x
    have a := congrArg (fun z => z * numerator G m p k q x) (combine hp hk hε w (four x q))
    simp only [← integral_mul_const, div_mul_eq_mul_div, one_mul] at a
    exact a.symm
  rw [e]
  exact ⟨h.integral_prod_right, h.integral_prod_left, (integral_integral_swap h).symm⟩

end Zitter.Causal
