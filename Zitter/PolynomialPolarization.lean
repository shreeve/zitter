/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfClassification

/-!
# Polarizing the squared length of a polynomial pair

A polynomial identity in z and its conjugate holds with the two
arguments independent. First fix one real coordinate, then the
other, and use univariate polynomial uniqueness twice.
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

open Polynomial
variable {p p' : Polynomial ℂ}

private theorem real_zero {p : Polynomial ℂ} (e : ∀ s : ℝ, p.eval (s:ℂ) = 0) :
    p = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨s,rfl⟩
  exact (e s).trans eval_zero.symm

private theorem vary_coordinates (p p' a b : Polynomial ℂ) (k : ℕ) (c : ℂ)
    (e : ∀ s : ℝ, (p.map (starRingEnd ℂ)).eval (b.eval (s:ℂ)) * p.eval (a.eval (s:ℂ)) +
      (p'.map (starRingEnd ℂ)).eval (b.eval (s:ℂ)) * p'.eval (a.eval (s:ℂ)) =
      c * (1 + b.eval (s:ℂ) * a.eval (s:ℂ)) ^ k) (s : ℂ) :
    (p.map (starRingEnd ℂ)).eval (b.eval s) * p.eval (a.eval s) +
      (p'.map (starRingEnd ℂ)).eval (b.eval s) * p'.eval (a.eval s) =
      c * (1 + b.eval s * a.eval s) ^ k := by
  let F := (p.map (starRingEnd ℂ)).comp b * p.comp a +
    (p'.map (starRingEnd ℂ)).comp b * p'.comp a - C c * (1 + b*a)^k
  have h : F = 0 := by
    apply real_zero
    intro x
    simp only [F, eval_sub, eval_add, eval_mul, eval_comp, eval_C, eval_pow, eval_one, e x,
      sub_self]
  have w : F.eval s = 0 := by rw [h, eval_zero]
  simpa only [F, eval_sub, eval_add, eval_mul, eval_comp, eval_C, eval_pow, eval_one,
    sub_eq_zero] using w

theorem polynomial_polarization {c : ℂ}
    (h : ∀ z : ℂ, star (p.eval z) * p.eval z + star (p'.eval z) * p'.eval z =
      c * (1 + star z * z) ^ k) (u v : ℂ) :
    star (p.eval u) * p.eval v + star (p'.eval u) * p'.eval v =
      c * (1 + star u * v) ^ k := by
  let conj := starRingEnd ℂ
  let D (z w : ℂ) := (p.map conj).eval w * p.eval z +
    (p'.map conj).eval w * p'.eval z = c * (1+w*z)^k
  have diag (z : ℂ) : D z (star z) := by
    unfold D conj
    rw [Complex.star_def, eval_map_apply, eval_map_apply]
    exact h z
  have first (t : ℝ) (s : ℂ) : D (s + Complex.I*t) (s - Complex.I*t) := by
    have e (x : ℝ) : D
        ((X + C (Complex.I*t)).eval (x:ℂ)) ((X - C (Complex.I*t)).eval (x:ℂ)) := by
      simp only [eval_add, eval_sub, eval_X, eval_C]
      have E : (x:ℂ) - Complex.I*t = star ((x:ℂ) + Complex.I*t) := by simp [sub_eq_add_neg]
      rw [E]
      exact diag _
    simpa only [D, conj, eval_add, eval_sub, eval_X, eval_C] using
      vary_coordinates p p' (X + C (Complex.I*t)) (X - C (Complex.I*t)) k c e s
  have second (s t : ℂ) : D (s + Complex.I*t) (s - Complex.I*t) := by
    have e (x : ℝ) : D
        ((C s + C Complex.I * X).eval (x:ℂ)) ((C s - C Complex.I * X).eval (x:ℂ)) := by
      simpa only [eval_add, eval_sub, eval_mul, eval_X, eval_C] using first x s
    simpa only [D, conj, eval_add, eval_sub, eval_mul, eval_X, eval_C] using
      vary_coordinates p p' (C s + C Complex.I * X) (C s - C Complex.I * X) k c e t
  have e : D v (star u) := by
    have w := second ((v+star u)/2) ((v-star u)/(2*Complex.I))
    rw [show (v+star u)/2 + Complex.I*((v-star u)/(2*Complex.I)) = v by field_simp; ring,
      show (v+star u)/2 - Complex.I*((v-star u)/(2*Complex.I)) = star u by field_simp; ring] at w
    exact w
  unfold D conj at e
  rw [Complex.star_def, eval_map_apply, eval_map_apply] at e
  exact e

end Zitter.SelfField
