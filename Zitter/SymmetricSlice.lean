/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SymmetricPowers

/-!
# An affine restriction for every symmetric polynomial through degree five

Symmetry and degree are Mathlib predicates on the polynomial itself.
No assumption about its expression in elementary symmetric functions
or about a choice of coefficients enters the result.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open MvPolynomial
private abbrev Potential := MvPolynomial (Fin 3) ℝ
variable {V : Potential}

private theorem permute (h : V.IsSymmetric) (x : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) :
    eval (x ∘ e) V = eval x V := by
  rw [← eval_rename, h e]

private theorem swap_left (h : V.IsSymmetric) (x y z : ℝ) :
    eval ![y, x, z] V = eval ![x, y, z] V := by
  have e : ![x, y, z] ∘ Equiv.swap (0:Fin 3) 1 = ![y, x, z] := by
    funext i
    fin_cases i <;> rfl
  rw [← e, permute h]

private theorem swap_right (h : V.IsSymmetric) (x y z : ℝ) :
    eval ![x, z, y] V = eval ![x, y, z] V := by
  have e : ![x, y, z] ∘ Equiv.swap (1:Fin 3) 2 = ![x, z, y] := by
    funext i
    fin_cases i <;> rfl
  rw [← e, permute h]

private theorem sym_eval (h : V.IsSymmetric) (x y z : ℝ) :
    eval ![x, y, z] V + eval ![y, x, z] V + eval ![x, z, y] V +
      eval ![z, y, x] V + eval ![y, z, x] V + eval ![z, x, y] V = 6 * eval ![x, y, z] V := by
  rw [swap_left h y z x, swap_right h y x z, swap_left h x z y, swap_left h x y z,
      swap_right h x y z]
  ring

private theorem monomial_eval (x y z a : ℝ) (d : Fin 3 →₀ ℕ) :
    eval ![x, y, z] (monomial d a) = a * (x ^ (d 0) * y ^ (d 1) * z ^ (d 2)) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  rfl

/-- For any symmetric real polynomial of degree at most five, fixing the
first two elementary symmetric functions leaves an affine function of the
product. This includes zero polynomials and empty level sets. -/
theorem symmetric_five (hs : V.IsSymmetric) (hd : V.totalDegree ≤ 5) (s p : ℝ) :
    ∃ a b : ℝ, ∀ x y z : ℝ, x + y + z = s → x * y + y * z + z * x = p →
      eval ![x, y, z] V = a + b * (x * y * z) := by
  have bound (d : Fin 3 →₀ ℕ) (h : d ∈ V.support) : d 0 + d 1 + d 2 ≤ 5 := by
    have hl := (le_totalDegree h).trans hd
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hl
  choose a b h using fun d h => symmetric_monomial s p (bound d h)
  refine ⟨(∑ d ∈ V.support.attach, V.coeff d.val * a d.val d.property) / 6,
    (∑ d ∈ V.support.attach, V.coeff d.val * b d.val d.property) / 6, ?_⟩
  intro x y z h₁ h₂
  suffices h' : 6 * eval ![x, y, z] V =
      (∑ d ∈ V.support.attach, V.coeff d.val * a d.val d.property) +
      (∑ d ∈ V.support.attach, V.coeff d.val * b d.val d.property) * (x * y * z) by
    linarith only [h']
  rw [← sym_eval hs]
  have e (v : Fin 3 → ℝ) : eval v V =
      ∑ d ∈ V.support.attach, eval v (monomial d.val (V.coeff d.val)) := by
    rw [← map_sum, Finset.sum_attach V.support (fun d => monomial d (V.coeff d)), ← V.as_sum]
  simp only [e, monomial_eval, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  linear_combination V.coeff d.val * h d.val d.property x y z h₁ h₂

end Zitter.Spectroscopy
