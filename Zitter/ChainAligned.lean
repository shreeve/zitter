/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPositive

/-!
# A positive dispersion integral at every order for one loop mass

Any number of copies of the same loop, with any allowed internal
mass. The raw integrand needs both signs at power two and higher.
The aligned integral has condition number exactly one. The threshold
and strictly positive normalization are checked independently.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d c x α : ℝ}

/-- Any allowed single lepton mass, with positive normalization c.
The normalization for a unit-charge species is α/(3π). -/
theorem sign_free_pair (hd : d ∈ Ioc (0 : ℝ) 1) (hc : 0 < c)
    (n : ℕ) (hx : 0 < x) :
    let g := aligned (fun u => c * pair d u) (d/4) n x
    IntegrableOn g (Icc 0 1) ∧ (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ g v) ∧
      (∫ v in Icc (0 : ℝ) 1, g v) = (c * vpLog (d*x))^(n+1) ∧
      variation g = (c * vpLog (d*x))^(n+1) := by
  let f (v : ℝ) := c * pair d v
  let K := c * (2 + 2 * √(4/d))
  have h := hd.1
  have b (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : |f v| ≤ K := by
    unfold f
    rw [abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left ((pair_bound h hv.1).trans
      (le_add_of_nonneg_right (by positivity))) hc.le
  have m (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      |f u - f v| ≤ K * √|u - v| := by
    unfold f K
    rw [← mul_sub,abs_mul,abs_of_pos hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pair_modulus h hu.1 hv.1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sqrt_nonneg _))) hc.le
  have e : (∫ v in Icc (0 : ℝ) 1, f v / (v + 1/x)) = c * vpLog (d*x) := by
    simp only [f,mul_div_assoc,integral_const_mul,pair_dispersion hd hx]
  have ord (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) (d/4)) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) (d/4))
      (le : u ≤ v) (t : ℝ) (ht : t ∈ Icc (-u) (1 - v)) :
      f (v+t) * t / f v ≤ f (u+t) * t / f u := by
    simp only [f,mul_assoc,mul_div_mul_left _ _ hc.ne']
    exact pair_order h hu hv le ht
  have a := sign_free (f := f) (continuous_const.mul (continuous_pair d)) (by unfold K; positivity)
    b m (show d/4 ∈ Ioc (0 : ℝ) 1 from ⟨by positivity,by linarith [hd.2]⟩)
    (fun _ hv => mul_nonneg hc.le (pair_nonneg h hv.1)) (fun _ hv => mul_pos hc (pair_pos h hv))
    (fun v _ hv => by unfold f; rw [(pair_ends h).2 v hv,mul_zero]) ord n hx
  rw [e] at a
  exact a

/-- Same propagator target as the electron-only diagrams. The
integral of the absolute value equals the strictly positive answer. -/
theorem electron_condition_one (hα : 0 < α) (n : ℕ) (hx : 0 < x) :
    let g := aligned (combined electron α) (1/4) n x
    (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ g v) ∧
      (∫ v in Icc (0 : ℝ) 1, g v) = response electron α x ^ (n+1) ∧
      variation g / |response electron α x ^ (n+1)| = 1 := by
  have a := sign_free_pair (by norm_num : (1:ℝ) ∈ Ioc (0:ℝ) 1)
    (show 0 < α/(3*π) by positivity) n hx
  have f : combined electron α = fun u => α/(3*π) * pair 1 u := by
    ext u
    change (∑ _i : Fin 1, α/(3*π) * pair 1 u) = _
    rw [Fin.sum_univ_one]
  have e : response electron α x = α/(3*π) * vpLog (1*x) := by
    change (∑ _i : Fin 1, α/(3*π) * vpLog (1*x)) = _
    rw [Fin.sum_univ_one]
  have p := pow_pos (response_pos electron hα hx) (n+1)
  dsimp only at a ⊢
  rw [f,abs_of_pos p, e,a.2.2.2]
  rw [e] at p
  exact ⟨a.2.1,a.2.2.1,div_self p.ne'⟩

end Cut

end Zitter.BubbleChain
