/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfOrbit

/-!
# Phase change around a Hopf circle

The derivatives of the frame supply three units. The prescribed
potential supplies g. A factor √(1+r²) removes the remaining real
part of the derivative, leaving pure phase rotation at rate g − 3.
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

theorem hopf_potential_along (hq : q ≠ 0) (g : ℝ) (x : Spacetime) :
    ∑ i : Fin 3, lossAxis x i.succ * (q * hopfPotential q g x i.succ) = g := by
  have e (i : Fin 3) :
      lossAxis x i.succ * (q * hopfPotential q g x i.succ) =
        g / lossDen x ^ 2 * lossAxis x i.succ ^ 2 := by
    simp only [hopfPotential, lossPotential, Pi.smul_apply, smul_eq_mul]
    have p := lossDen_pos x
    field_simp
  simp only [e, ← Finset.mul_sum, lossAxis_length]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (lossDen_pos _).ne')

private theorem along_kinetic (hq : q ≠ 0) (g : ℝ) (x : Spacetime) (ψ : Spinor)
    (j : Fin 4) :
    ∑ i, (lossAxis x i.succ : ℂ) * pauliMomentum q (hopfPotential q g) ψ i x j =
      Complex.I * fderiv ℝ ψ x (lossAxis x) j + g * ψ x j := by
  have n : lossAxis x = ∑ i : Fin 3, lossAxis x i.succ • basis i.succ := by
    have w : lossAxis x = ∑ i, lossAxis x i • basis i := pi_eq_sum_univ' _
    rwa [Fin.sum_univ_succ, show lossAxis x 0 = 0 by rfl, zero_smul, zero_add] at w
  conv_rhs =>
    lhs
    rhs
    rw [n, map_sum, Finset.sum_apply]
  have k : (g : ℂ) = ∑ i : Fin 3, ((lossAxis x i.succ *
      (q * hopfPotential q g x i.succ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, hopf_potential_along hq]
  conv_rhs => rhs; lhs; rw [k]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have b : η i.succ = -1 := by fin_cases i <;> rfl
  simp only [pauliMomentum, kineticColumn, b, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Complex.real_smul, map_smul, firstD]
  push_cast
  ring

theorem hopf_velocity
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    {j : Fin 4} (hj : j = 0 ∨ j = 2) (ht : x 0 = t) :
    fderiv ℝ (spinComponents ψ) x (lossAxis x) j =
      (↑(g-3) * Complex.I - x 3) * spinComponents ψ x j := by
  have e := hopf_parallel (hψ.of_le (by decide)) zero (hopf_spin_alignment hq hg hψ zero hi)
    hj (fun i => x i.succ)
  dsimp only at e
  rw [← ht, slice_space, along_kinetic hq] at e
  apply mul_left_cancel₀ Complex.I_ne_zero
  push_cast
  linear_combination e - (g - 3 : ℂ) * spinComponents ψ x j * Complex.I_mul_I

theorem orbit_radius {y : ℝ → Spacetime} {s : ℝ}
    (d : HasDerivAt y (lossAxis (y s)) s) :
    HasDerivAt (fun r => Real.sqrt (lossDen (y r)))
      (y s 3 * Real.sqrt (lossDen (y s))) s := by
  have k := hasDerivAt_pi.mp d
  have h : HasDerivAt (fun r => lossDen (y r)) (2 * y s 3 * lossDen (y s)) s := by
    convert ((((k 1).pow 2).add ((k 2).pow 2)).add ((k 3).pow 2)).const_add 1 using 1
    · rfl
    simp [lossDen, lossAxis]
    ring
  have p := lossDen_pos (y s)
  convert h.sqrt p.ne' using 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt p.le]

end Zitter.SelfField
