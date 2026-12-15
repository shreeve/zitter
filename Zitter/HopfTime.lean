/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfPair

/-!
# The two mass phases leave no extra time dependence

In the prescribed temporal gauge A⁰ = 0 and with zero spatial
action, each component obeys a scalar ordinary differential
equation. Initial values therefore specify the whole solution.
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

private abbrev β₀ := CorrelationCircle.B

theorem hopf_time_entry
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (j : Fin 4) (t : ℝ) (y : Space) :
    ψ (slice t y) j =
      Complex.exp (-Complex.I * m * β₀ j j * t) * ψ (slice 0 y) j := by
  have d := hψ.differentiable (by decide)
  have h (s : ℝ) : HasDerivAt (fun r => ψ (slice r y) j)
      (-Complex.I * m * β₀ j j * ψ (slice s y) j) s := by
    have p : kineticColumn q (hopfPotential q g) ψ 0 (slice s y) =
        (0:ℝ) • ψ (slice s y) + m • β₀.mulVec (ψ (slice s y)) := by
      have k := zero (slice s y)
      rw [zero_smul, zero_add]
      rwa [spatialAction_time eq d, sub_eq_zero] at k
    have e := hasDerivAt_pi.mp (slice_time d s y) j
    rw [rate_velocity p] at e
    convert e using 1
    have a (u : Col) : β₀.mulVec u j = β₀ j j * u j := by
      fin_cases j <;> simp [β₀, CorrelationCircle.B, standardCoeffs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [hopfPotential, lossPotential, lossAxis, Complex.real_smul, a]
    ring
  exact integrate_phase h t

theorem hopf_time_unique {χ : Spinor}
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (ec : DiracMatrixA m 1 q (hopfPotential q g) χ) (hc : ContDiff ℝ 2 χ)
    (zc : ∀ x, spatialAction q (hopfPotential q g) χ x = 0)
    (same : ∀ y, ψ (slice 0 y) = χ (slice 0 y)) : ψ = χ := by
  funext x j
  have h (t : ℝ) (y : Space) : ψ (slice t y) j = χ (slice t y) j := by
    rw [hopf_time_entry eq hψ zero, hopf_time_entry ec hc zc, same]
  simpa only [slice_space] using h (x 0) (fun i => x i.succ)

theorem hopfPair_initial (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ) (ht : x 0 = 0) :
    hopfPair k p p' m x = lossWave 0 (hopfForm k p x) (hopfForm k p' x) x := by
  simp [hopfPair, lossWave, ht]

theorem hopfPair_scalars (k : ℕ) (p p' : Polynomial ℂ) (m : ℝ) (ht : x 0 = 0) :
    hopfScalar (hopfPair k p p' m) 0 x = hopfForm k p x ∧
    hopfScalar (hopfPair k p p' m) 2 x = hopfForm k p' x := by
  simp only [hopfScalar, spinComponents, hopfPair_initial k p p' m ht]
  exact hopfScalar_loss _ _ _

theorem hopfPair_injective {r r' : Polynomial ℂ}
    (hp : p.natDegree ≤ k) (hp' : p'.natDegree ≤ k)
    (hr : r.natDegree ≤ k) (hr' : r'.natDegree ≤ k)
    (e : hopfPair k p p' m = hopfPair k r r' m) : p = r ∧ p' = r' := by
  have h (x : Spacetime) (ht : x 0 = 0) :
      hopfForm k p x = hopfForm k r x ∧ hopfForm k p' x = hopfForm k r' x := by
    obtain ⟨a,b⟩ := hopfPair_scalars k p p' m ht
    rw [e] at a b
    exact ⟨a.symm.trans (hopfPair_scalars _ _ _ _ ht).1,
      b.symm.trans (hopfPair_scalars _ _ _ _ ht).2⟩
  exact ⟨hopfForm_injective (t := 0) hp hr (fun x hx => (h x hx).1),
    hopfForm_injective (t := 0) hp' hr' (fun x hx => (h x hx).2)⟩

end Zitter.SelfField
