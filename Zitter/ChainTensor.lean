/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainSpectrum
import Zitter.DressedMoment

/-!
# Derive the power law by contracting the regulated polarization tensors

Use the same subtracted four-dimensional Euclidean loop as for one
insertion. The diagram input is a chain of such loops with intervening
free photon lines. Contract the photon indices at each step and remove
the common inner regulator. The input has no scalar power, phase-space
density, spacelike magnetic kernel, or large-order approximation.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Vertex Polarization
open scoped RealInnerProductSpace

variable (S : Species) {m t : ℝ} {C : Fin 4 → SpinMatrix 4}

private def unit (i : Fin 4) : FourSpace := EuclideanSpace.single i 1

private theorem contraction (a b : FourSpace) :
    (∑ i, ⟪a,unit i⟫ * ⟪unit i,b⟫) = ⟪a,b⟫ := by
  simp [unit, PiLp.inner_apply, mul_comm]

private theorem metric (a b q : FourSpace) :
    (∑ i, ⟪a,unit i⟫ * transverse (unit i) b q) = transverse a b q := by
  have z (i : Fin 4) : ⟪a,unit i⟫ * transverse (unit i) b q =
      ‖q‖^2 * (⟪a,unit i⟫ * ⟪unit i,b⟫) - (⟪a,unit i⟫ * ⟪unit i,q⟫) * ⟪b,q⟫ := by
    unfold transverse
    ring
  simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, contraction]
  rfl

theorem transverse_product (a b q : FourSpace) :
    (∑ i, transverse a (unit i) q * transverse (unit i) b q) =
      ‖q‖^2 * transverse a b q := by
  have z (i : Fin 4) :
      transverse a (unit i) q * transverse (unit i) b q =
        ‖q‖^2 * (⟪a,unit i⟫ * transverse (unit i) b q) -
          ⟪a,q⟫ * (⟪q,unit i⟫ * transverse (unit i) b q) := by
    rw [transverse, real_inner_comm (unit i) q]
    ring
  have c : transverse q b q = 0 := by
    rw [transverse, real_inner_self_eq_norm_sq, real_inner_comm q b]
    ring
  simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, metric, c, mul_zero, sub_zero]

/-- One chain with n insertions, the two external polarizations a,b and
Euclidean momentum q. Use the standard tensor product rule with one
factor of 1/q² per insertion. U is the common squared-mass spacing in
the regulated loops. For n=0 this is the identity in the photon indices. -/
def contracted (G : Fin 4 → SpinMatrix 4) (m α U : ℝ) (q : FourSpace) :
    ℕ → FourSpace → FourSpace → ℝ
  | 0, a, b => ⟪a,b⟫
  | n+1, a, b =>
    (∑ j, contracted G m α U q n a (unit j) *
      ∑ i, renormalized G (m^2 / S.d i) U α (unit j) b q) / ‖q‖^2

private theorem one_link (h : Relativistic C m) (hm : 0 < m)
    (α : ℝ) (a b q : FourSpace) :
    Tendsto (fun U => ∑ i, renormalized (gammaOf C) (m^2 / S.d i) U α a b q) atTop
      (𝓝 (transverse a b q * response S α (‖q‖^2 / m^2))) := by
  rw [response, Finset.mul_sum]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  have p := (S.bounds i).1
  rw [show S.d i * (‖q‖^2 / m^2) = ‖q‖^2 / (m^2 / S.d i) by field_simp]
  exact polarization_limit h hm.ne' (by positivity) α a b q

/-- Exact transverse tensor for every positive number of links. This one
limit removes the common auxiliary mass spacing in all the subloops. -/
theorem tensor_chain (h : Relativistic C m) (hm : 0 < m)
    (α : ℝ) (q : FourSpace) (hq : q ≠ 0) (n : ℕ) (a b : FourSpace) :
    Tendsto (fun U => contracted S (gammaOf C) m α U q (n+1) a b) atTop
      (𝓝 (transverse a b q / ‖q‖^2 * response S α (‖q‖^2 / m^2) ^ (n+1))) := by
  let R := response S α (‖q‖^2 / m^2)
  have p := norm_pos_iff.mpr hq
  induction n generalizing b with
  | zero =>
    have h₁ (i : Fin 4) := (one_link S h hm α (unit i) b q).const_mul ⟪a,unit i⟫
    have z := (tendsto_finsetSum Finset.univ (fun i _ => h₁ i)).div_const (‖q‖^2)
    have e : (∑ i, ⟪a,unit i⟫ * (transverse (unit i) b q * R)) / ‖q‖^2 =
        transverse a b q / ‖q‖^2 * R ^ (0+1 : ℕ) := by
      simp only [← mul_assoc, ← Finset.sum_mul, metric]
      ring
    simp only [contracted]
    exact e ▸ z
  | succ n ih =>
    have h₁ (i : Fin 4) := (ih (unit i)).mul (one_link S h hm α (unit i) b q)
    have z := (tendsto_finsetSum Finset.univ (fun i _ => h₁ i)).div_const (‖q‖^2)
    have e (i : Fin 4) :
        transverse a (unit i) q / ‖q‖^2 * R^(n+1) * (transverse (unit i) b q * R) =
        transverse a (unit i) q * transverse (unit i) b q * (R^(n+1+1)/‖q‖^2) := by ring
    have u : (∑ i, transverse a (unit i) q / ‖q‖^2 * R^(n+1) *
        (transverse (unit i) b q * R)) / ‖q‖^2 =
        transverse a b q / ‖q‖^2 * R^(n+1+1) := by
      simp only [e, ← Finset.sum_mul, transverse_product]
      field_simp
    unfold R at u
    rw [u] at z
    exact z

/-- The Euclidean scalar read directly from the chain at momentum squared t.
It is used only for t > 0. -/
def euclidean (G : Fin 4 → SpinMatrix 4) (m α : ℝ) (n : ℕ) (t : ℝ) :=
  limUnder atTop (fun U => contracted S G m α U
    (EuclideanSpace.single 1 (√t)) n (unit 0) (unit 0))

theorem euclidean_eq (h : Relativistic C m) (hm : 0 < m)
    (α : ℝ) {n : ℕ} (hn : 0 < n) (ht : 0 < t) :
    euclidean S (gammaOf C) m α n t = response S α (t / m^2) ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let q : FourSpace := EuclideanSpace.single 1 (√t)
  have e : ‖q‖^2 = t := by
    rw [← real_inner_self_eq_norm_sq]
    simp [q, sq_sqrt ht.le]
  have ne : q ≠ 0 := fun h0 => ht.ne (by simpa [h0] using e)
  have r : transverse (unit 0) (unit 0) q = t := by
    rw [transverse, e]
    simp [q, unit, EuclideanSpace.inner_single_left]
  have w := tensor_chain S h hm α q ne k (unit 0) (unit 0)
  rw [r, e, div_self ht.ne', one_mul] at w
  exact w.limUnder_eq

end Zitter.BubbleChain
