/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarGlobal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Recurrences for the Taylor coefficients of a stationary sheet

The source reconstructs the higher derivatives of the two potentials
from squared amplitudes. The ordinary Leibniz rule below computes
actual derivatives, without assuming a convergent Taylor expansion.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q : ℝ} {u : ℝ → State}

theorem planar_regular_all (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y)
    (n : ℕ) : ContDiff ℝ n u := by
  have h : Differentiable ℝ u := fun x => (d x).differentiableAt
  induction n with
  | zero => simpa using h.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨h,fun e => ?_,?_⟩
    · simp at e
    rw [show deriv u = planarSystem m q ∘ u from funext fun x => (d x).deriv]
    exact (planar_smooth m q n).comp ih

/-- Product rule for two sequences of actual derivatives at the same point. -/
def leibnizPair (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n + 1), n.choose i * a i * b (n - i)

/-- At order zero this is multiplication. The next order also sees
the derivatives, even when one of the values vanishes. -/
theorem leibnizPair_examples :
    leibnizPair (fun n => n) (fun _ => 1) 0 = 0 ∧
    leibnizPair (fun n => n) (fun _ => 1) 1 = 1 := by
  norm_num [leibnizPair, Finset.sum_range_succ]

/-- Ordinary spatial derivatives of the number density at the central plane. -/
def sheetDensity (u : ℝ → State) (n : ℕ) : ℝ :=
  iteratedDeriv n (fun x => (u x 0 ^ 2 + u x 1 ^ 2) / 2) 0

/-- The coupled system determines the density derivatives recursively. -/
theorem planar_recurrence (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let Z := fun (i : Fin 6) (n : ℕ) => iteratedDeriv n (fun x => u x i) 0
    (∀ i, Z i 0 = u 0 i) ∧ Z 2 1 = u 0 4 ∧ Z 3 1 = u 0 5 ∧
    (∀ n, Z 0 (n+1) = m * Z 0 n - leibnizPair (Z 3) (Z 1) n) ∧
    (∀ n, Z 1 (n+1) = leibnizPair (Z 2) (Z 0) n - m * Z 1 n) ∧
    (∀ n, Z 2 (n+2) = q^2 * leibnizPair (Z 1) (Z 1) n) ∧
    (∀ n, Z 3 (n+2) = q^2 * leibnizPair (Z 0) (Z 0) n) ∧
    (∀ n, sheetDensity u n =
      (leibnizPair (Z 0) (Z 0) n + leibnizPair (Z 1) (Z 1) n) / 2) := by
  intro Z
  let F := fun (i : Fin 6) x => u x i
  have s (n : ℕ) i : ContDiffAt ℝ n (F i) 0 :=
    (contDiff_pi.mp (planar_regular_all d n) i).contDiffAt
  have a : deriv (F 0) = fun y => m * F 0 y - F 3 y * F 1 y :=
    funext fun y => (planar_components (d y)).1.deriv
  have b : deriv (F 1) = fun y => F 2 y * F 0 y - m * F 1 y :=
    funext fun y => (planar_components (d y)).2.1.deriv
  have h : deriv (F 2) = F 4 := funext fun y => (planar_components (d y)).2.2.1.deriv
  have k : deriv (F 3) = F 5 := funext fun y => (planar_components (d y)).2.2.2.1.deriv
  have p : deriv (F 4) = fun y => q^2 * (F 1 y * F 1 y) := by
    funext y
    rw [← sq]
    exact (planar_components (d y)).2.2.2.2.1.deriv
  have l : deriv (F 5) = fun y => q^2 * (F 0 y * F 0 y) := by
    funext y
    rw [← sq]
    exact (planar_components (d y)).2.2.2.2.2.deriv
  have mul (n i j) : iteratedDeriv n (fun x => F i x * F j x) 0 =
      leibnizPair (Z i) (Z j) n := iteratedDeriv_fun_mul (s n i) (s n j)
  refine ⟨fun i => by simp [Z],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show Z 2 1 = deriv (F 2) 0 by simp [Z,F],h]
  · rw [show Z 3 1 = deriv (F 3) 0 by simp [Z,F],k]
  · intro n
    change iteratedDeriv (n+1) (F 0) 0 = _
    rw [iteratedDeriv_succ',a,
      iteratedDeriv_fun_sub ((contDiffAt_const (c := m)).mul (s n 0))
      ((s n 3).mul (s n 1)),iteratedDeriv_const_mul_field,mul]
  · intro n
    change iteratedDeriv (n+1) (F 1) 0 = _
    rw [iteratedDeriv_succ',b,iteratedDeriv_fun_sub ((s n 2).mul (s n 0))
      ((contDiffAt_const (c := m)).mul (s n 1)),iteratedDeriv_const_mul_field,mul]
  · intro n
    change iteratedDeriv (n+2) (F 2) 0 = _
    rw [iteratedDeriv_succ',h,iteratedDeriv_succ',p,iteratedDeriv_const_mul_field,mul]
  · intro n
    change iteratedDeriv (n+2) (F 3) 0 = _
    rw [iteratedDeriv_succ',k,iteratedDeriv_succ',l,iteratedDeriv_const_mul_field,mul]
  · intro n
    change iteratedDeriv n (fun x => (F 0 x ^ 2 + F 1 x ^ 2) / 2) 0 = _
    simp only [sq,iteratedDeriv_div_const,iteratedDeriv_fun_add
      ((s n 0).mul (s n 0)) ((s n 1).mul (s n 1)),mul]
end Zitter.SelfField
