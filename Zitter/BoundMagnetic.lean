/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMeasure

/-!
# Weak magnetic splitting of the bound electron from minimal coupling
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField

/-- The vector potential multiplied by the electron charge. Parameter b = |e| B.
The Hamiltonian subtracts alpha dotted with this vector. -/
def uniform (b : ℝ) (x : Position) : Position :=
  WithLp.toLp 2 ![b / 2 * x 1, -(b / 2) * x 0, 0]

/-- The field dependence follows from the same Hamiltonian as the eigenvalue equation. -/
theorem field_difference (m v b : ℝ) (x : Position) (u : Column) (D : Fin 3 → Column) :
    staticHamiltonian m 1 v (uniform b x) u D - staticHamiltonian m 1 v 0 u D =
      (b / 2) • momentZ x u := by
  simp [staticHamiltonian, staticAction, uniform, momentZ, Fin.sum_univ_three]
  module

/-- A Cartesian gradient, used only on a difference of Hamiltonians in which it cancels. -/
def differential (ψ : Position → Column) (x : Position) (i : Fin 3) : Column :=
  deriv (fun t : ℝ => ψ (x + t • axis i)) 0

/-- Perturbation on a fixed zero-field state. This is first-order magnetic response.
There is no assumption that the state at nonzero field has the unperturbed shape. -/
def shift (m b : ℝ) (V : ℝ → ℝ) (ψ : Position → Column) : ℝ :=
  (∫ x, (star (ψ x) ⬝ᵥ (staticHamiltonian m 1 (V ‖x‖) (uniform b x) (ψ x) (differential ψ x) -
    staticHamiltonian m 1 (V ‖x‖) 0 (ψ x) (differential ψ x))).re) / probability ψ

theorem shift_eq (m b : ℝ) (V : ℝ → ℝ) (ψ : Position → Column) :
    shift m b V ψ = (b / 2) * (∫ x, axial ψ x) / probability ψ := by
  simp_rw [shift, field_difference, dotProduct_smul]
  simp [Complex.real_smul, Complex.mul_re, axial, integral_const_mul]

/-- The positive electron g convention, from the first-order spin splitting per
Bohr magneton times the applied field. For a physical readout b and m must be nonzero. -/
def readout (m b : ℝ) (V P Q : ℝ → ℝ) : ℝ :=
  (shift m b V (spinor P Q spinUp) - shift m b V (spinor P Q spinDn)) / (b / (2 * m))

variable {m E b a : ℝ} {V P Q : ℝ → ℝ}

/-- Cartesian to radial readout, with finite integrals and strictly positive divisors. -/
theorem Radial.readout_eq (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (hm : 0 < m) (hb : b ≠ 0) : readout m b V P Q = response m P Q := by
  have w := h.weight_pos d l
  obtain ⟨up, dn⟩ := h.axial_integrals l
  rw [readout, shift_eq, shift_eq, (probability_eq P Q).1, (probability_eq P Q).2,
    up, dn, response]
  have := Real.pi_pos
  field_simp
  ring

/-- No field means no splitting. Division by zero would not measure g. -/
theorem no_field (m : ℝ) (V P Q : ℝ → ℝ) : readout m 0 V P Q = 0 := by
  simp [readout]

/-- Define the admissible energy set directly by the Cartesian Dirac equation. -/
def levels (m : ℝ) (V : ℝ → ℝ) : Set ℝ :=
  {E | -m < E ∧ ∃ P Q, Eigen m E V (spinor P Q spinUp) ∧ Regular P Q}

theorem least_cartesian (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    IsLeast (levels m (point a)) (m * root a) := by
  simpa only [levels, eigen_iff_radial] using least_level hm ha hu

/-- For every lowest state of the Cartesian problem in this sector, the g value
is forced. Neither the energy, a radial shape nor any spin splitting is an input. -/
theorem bound_electron (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hb : b ≠ 0)
    (hE : IsLeast (levels m (point a)) E) (d : Regular P Q)
    (h : Eigen m E (point a) (spinor P Q spinUp)) :
    E = m * root a ∧ Eigen m E (point a) (spinor P Q spinDn) ∧
    0 < probability (spinor P Q spinUp) ∧
    (∫ x, coupling (spinor P Q spinUp) (spinor P Q spinDn) x) = 0 ∧
    (∫ x, coupling (spinor P Q spinDn) (spinor P Q spinUp) x) = 0 ∧
    readout m b (point a) P Q = (2 / 3) * (1 + 2 * √(1 - a ^ 2)) := by
  have e := hE.unique (least_cartesian hm ha hu)
  subst E
  have t := h.radial
  have l := t.floor_localized d hm ha hu
  have prob : 0 < probability (spinor P Q spinUp) := by
    rw [(probability_eq P Q).1]
    exact mul_pos (by positivity) (t.weight_pos d l)
  have n := t.no_mixing l
  exact ⟨rfl, t.eigen upper_down, prob, n.1, n.2,
    (t.readout_eq d l hm hb).trans (t.ground_g d hm ha hu)⟩

/-- There is a regular state at the least energy with this nonzero response. -/
theorem exists_lowest (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hb : b ≠ 0) :
    ∃ E P Q, IsLeast (levels m (point a)) E ∧ Regular P Q ∧
      Eigen m E (point a) (spinor P Q spinUp) ∧
      readout m b (point a) P Q = diracG a ∧ 0 < diracG a ∧ diracG a < 2 := by
  have e := least_cartesian hm ha hu
  have d := ground_regular hm ha hu
  have h := (ground_radial m ha hu).eigen upper_up
  refine ⟨_, _, _, e, d, h, (bound_electron hm ha hu hb e d h).2.2.2.2.2, ?_, ?_⟩
  · unfold diracG root
    positivity
  · unfold diracG
    linarith [root_lt_one ha hu]

end Zitter.BoundElectron
