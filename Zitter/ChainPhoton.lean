/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainTensor

/-!
# A causal photon line fixed by the Euclidean tensor product

Restore dimensions in the signed dispersion formula. It supplies a
continuation of the actual contracted loops, with a positive mass
threshold and an absolutely convergent inverse moment. Hence it is
unique where the regularized vertex samples it.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Vertex Dressed

variable (S : Species) {m α U ε : ℝ} {n : ℕ} {C : Fin 4 → SpinMatrix 4}
  {p k : Spacetime} {P : ℂ → ℂ}

/-- Squared spectral mass. The inverse coordinate v runs from 0 to 1. -/
def mass (m v : ℝ) := m^2 / v

/-- Spectral multiplier in the convention of the real-energy diagram. -/
def weight (α : ℝ) (n : ℕ) (v : ℝ) := spectrum S α n v / v

/-- A representative of the analytically continued photon line. -/
def line (m α : ℝ) (n : ℕ) := resolvent (volume.restrict (Icc (0 : ℝ) 1))
  (weight S α n) (mass m)

theorem mass_meas (m : ℝ) : Measurable (mass m) := by unfold mass; fun_prop

theorem weight_meas (α : ℝ) (n : ℕ) : Measurable (weight S α n) :=
  (spectral_meas S α n).div measurable_id

theorem mass_floor (m : ℝ) :
    ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), m^2 ≤ mass m v := by
  filter_upwards [Cut.interior_ae] with v hv
  rw [mass, le_div_iff₀ hv.1]
  exact mul_le_of_le_one_right (sq_nonneg _) hv.2.le

theorem inverse_moment (hm : 0 < m) (α : ℝ) (n : ℕ) :
    IntegrableOn (fun v => weight S α n v / mass m v) (Icc 0 1) := by
  refine ((spectral_int S α n).div_const (m^2)).congr ?_
  filter_upwards [Cut.interior_ae] with v hv
  have h := hv.1
  rw [weight, mass]
  field_simp

/-- Analytic continuation for every positive number of insertions follows
from the derived dispersion identity for powers. -/
theorem line_continues (h : Relativistic C m) (hm : 0 < m) (α : ℝ) (hn : 0 < n) :
    Continues (euclidean S (gammaOf C) m α n) (line S m α n) := by
  refine continues_resolvent (weight_meas S α n) (mass_meas m)
    ((mass_floor m).mono fun _ a => (sq_pos_of_pos hm).trans_le a)
    (inverse_moment S hm α n) ?_
  intro t ht
  rw [euclidean_eq S h hm α hn ht, chain_dispersion S α hn (by positivity)]
  refine integral_congr_ae ?_
  filter_upwards [Cut.interior_ae] with v hv
  have b := hv.1
  rw [weight, mass, one_div, inv_div]
  field_simp

/-- The result does not depend on the representative used off the cut. -/
theorem diagram_congr (h : Relativistic C m) (hm : 0 < m) (hn : 0 < n)
    (g : Continues (euclidean S (gammaOf C) m α n) P) (hε : 0 < ε)
    (V : ℝ) (p k : Spacetime) :
    diagram P V (gammaOf C) m α ε p k =
      diagram (line S m α n) V (gammaOf C) m α ε p k := by
  have e := g.unique (line_continues S h hm α hn)
  have j (q : Causal.Space) (x : ℝ) :
      inserted P V (gammaOf C) m ε p k q x =
      inserted (line S m α n) V (gammaOf C) m ε p k q x := by
    have o := invariant_mem hε q x 0
    simp only [Complex.ofReal_zero, sub_zero] at o
    simp only [inserted, e o, e (invariant_mem hε q x V)]
  simp only [diagram, j]

/-- The causal limit is outside the real-energy and three-space integrals.
The auxiliary photon translate is still present at this stage. -/
theorem chain_boundary (h : Relativistic C m) (hm : 0 < m) (hn : 0 < n)
    (g : Continues (euclidean S (gammaOf C) m α n) P) (hα : 0 ≤ α) (hU : 0 ≤ U)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0) :
    Tendsto (fun ε => diagram P (U*m^2) (gammaOf C) m α ε p k)
      (𝓝[>] 0) (𝓝 (Causal.spectrum (volume.restrict (Icc (0 : ℝ) 1))
        (weight S α n) (fun v => 1/v) U (gammaOf C) m α p k)) := by
  have j := diagram_limit h hm (by decide) hp hk ht hα hU
    (weight_meas S α n) (mass_meas m) (sq_pos_of_pos hm)
    (mass_floor m) (inverse_moment S hm α n)
  have e : (fun v => mass m v / m^2) = fun v => 1/v := by
    funext v
    rw [mass, div_right_comm, div_self (by positivity)]
  rw [e] at j
  refine j.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (diagram_congr S h hm hn g hε _ _ _).symm

end Zitter.BubbleChain
