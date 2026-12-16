/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BreitProjector

/-!
# The regulated vertex read with charge and spin amplitudes

Use the standard QED vertex rule, real loop energy first, e² = 4πα
and one ultraviolet subtraction. Form the difference of the transverse
and charge responses pointwise. Neither a trace projector nor form
factors enter the definition. The magnetic interpretation uses the
usual Breit normalization and unit electric charge at zero transfer.
-/

noncomputable section
namespace Zitter.Breit
open Vertex Causal Dressed Filter Topology MeasureTheory

variable {m b α M : ℝ}

/-- Charge and spin amplitudes of the real-energy vertex with an
arbitrary photon function P. V is a squared-mass increment. -/
def sample (P : ℂ → ℂ) (m b V ε : ℝ) (q : Space) (x : ℝ) :=
  let l := four x q
  let z := pole ε (Q l)
  let p := breit m (-b)
  let k := breit m b
  excess m b ((P z - P (z - V)) • triangle γhatUp m p k l) /
    (pole ε (Q (p-l)-m^2) * pole ε (Q (k-l)-m^2))

/-- QED normalization, with the causal real-energy integral taken first. -/
def reading (P : ℂ → ℂ) (m b V α ε : ℝ) :=
  (4*Real.pi*α) / (2*Real.pi)^4 * (∫ q, ∫ x, sample P m b V ε q x).im

/-- Arbitrary complex charge and longitudinal terms drop out of the
spin-minus-charge observable at each momentum. -/
theorem measured_ward (hm : 0 < m) (hb : 0 < b) (l : Spacetime)
    (a c : ℂ) (X : Matrices) :
    excess m b (X + a • γhatUp +
      c • longitudinal γhatUp m (breit m (-b)) (breit m b) l) = excess m b X := by
  have ht : Q (breit m b - breit m (-b)) < 0 := by
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hb)
  rw [← read_currents hm hb, ← read_currents hm hb, ← gammaOf_standard]
  exact complex_ward (standard_relativistic m) hm.ne'
    (breit_shell _ _) (breit_shell _ _) (by decide) ht l a c X

theorem sample_eq (hm : 0 < m) (hb : 0 < b) (P : ℂ → ℂ) (V ε : ℝ)
    (q : Space) (x : ℝ) :
    sample P m b V ε q x = inserted P V γhatUp m ε (breit m (-b)) (breit m b) q x := by
  simp only [sample, ← read_currents hm hb, map_smul, smul_eq_mul,
    inserted, invariant, fermions, numerator]
  ring

theorem reading_eq (hm : 0 < m) (hb : 0 < b) (P : ℂ → ℂ) (V α ε : ℝ) :
    reading P m b V α ε = diagram P V γhatUp m α ε (breit m (-b)) (breit m b) := by
  simp only [reading, sample_eq hm hb, diagram]

/-- At b > 0 give the photon mass b and the heavy copy mass
squared b² + m⁴/b². The transfer is -4b². -/
def single (m b α : ℝ) :=
  reading (fun z => 1 / (z - (b:ℂ)^2)) m b (m^4/b^2) α

private theorem single_eq (hm : 0 < m) (hb : 0 < b) (α ε : ℝ) :
    single m b α ε =
      amplitude γhatUp m (4*Real.pi*α) (b^2/m^2*m^2) ((b^2/m^2+m^2/b^2)*m^2) ε
        (breit m (-b)) (breit m b) := by
  rw [single, reading_eq hm hb, show b^2/m^2*m^2 = b^2 by field_simp,
    show (b^2/m^2+m^2/b^2)*m^2 = m^4/b^2 + b^2 by field_simp; ring]
  simp only [diagram, inserted, amplitude, realEnergy, line_eq, Complex.ofReal_add,
    Complex.ofReal_pow, sub_add_eq_sub_sub, mul_sub, mul_one_div]

private theorem single_boundary (hm : 0 < m) (hb : 0 < b) (hα : 0 ≤ α) :
    Tendsto (single m b α) (𝓝[>] 0)
      (𝓝 (boundary γhatUp m α (b^2/m^2) (m^2/b^2) (breit m (-b)) (breit m b))) := by
  have ht : Q (breit m b - breit m (-b)) < 0 := by
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hb)
  have a := feynman_vertex (standard_relativistic m) hm
    (breit_shell m (-b)) (breit_shell m b) (by decide) ht
    (show 0 ≤ 4*Real.pi*α by positivity) (show 0 < b^2/m^2*m^2 by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ m^2/b^2 by positivity))
      (sq_nonneg m))
  rw [gammaOf_standard] at a
  rw [boundary, a.limUnder_eq]
  exact a.congr' (Eventually.of_forall fun ε => (single_eq hm hb α ε).symm)

/-- The two successive limits of explicit spin and charge readings
exist, and a wrong coefficient cannot satisfy the same prescription. -/
theorem schwinger_reading_iff (hm : 0 < m) (hα : 0 ≤ α) (a : ℝ) :
    (∃ F : ℝ → ℝ, (∀ᶠ b in 𝓝[>] (0 : ℝ),
      Tendsto (single m b α) (𝓝[>] 0) (𝓝 (F b))) ∧
      Tendsto F (𝓝[>] 0) (𝓝 a)) ↔ a = α/(2*Real.pi) := by
  rw [← schwinger_causal hm hα]
  constructor
  · rintro ⟨F,l,f⟩
    apply f.congr'
    filter_upwards [l, self_mem_nhdsWithin] with b h hb
    exact tendsto_nhds_unique h (single_boundary hm hb hα)
  intro h
  refine ⟨_,?_,h⟩
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact single_boundary hm hb hα

/-- Use the analytic continuation of the Euclidean polarization
loop. The spin and charge observable gives the same unique two-loop
contribution for all positive internal and external masses. -/
theorem nested_reading_iff (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α)
    {A : ℝ → ℝ} (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    (∃ (P : ℂ → ℂ) (F : ℝ → ℝ), Continues (inner γhatUp M α) P ∧
      (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (reading P m b (A b*m^2) α)
        (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 a)) ↔
        a = (α/Real.pi)^2 * ElectronLoop.lepton ((m/M)^2) := by
  rw [← shift_iff hm hM hα uv]
  unfold IsShift
  refine exists_congr fun P => exists_congr fun F => and_congr_right fun _ =>
    and_congr_left fun _ => eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have e := funext (reading_eq hm (b := b) hb P (A b*m^2) α)
  rw [e]

end Zitter.Breit
