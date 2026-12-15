/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfQuantization

/-!
# A magnetic obstruction independent of gauge

On a single slice where the spatial curvature seen by a charge
vanishes, every finite spatial zero mode vanishes. The potential
itself may be nonzero. In particular this covers q = 0 separately
from the nonzero-charge amplitude classification.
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

/-- Flat spatial connection on one slice. No time equation,
divergence condition, falloff of a or bound on the electric field. -/
theorem magnetic_flat_vacuum (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q a ψ (slice t y) = 0)
    (flat : ∀ y, q * strength a 3 2 (slice t y) = 0 ∧
      q * strength a 1 3 (slice t y) = 0 ∧ q * strength a 2 1 (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (y : Space) :
    ψ (slice t y) = 0 := by
  funext j
  let f (z : Space) := ‖ψ (slice t z) j‖ ^ 2
  have h := (contDiff_pi.mp hψ j).norm_sq ℂ
  have hf : ContDiff ℝ 2 f := h.comp (slice_two t)
  have fi : Integrable f := by
    apply hi.mono' hf.continuous.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ f z from sq_nonneg _)]
    exact component_bound _ j
  have e (z : Space) :
      spatialLaplacian f z = 2 * ∑ i, ‖pauliMomentum q a ψ i (slice t z) j‖ ^ 2 := by
    have k := zero_mode_square ha hψ zero z
    obtain ⟨p,r,s⟩ := flat z
    simp only [p,r,s, zero_smul, add_zero] at k
    unfold f
    rw [component_laplacian ha hψ q, k]
    simp
  have b (z) : spatialLaplacian f z = 0 := by
    apply laplacian_zero hf fi _ z
    intro u
    rw [e]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have p (z : Space) (i : Fin 3) : pd f i z = 0 := by
    have k := b z
    rw [e, mul_eq_zero] at k
    have v := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp (k.resolve_left (by norm_num)) i (Finset.mem_univ i)
    have w : kineticColumn q a ψ i.succ (slice t z) j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp v)
    unfold f
    rw [pd_slice (h.differentiable (by decide))]
    change firstD _ _ _ = 0
    rw [kinetic_component_slope hψ q a, w, mul_zero, Complex.zero_im, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (zero_of_integrable_flat (hf.differentiable (by decide)) fi p y))

theorem nonzero_magnetic_slice (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q a ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) :
    ∃ y, q * strength a 3 2 (slice t y) ≠ 0 ∨ q * strength a 1 3 (slice t y) ≠ 0 ∨
      q * strength a 2 1 (slice t y) ≠ 0 := by
  by_contra! k
  have hi := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  obtain ⟨y, _, hy⟩ := off_axis_density hψ.continuous charge
  apply hy
  rw [magnetic_flat_vacuum ha hψ zero k hi y]
  simp [density_sum_sq]

theorem hopf_double_neg (q g : ℝ) : hopfPotential (-q) (-g) = hopfPotential q g := by
  funext x
  simp only [hopfPotential, lossPotential, neg_mul, neg_div, div_neg, neg_smul, smul_neg,
    neg_neg]

theorem flip_density (u : Col) : waveCurrent (sectorFlip u) 0 = waveCurrent u 0 := by
  simp [density_sum_sq, sectorFlip, Fin.sum_univ_four]
  ring

theorem flip_charge (ψ : Spinor) (t : ℝ) :
    chargeAt (fun x => sectorFlip (ψ x)) t = chargeAt ψ t := by simp [chargeAt, flip_density]

theorem hopf_flip_zero (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0) (y : Space) :
    spatialAction (-q) (hopfPotential (-q) (-g)) (fun z => sectorFlip (ψ z)) (slice t y) = 0 := by
  rw [hopf_double_neg, flip_action hψ, zero]
  funext i
  fin_cases i <;> simp [sectorFlip]

/-- Necessity for the prescribed Hopf family, including zero or
negative coupling. Standardization of the potential divides by q,
so the zero-charge degeneracy is tested explicitly. -/
theorem hopf_amplitude (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) :
    q ≠ 0 ∧ ∃ k : ℕ, |g| = 3 + 2 * k := by
  have ha : ContDiff ℝ 1 (hopfPotential q g) := by
    by_cases h : q = 0
    · have e : hopfPotential q g = fun _ => 0 := by
        funext x
        simp [h, hopfPotential, lossPotential]
      rw [e]
      exact contDiff_const
    exact (hopfPotential_smooth h g).of_le (by decide)
  obtain ⟨y, hy⟩ := nonzero_magnetic_slice ha hψ zero charge
  have hq : q ≠ 0 := by intro h; simp [h] at hy
  refine ⟨hq, ?_⟩
  rcases lt_trichotomy 0 g with hg|hg|hg
  · rw [abs_of_pos hg]
    exact hopf_positive_amplitude hq hg hψ zero charge
  · subst g
    simp [hopf_strength hq] at hy
  rw [abs_of_neg hg]
  exact hopf_positive_amplitude (neg_ne_zero.mpr hq) (neg_pos.mpr hg)
    (flip_smooth hψ) (hopf_flip_zero hψ zero) (by rw [flip_charge]; exact charge)

end Zitter.SelfField
