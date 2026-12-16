/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainUniversal
import Zitter.ChainSelection

/-!
# Classification without assuming a polynomial ansatz

For the sum of the three physical pair densities, exactly six powers
admit an exact multiplier with the smallest possible absolute integral.
Here exactness is required for any input sharing the support and the
specified vanishing moments.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


/-- Equality in the absolute integral for a positive target is
equivalent to a pointwise sign condition up to a null set. -/
theorem variation_eq_iff {g : ℝ → ℝ} {A : ℝ}
    (i : IntegrableOn g (Icc 0 1)) (a : 0 < A)
    (e : (∫ v in Icc (0 : ℝ) 1, g v) = A) :
    variation g / |A| = 1 ↔ ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ g v := by
  rw [abs_of_pos a,div_eq_one_iff_eq a.ne',← e]
  constructor
  · intro h
    have p : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun v => |g v| - g v :=
      Eventually.of_forall fun v => sub_nonneg.mpr (le_abs_self _)
    have z := (integral_eq_zero_iff_of_nonneg_ae p (i.abs.sub i)).mp
      (by rw [integral_sub i.abs i]; exact sub_eq_zero.mpr h)
    filter_upwards [z] with v hv
    exact abs_eq_self.mp (sub_eq_zero.mp hv)
  intro h
  apply integral_congr_ae
  filter_upwards [h] with v hv
  exact abs_of_nonneg hv

/-- Evaluate the conditioning of an integrable multiplier on the
physical chain. The comparison is in the relative perturbation model. -/
def weighted (S : Species) (α : ℝ) (n : ℕ) (x : ℝ) (w : ℝ → ℝ) :=
  variation (fun v => w v * (spectrum S α (n+1) v / (v + 1/x))) /
    |response S α x ^ (n+1)|

variable (S : Species) {x α : ℝ} {w : ℝ → ℝ} {n : ℕ}

theorem weighted_one_iff (hα : 0 < α) (hx : 0 < x) (h : Cut.ExactWeight w n x) :
    weighted S α n x w = 1 ↔ ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ w v * spectrum S α (n+1) v := by
  obtain ⟨i,e⟩ := h.2 _ (spectral_int S α (n+1))
    (fun _ hv => spectral_support _ _ _ hv.le) (signed_moments S α n).1
  rw [← chain_dispersion S α (Nat.succ_pos n) hx] at e
  rw [weighted,variation_eq_iff i (pow_pos (response_pos S hα hx) _) e]
  apply eventually_congr
  filter_upwards [Cut.interior_ae] with v hv
  have j := hv.1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < v + 1/x),zero_mul]

theorem one_le_weighted (hα : 0 < α) (hx : 0 < x) (h : Cut.ExactWeight w n x) :
    1 ≤ weighted S α n x w := by
  have e := (h.2 _ (spectral_int S α (n+1))
    (fun _ hv => spectral_support _ _ _ hv.le) (signed_moments S α n).1).2
  rw [← chain_dispersion S α (Nat.succ_pos n) hx] at e
  rw [weighted,one_le_div (abs_pos.mpr (pow_pos (response_pos S hα hx) (n+1)).ne'),← e]
  exact abs_integral_le_integral_abs

namespace Mixed
open Cut

variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

/-- The classification holds for all universal multipliers, including
measurable, non-polynomial candidates. Each multiplier is tested only
at the requested positive x. -/
theorem exact_classification (hα : 0 < α) (hx : 0 < x) (n : ℕ) :
    let S := leptons hu hw
    (∃ f, ExactWeight f n x ∧ weighted S α n x f = 1) ↔ n + 1 ≤ 5 ∨ n + 1 = 11 := by
  dsimp only
  have c := classification hu hw hα hx n
  dsimp only at c
  rw [← c]
  constructor
  · rintro ⟨f,h,e⟩
    obtain ⟨p,d,a,b⟩ := forced_polynomial hx h
    have r := (weighted_one_iff _ hα hx h).mp e
    have l := on_support (g := spectrum (leptons hu hw) α (n+1)) b
      (fun _ hv => spectral_support _ _ _ hv.le)
    refine ⟨p,d,a,?_⟩
    filter_upwards [r,l] with v r' l'
    exact r'.trans_eq l'
  rintro ⟨p,d,a,b⟩
  have h : ExactWeight (fun v => p.eval v) n x :=
    (exact_iff hx).mpr ⟨p,d,a,EventuallyEq.rfl⟩
  exact ⟨_,h,(weighted_one_iff _ hα hx h).mpr b⟩

end Mixed

end Zitter.BubbleChain
