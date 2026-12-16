/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracDisplacement

/-!
# Three perpendicular families of lines

A three-dimensional Loomis–Whitney estimate with a separate function
in each direction. Using different functions lets us pay for each
component of the covariant momentum just once. This is the mixed
version of the grid-lines step of the Sobolev inequality.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Function
open scoped ENNReal

private abbrev μ₃ : Fin 3 → Measure ℝ := fun _ => volume
private abbrev EF := Space → ℝ≥0∞
private abbrev marg (s : Finset (Fin 3)) (g : EF) := ∫⋯∫⁻_s, g ∂μ₃

private theorem along {u a b c : EF} (i : Fin 3)
    (fixed : ∀ x t, a (update x i t) = a x) (hb : Measurable b) (hc : Measurable c)
    (bound : ∀ x, u x ≤ a x ^ ((1 : ℝ) / 2) * b x ^ ((1 : ℝ) / 2) * c x ^ ((1 : ℝ) / 2))
    (x : Space) :
    marg {i} u x ≤ a x ^ ((1 : ℝ) / 2) * marg {i} b x ^ ((1 : ℝ) / 2) *
      marg {i} c x ^ ((1 : ℝ) / 2) := by
  simp only [marg, lmarginal_singleton]
  have b' : Measurable (fun t => b (update x i t)) := hb.comp (measurable_update _)
  have c' : Measurable (fun t => c (update x i t)) := hc.comp (measurable_update _)
  have w := ENNReal.lintegral_mul_norm_pow_le (μ := μ₃ i)
    b'.aemeasurable c'.aemeasurable (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply (lintegral_mono (μ := μ₃ i) (fun t => bound (update x i t))).trans
  simp only [fixed, mul_assoc]
  rw [lintegral_const_mul]
  · exact mul_le_mul_right w _
  exact (b'.pow_const ((1 : ℝ) / 2)).mul (c'.pow_const ((1 : ℝ) / 2))

private theorem collapse {g : EF} {i : Fin 3} {s : Finset (Fin 3)}
    (h : Measurable g) (hi : i ∉ s) : marg {i} (marg s g) = marg (insert i s) g := by
  funext x
  unfold marg
  rw [lmarginal_singleton, lmarginal_insert g h hi]

private theorem finish {g : EF} {i : Fin 3} {s : Finset (Fin 3)}
    (h : Measurable g) (hi : i ∉ s) (e : insert i s = Finset.univ) :
    marg {i} (marg s g) = fun _ => ∫⁻ x, g x := by
  rw [collapse h hi, e]
  exact lmarginal_univ

/-- Mixed three-direction grid estimate for nonnegative functions.
The inputs are the integrals on coordinate lines through x. -/
theorem perpendicular_lines {u : EF} {g : Fin 3 → EF} (hu : Measurable u)
    (hg : ∀ i, Measurable (g i)) (bound : ∀ x, u x ≤ ∏ i,
      (∫⁻ t, g i (update x i t)) ^ ((1 : ℝ) / 2)) :
    (∫⁻ x, u x)^2 ≤ ∏ i, ∫⁻ x, g i x := by
  have a (x : Space) : u x ≤ marg {0} (g 0) x ^ ((1 : ℝ) / 2) *
      marg {1} (g 1) x ^ ((1 : ℝ) / 2) * marg {2} (g 2) x ^ ((1 : ℝ) / 2) := by
    simpa only [marg, lmarginal_singleton, Fin.prod_univ_three] using bound x
  have l := along 0 (fun x t => lmarginal_update_of_mem μ₃ (by decide) (g 0) x t)
    ((hg 1).lmarginal μ₃) ((hg 2).lmarginal μ₃) a
  change ∀ x, marg {0} u x ≤ marg {0} (g 0) x ^ ((1 : ℝ) / 2) *
    marg {0} (marg {1} (g 1)) x ^ ((1 : ℝ) / 2) *
    marg {0} (marg {2} (g 2)) x ^ ((1 : ℝ) / 2) at l
  rw [collapse (hg 1) (by decide), collapse (hg 2) (by decide)] at l
  have s := along (a := marg {0,1} (g 1)) (b := marg {0} (g 0))
    (c := marg {0,2} (g 2)) (u := marg {0} u) 1
    (fun x t => lmarginal_update_of_mem μ₃ (by decide) (g 1) x t)
    ((hg 0).lmarginal μ₃) ((hg 2).lmarginal μ₃)
    (fun x => by rw [mul_comm (_ ^ _) (_ ^ _)]; exact l x)
  rw [collapse hu (by decide), collapse (hg 0) (by decide),
    finish (hg 2) (by decide) (by decide)] at s
  have r := along (a := fun _ => ∫⁻ x, g 2 x) (b := marg {1,0} (g 0))
    (c := marg {0,1} (g 1)) (u := marg {1,0} u) 2 (fun _ _ => rfl)
    ((hg 0).lmarginal μ₃) ((hg 1).lmarginal μ₃)
    (fun x => by apply (s x).trans; exact le_of_eq (by ac_rfl))
  rw [finish hu (by decide) (by decide), finish (hg 0) (by decide) (by decide),
    finish (hg 1) (by decide) (by decide)] at r
  have v := pow_le_pow_left₀ bot_le (r 0) 2
  simp only [mul_pow, ← ENNReal.rpow_mul_natCast, Nat.cast_ofNat,
    show (1:ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at v
  rw [Fin.prod_univ_three]
  exact v.trans_eq (by ac_rfl)

end Zitter.SelfField
