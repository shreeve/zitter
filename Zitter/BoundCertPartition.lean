/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertAffine

/-!
# Checking the residual and the angular branch with a finite partition
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}

namespace Cert


/-- A list of breakpoints with a common denominator d. -/
def sections (p : Pol) (d a : ℤ) : List ℤ → Bool
  | [] => beyond p d a
  | b :: bs => segment p d a b && sections p d b bs

theorem sections_sign {p : Pol} {d a : ℤ} {bs : List ℤ}
    (h : sections p d a bs) (hd : 0 < (d : ℝ)) (i : (a : ℝ) / d ≤ x) :
    0 < val p x := by
  induction bs generalizing a with
  | nil => exact beyond_sign h hd i
  | cons b bs ih =>
    rw [sections,Bool.and_eq_true] at h
    rcases le_total x ((b : ℝ) / d) with j|j
    · exact segment_sign h.1 hd ⟨i,j⟩
    exact ih h.2 j

/-- Each pair (b,t) certifies a move from a right half-plane to
a left half-plane via the top. Negate both coordinates and repeat. -/
def zones : Pol → Pol → ℤ → ℤ → ℤ → List (ℤ × ℤ) → Bool
  | p, _, d, a, j, [] => decide (a ≤ j * d) && beyond p d a
  | p, q, d, a, j, (b,t) :: ts =>
    (decide (a ≤ b ∧ b < t) && segment p d a b && segment q d b t) &&
    zones (times (-1) p) (times (-1) q) d t j ts

theorem flip_val (p : Pol) : val (times (-1) p) = -val p := by
  ext x
  rw [val_times,Int.cast_neg,Int.cast_one,neg_one_mul,Pi.neg_apply]

theorem zones_turn {p q : Pol} {a d j : ℤ} {ts : List (ℤ × ℤ)}
    (h : zones p q d a j ts) (hd : 0 < (d : ℝ)) (l : 0 < z) :
    Turns (val p) (val q) z (a / (d : ℝ)) j ts.length := by
  induction ts generalizing p q a with
  | nil =>
    rw [zones,Bool.and_eq_true,decide_eq_true_eq] at h
    exact zero_turns ((div_le_iff₀ hd).mpr (by exact_mod_cast h.1))
      (fun _ i => beyond_sign h.2 hd i)
  | cons bt ts ih =>
    obtain ⟨b,t⟩ := bt
    simp only [zones,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨i,m⟩,u⟩,w⟩,y⟩ := h
    have e := ih y
    rw [flip_val,flip_val] at e
    exact more_turns l (val_cont _) (div_le_div_of_nonneg_right
      (Int.cast_le.mpr i) hd.le) (div_lt_div_of_pos_right (Int.cast_lt.mpr m) hd)
      (fun _ g => segment_sign u hd g) (fun _ g => segment_sign w hd g) e

end Cert

end Zitter.BoundElectron.Parity
