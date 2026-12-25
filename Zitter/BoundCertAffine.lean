/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertSign

/-!
# Integer certificates on intervals with rational endpoints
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


/-- Map y to (a + b y) / d and clear the denominators. -/
def affine (d a b : ℤ) : Pol → Pol
  | [] => []
  | c :: p =>
    let q := affine d a b p
    plus (times a q) (d ^ (p.length + 1) * c :: times b q)

theorem val_affine (p : Pol) (d a b : ℤ) (hd : 0 < (d : ℝ)) (x : ℝ) :
    val (affine d a b p) x = (d : ℝ) ^ p.length * val p ((a + b * x) / d) := by
  induction p with
  | nil => simp [affine,val]
  | cons c p ih =>
    rw [affine,val_plus,val_times,val,val_times,ih,List.length_cons,Int.cast_mul,
      Int.cast_pow,pow_succ,val]
    field_simp
    ring

def segment (p : Pol) (d a b : ℤ) := low (affine d a (b - a) p)
def beyond (p : Pol) (d a : ℤ) := positive (affine d a 1 p)

theorem segment_sign {p : Pol} {d a b : ℤ} (h : segment p d a b)
    (hd : 0 < (d : ℝ)) (hx : x ∈ Icc ((a : ℝ) / d) ((b : ℝ) / d)) : 0 < val p x := by
  have l := (div_le_iff₀ hd).mp hx.1
  have u := (le_div_iff₀ hd).mp hx.2
  obtain ⟨t,y,i⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ((a : ℝ) + (b - a : ℤ) * t) / d = x := by
    rcases (l.trans u).eq_or_lt with e|e
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      rw [mul_zero,add_zero,div_eq_iff hd.ne']
      exact le_antisymm l (u.trans_eq e.symm)
    have p := sub_pos.mpr e
    refine ⟨(x * d - a) / (b - (a : ℝ)),⟨div_nonneg (sub_nonneg.mpr l) p.le,
      (div_le_one p).mpr (sub_le_sub_right u _)⟩,?_⟩
    rw [Int.cast_sub,mul_div_cancel₀ _ p.ne',add_sub_cancel, mul_div_cancel_right₀ _ hd.ne']
  have w := low_sign _ h y
  rw [val_affine _ _ _ _ hd,i] at w
  exact pos_of_mul_pos_right w (pow_nonneg hd.le _)

theorem beyond_sign {p : Pol} {d a : ℤ} (h : beyond p d a)
    (hd : 0 < (d : ℝ)) (hx : (a : ℝ) / d ≤ x) : 0 < val p x := by
  have w := strict _ h (sub_nonneg.mpr ((div_le_iff₀ hd).mp hx))
  rw [val_affine _ _ _ _ hd,Int.cast_one,one_mul,add_sub_cancel,
    mul_div_cancel_right₀ _ hd.ne'] at w
  exact pos_of_mul_pos_right w (pow_nonneg hd.le _)

end Cert

end Zitter.BoundElectron.Parity
