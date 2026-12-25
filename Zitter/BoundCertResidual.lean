/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertExponential

/-!
# Polynomial sign verification for the Dirac equation at threshold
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


/-- Common denominator M, scaled squared charge w and scaled length L.
p,q are a proposed spinor and u,v approximate the screening factor. -/
def residual (s k M w L : ℤ) (p q u v : Pol) :=
  let b := prod q q
  let mass := plus (times M (prod p p)) (times w b)
  let cross := plus (prod (grad p) q) (times (-1) (prod p (grad q)))
  let turnPart := plus (times (2 * k * M) (prod p q))
    (0 :: (plus (times (2 * L) b) (times M cross)))
  times s (plus (prod u mass) (prod v turnPart))

theorem val_residual (s k M w L : ℤ) (p q u v : Pol) (x : ℝ) :
    val (residual s k M w L p q u v) x =
      s * (val u x * (M * (val p x) ^ 2 + w * (val q x) ^ 2) +
        val v x * (2 * k * M * (val p x * val q x) +
          x * (2 * L * val q x ^ 2 + M * (val (grad p) x * val q x -
            val p x * val (grad q) x)))) := by
  simp only [residual,val_times,val_plus,val_prod,val,Int.cast_mul,
    Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_ofNat]
  ring

theorem residual_sign {s k M w L : ℤ} {p q u v : Pol}
    (l : (L : ℝ) = M * (z * d)) (b : 0 < (M : ℝ)) (y : 0 ≤ (w : ℝ))
    (i : 0 ≤ (s : ℝ) * (M * z ^ 2 - w)) (e : expCheck s u v)
    (g : 0 < val (residual s k M w L p q u v) x) (hx : 0 ≤ x) :
    0 < (s : ℝ) * defect k (z * d) (z ^ 2) (val p) (val q) (val (grad p)) (val (grad q)) x := by
  obtain ⟨t,a⟩ := exp_enclosure e hx
  have j := g
  rw [val_residual,l] at j
  have f := mul_le_mul_of_nonneg_right a
    (add_nonneg (mul_nonneg b.le (sq_nonneg (val p x))) (mul_nonneg y (sq_nonneg (val q x))))
  have h := mul_nonneg (mul_nonneg (mul_nonneg (exp_pos (-x)).le t.le)
    (sq_nonneg (val q x))) i
  apply pos_of_mul_pos_right _ (mul_pos b t).le
  unfold defect
  linarith only [j,f,h]

end Cert

end Zitter.BoundElectron.Parity
