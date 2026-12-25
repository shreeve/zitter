/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLobe

/-!
# Varying the mixture changes both levels continuously
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

def rippleDistance (M : ℝ) (p w : I × I) : ℝ :=
  |(p.2 : ℝ) * p.1 - (w.2 : ℝ) * w.1| * M +
  |(1 - (p.2 : ℝ)) - (1 - (w.2 : ℝ))| * M +
  |(p.2 : ℝ) * (1 - (p.1 : ℝ)) - (w.2 : ℝ) * (1 - (w.1 : ℝ))| * M

theorem ripple_bound (F G H : ℝ → ℝ) (p w : I × I) {M : ℝ}
    (f : |F r| ≤ M) (g : |G r| ≤ M) (h : |H r| ≤ M) :
    |ripple F G H p r - ripple F G H w r| ≤ rippleDistance M p w := by
  let A := (p.2 : ℝ) * p.1 - (w.2 : ℝ) * w.1
  let B := (1 - (p.2 : ℝ)) - (1 - (w.2 : ℝ))
  let C := (p.2 : ℝ) * (1 - (p.1 : ℝ)) - (w.2 : ℝ) * (1 - (w.1 : ℝ))
  rw [show ripple F G H p r - ripple F G H w r = A * F r - B * G r + C * H r by
    rw [ripple_formula,ripple_formula]; unfold A B C; ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left f (abs_nonneg A))
      (mul_le_mul_of_nonneg_left g (abs_nonneg B))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg C)

theorem ThreeLobes.continuous (h : ThreeLobes ρ a b c d F G H)
    (hk : k ≤ -1 ∨ 1 ≤ k) (p : ρ < q) (u : q + ρ < 1) :
    Continuous fun w => bandLevel k (point q + ripple F G H w) := by
  apply band_continuous (d := rippleDistance (ρ / a)) (fun w => (h.field w).band p u) hk
  · intro s t r hr
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
    exact ripple_bound _ _ _ _ _ (h.inner.bounded h.inner.pos le_rfl r hr)
      (h.middle.bounded h.inner.pos h.inner.width.le r hr)
      (h.outer.bounded h.inner.pos (h.inner.width.trans h.middle.width).le r hr)
  · intro y
    unfold rippleDistance
    fun_prop
  intro y
  simp [rippleDistance]

end Zitter.BoundElectron
