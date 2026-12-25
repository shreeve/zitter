/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAbsolute
import Zitter.BoundScore

/-!
# The radial probability law from a single magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E a r : ℝ} {V P Q : ℝ → ℝ}

theorem Regular.density_limits (h : Regular P Q) :
    Tendsto (density P Q) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (density P Q) atTop (𝓝 0) := by
  unfold density
  exact ⟨by simpa using (h.leftP.pow 2).add (h.leftQ.pow 2),
    by simpa using (h.rightP.pow 2).add (h.rightQ.pow 2)⟩

/-- The Coulomb density has this logarithmic derivative. -/
theorem reference_deriv (m : ℝ) (ha : 0 < a) (hu : a < 1) (hr : 0 < r) :
    let U := density (ground m a) (small m a)
    HasDerivAt U ((2 * root a / r - 2 * m * a) * U r) r := by
  have w := angular_match (ground m a) (small m a) r ha hu rfl
  refine ((ground_radial m ha hu).density_deriv hr).congr_deriv ?_
  rw [w.1, w.2]
  ring

theorem sign_from_ratio {D X U s : ℝ → ℝ}
    (d : ∀ r, 0 < r → HasDerivAt D (s r * D r + X r) r)
    (u : ∀ r, 0 < r → HasDerivAt U (s r * U r) r)
    (p : ∀ r, 0 < r → 0 < U r) (x : ∀ r, 0 < r → 0 ≤ X r) :
    MonotoneOn (fun r => D r / U r) (Ioi 0) := by
  let A := fun r => X r / U r
  have j (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => D r / U r) (A r) r := by
    have w := p r hr
    refine ((d r hr).fun_div (u r hr) w.ne').congr_deriv ?_
    unfold A
    field_simp
    ring
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun r hr => (j r hr).continuousAt.continuousWithinAt)
    (fun r hr => (j r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => div_nonneg (x r (interior_subset hr)) (p r (interior_subset hr)).le)

/-- The mass of D is zero. The two densities in D need not be normalized
in advance. -/
theorem Radial.law_bound (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (he : m * root a ≤ E) (hE : E < m) :
    let U := density (ground m a) (small m a)
    let c := weight P Q / weight (ground m a) (small m a)
    let D := fun r => density P Q r - c * U r
    MonotoneOn (fun r => D r / U r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), |D r|) ≤
      4 * (betaMean P Q - root a) / (1 - root a) * weight P Q := by
  let U := density (ground m a) (small m a)
  let c := weight P Q / weight (ground m a) (small m a)
  let D := fun r => density P Q r - c * U r
  let X := fun r => 2 * (balance P Q r - root a * density P Q r) / r +
    2 * m * (a * density P Q r - flow P Q r)
  let Y := fun r => (balance P Q r - root a * density P Q r) / (1 - root a)
  have q (r : ℝ) (hr : 0 < r) : 0 ≤ X r ∧ 0 ≤ Y r ∧
      r * X r ≤ (2 - 2 * root a + 2 * m * a * r) * Y r := by
    have t := h.compare_ratio d v p hm ha hu he hE hr
    exact score_control hm ha hu hr (p r hr) t.1 t.2
  have der (r : ℝ) (hr : 0 < r) : HasDerivAt D ((2 * root a / r - 2 * m * a) *
      D r + X r) r := h.score_equation ha hu c hr
  have pos (r : ℝ) (hr : 0 < r) : 0 < U r := density_positive (ground_pos m a hr) _
  have mo := sign_from_ratio (s := fun r => 2 * root a / r - 2 * m * a) (X := X) der
    (fun _ hr => reference_deriv m ha hu hr) pos (fun _ hr => (q _ hr).1)
  refine ⟨mo, ?_⟩
  have g := ground_radial m ha hu
  have w := ground_regular hm ha hu
  have j := g.floor_localized w hm ha hu
  have n := g.weight_pos w j
  have i : IntegrableOn D (Ioi 0) := l.norm.integrable.sub (j.norm.integrable.const_mul c)
  have z : (∫ r in Ioi (0 : ℝ), D r) = 0 := by
    unfold D U
    rw [integral_sub l.norm (j.norm.integrable.const_mul c), integral_const_mul,
      ← weight, ← weight]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ n.ne').symm
  have k := (h.balance_int l).integrable.sub (l.norm.integrable.const_mul (root a))
  have yi : IntegrableOn Y (Ioi 0) := k.div_const _
  have total : (∫ r in Ioi (0 : ℝ), Y r) =
      (betaMean P Q - root a) / (1 - root a) * weight P Q := by
    unfold Y
    rw [integral_div, integral_sub (h.balance_int l) (l.norm.integrable.const_mul _),
      integral_const_mul, ← weight, ← h.mean_balance d l]
    ring
  obtain ⟨R, hr, hz⟩ := zero_average_crossing i z (fun _ r' => (der _ r').continuousAt)
  have neg (r : ℝ) (r' : 0 < r) (lt : r < R) : D r ≤ 0 := by
    have b := mo r' hr lt.le
    dsimp only at b
    rw [hz, zero_div] at b
    simpa only [zero_mul] using (div_le_iff₀ (pos r r')).mp b
  have ge (r : ℝ) (lt : R < r) : 0 ≤ D r := by
    have b := mo hr (hr.trans lt) lt.le
    dsimp only at b
    rw [hz, zero_div] at b
    simpa only [zero_mul] using (le_div_iff₀ (pos r (hr.trans lt))).mp b
  have left : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    unfold D U
    simpa using d.density_limits.1.sub (w.density_limits.1.const_mul c)
  have right : Tendsto D atTop (𝓝 0) := by
    unfold D U
    simpa using d.density_limits.2.sub (w.density_limits.2.const_mul c)
  have m' := root_pos ha hu
  have out := transfer_abs (L := 2 * root a) (t := 2 * m * a) (X := X) (by positivity)
    (by linarith [root_lt_one ha hu]) (by positivity) hr hz i z yi left right neg ge der q
  rw [total] at out
  exact out.trans_eq (by ring)

end Zitter.BoundElectron
