/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Matrix

/-!
# A sharp lower level for a bound Dirac electron
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Natural units. The potential energy is time-like, radial and real. The two real
components include the volume factor `r`. This is the even-parity, j = 1/2 channel.
The reduction from the four-component Hamiltonian is checked in BoundCartesian. -/
structure Radial (m E : ℝ) (V P Q : ℝ → ℝ) : Prop where
  upper : ∀ r : ℝ, 0 < r → HasDerivAt P (P r / r - (m + E - V r) * Q r) r
  lower : ∀ r : ℝ, 0 < r → HasDerivAt Q ((E - m - V r) * P r - Q r / r) r

/-- Regular radial boundary conditions. No prescribed shape, node count or eigenvalue. -/
structure Regular (P Q : ℝ → ℝ) : Prop where
  leftP : Tendsto P (𝓝[>] 0) (𝓝 0)
  leftQ : Tendsto Q (𝓝[>] 0) (𝓝 0)
  rightP : Tendsto P atTop (𝓝 0)
  rightQ : Tendsto Q atTop (𝓝 0)
  live : ∃ r : ℝ, 0 < r ∧ (P r ≠ 0 ∨ Q r ≠ 0)

/-- Point-charge potential energy with positive coupling `a = Z α`. -/
def point (a r : ℝ) : ℝ := -a / r

/-- The positive indicial root. -/
def root (a : ℝ) : ℝ := √(1 - a ^ 2)

/-- Ratio selecting the decaying Coulomb ground state. -/
def ratio (a : ℝ) : ℝ := a / (1 + root a)

variable {m E a : ℝ} {V P Q : ℝ → ℝ}

theorem root_pos (ha : 0 < a) (hu : a < 1) : 0 < root a :=
  Real.sqrt_pos.2 (by nlinarith)

theorem root_sq (ha : 0 < a) (hu : a < 1) : root a ^ 2 = 1 - a ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem root_lt_one (ha : 0 < a) (hu : a < 1) : root a < 1 := by
  nlinarith [root_sq ha hu, root_pos ha hu]

theorem ratio_pos (ha : 0 < a) : 0 < ratio a := by
  unfold ratio root
  positivity

theorem ratio_left (ha : 0 < a) (hu : a < 1) : a * ratio a = 1 - root a := by
  unfold ratio
  rw [← mul_div_assoc, div_eq_iff (by have := root_pos ha hu; positivity)]
  nlinarith [root_sq ha hu]

theorem ratio_right (a : ℝ) : (1 + root a) * ratio a = a := by
  unfold ratio root
  field_simp

theorem ratio_double (ha : 0 < a) (hu : a < 1) :
    a * (1 + ratio a ^ 2) = 2 * ratio a := by
  linear_combination ratio a * ratio_left ha hu - ratio_right a

theorem ratio_balance (ha : 0 < a) (hu : a < 1) :
    root a * (1 + ratio a ^ 2) = 1 - ratio a ^ 2 := by
  linear_combination ratio_left ha hu + ratio a * ratio_right a

/-- A nonnegative improvement term for a potential lying above point Coulomb.
The left-hand side is an actual radial derivative. -/
theorem Radial.square (h : Radial m E V P Q) (ha : 0 < a) (hu : a < 1)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => P x * Q x - ratio a * P x ^ 2)
      ((1 + ratio a ^ 2) * (E - m * root a - (V r - point a r)) * P r ^ 2 -
        (m + E - V r) * (Q r - ratio a * P r) ^ 2) r := by
  refine (((h.upper r hr).mul (h.lower r hr)).sub
    (((h.upper r hr).pow 2).const_mul (ratio a))).congr_deriv ?_
  simp only [point, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  linear_combination P r ^ 2 * ratio_double ha hu +
    m * r * P r ^ 2 * ratio_balance ha hu

/-- A decreasing quantity with both endpoint limits zero is identically zero. -/
theorem vanish_of_decreasing {F D : ℝ → ℝ}
    (hl : Tendsto F (𝓝[>] 0) (𝓝 0)) (hr : Tendsto F atTop (𝓝 0))
    (hd : ∀ r, 0 < r → HasDerivAt F (D r) r) (hn : ∀ r, 0 < r → D r ≤ 0) :
    ∀ r, 0 < r → F r = 0 ∧ D r = 0 := by
  have anti : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) _ _ (f' := D)
    · exact fun r hr' => hn r (interior_subset hr')
    · exact fun r hr' => (hd r hr').continuousAt.continuousWithinAt
    · exact fun r hr' => (hd r (interior_subset hr')).hasDerivWithinAt
  have hz (r : ℝ) (h : 0 < r) : F r = 0 := by
    apply le_antisymm
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t ht ht'
      exact anti ht h (le_of_lt ht')
    · apply le_of_tendsto_of_tendsto hr tendsto_const_nhds
      filter_upwards [eventually_ge_atTop r] with t ht
      exact anti h (h.trans_le ht) ht
  intro r h
  refine ⟨hz r h, (hd r h).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [lt_mem_nhds h] with t ht
  exact hz t ht

/-- No lower regular level is possible. Equality forces the same spinor ratio at
every radius. Applies also to a softened potential between point Coulomb and zero. -/
theorem Radial.floor_rigidity (h : Radial m E V P Q) (b : Regular P Q)
    (ha : 0 < a) (hu : a < 1) (hE : -m < E)
    (hv : ∀ r, 0 < r → point a r ≤ V r ∧ V r ≤ 0) (he : E ≤ m * root a) :
    E = m * root a ∧ ∀ r, 0 < r → Q r = ratio a * P r ∧
      (P r ≠ 0 → V r = point a r) := by
  have hn (r : ℝ) (hr : 0 < r) :
      (1 + ratio a ^ 2) * (E - m * root a - (V r - point a r)) * P r ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [(hv r hr).1])) (sq_nonneg _)
  have hp (r : ℝ) (hr : 0 < r) : 0 < m + E - V r := by linarith [(hv r hr).2]
  have hzero := vanish_of_decreasing
    (by simpa using (b.leftP.mul b.leftQ).sub ((b.leftP.pow 2).const_mul (ratio a)))
    (by simpa using (b.rightP.mul b.rightQ).sub ((b.rightP.pow 2).const_mul (ratio a)))
    (fun _ hr => h.square ha hu hr)
    (fun r hr => sub_nonpos.mpr ((hn r hr).trans
      (mul_nonneg (hp r hr).le (sq_nonneg _))))
  have both (r : ℝ) (hr : 0 < r) :
      Q r = ratio a * P r ∧ (P r ≠ 0 → E = m * root a ∧ V r = point a r) := by
    have hz := sub_eq_zero.mp (hzero r hr).2
    have z : Q r - ratio a * P r = 0 := by
      by_contra hne
      exact (hn r hr).not_gt (hz.symm ▸ mul_pos (hp r hr) (sq_pos_of_ne_zero hne))
    refine ⟨sub_eq_zero.mp z, fun hn' => ?_⟩
    rw [z, zero_pow (by decide : 2 ≠ 0), mul_zero] at hz
    have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (pow_ne_zero 2 hn'))).resolve_left (by positivity)
    constructor <;> linarith [(hv r hr).1]
  obtain ⟨r, hr, hl⟩ := b.live
  have hn' : P r ≠ 0 := by
    intro hz
    exact hl.elim (· hz) (fun n => n (by rw [(both r hr).1, hz, mul_zero]))
  exact ⟨((both r hr).2 hn').1, fun x hx => ⟨(both x hx).1, fun hl' => ((both x hx).2 hl').2⟩⟩

theorem Radial.lower_bound (h : Radial m E V P Q) (b : Regular P Q)
    (ha : 0 < a) (hu : a < 1) (hE : -m < E)
    (hv : ∀ r, 0 < r → point a r ≤ V r ∧ V r ≤ 0) : m * root a ≤ E := by
  by_contra! hh
  exact hh.ne (h.floor_rigidity b ha hu hE hv hh.le).1

theorem zero_not_regular : ¬ Regular (fun _ => 0) (fun _ => 0) := by
  rintro ⟨_, _, _, _, r, hr, h⟩
  simp at h

end Zitter.BoundElectron
