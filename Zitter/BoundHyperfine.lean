/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDefect

/-!
# A sharp bound on the electronic dipole matrix element from g alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- The radial factor in the point magnetic dipole interaction, before the angular 2/3.
The source of the electric field may have any size. -/
def contact (P Q : ℝ → ℝ) := invMoment 2 (flow P Q) / weight P Q

/-- Convert a g measurement in the static Dirac model into a mean scalar fraction. -/
def inferred (g : ℝ) := (3 * g - 2) / 4

/-- Point-charge value of the radial dipole factor at scalar fraction b.
The domain for comparison is 1/2 < b < 1. -/
def contactLimit (m b : ℝ) := 2 * m ^ 2 * root b ^ 3 / (b * (2 * b - 1))

variable {m E a b : ℝ} {V P Q : ℝ → ℝ}

theorem radial_equalities (ha : 0 < a) (hu : a < 1)
    (q : ∀ r, 0 < r → Q r = ratio a * P r) (n : ℕ) :
    invMoment n (balance P Q) = root a * invMoment n (density P Q) ∧
    invMoment n (flow P Q) = a * invMoment n (density P Q) := by
  constructor
  · rw [invMoment, invMoment, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(angular_match P Q r ha hu (q r hr)).1]
    ring
  · rw [invMoment, invMoment, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(angular_match P Q r ha hu (q r hr)).2]
    ring

private theorem ladder {D₀ D₁ D₂ F₀ F₁ B₁ B₂ : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hb : 1 / 2 < b)
    (v₁ : B₁ = m * F₀) (v₂ : 2 * B₂ - D₂ = 2 * m * F₁)
    (p₁ : b * D₁ ≤ B₁) (p₂ : b * D₂ ≤ B₂)
    (u₀ : F₀ ≤ a * D₀) (u₁ : F₁ ≤ a * D₁) :
    b * (2 * b - 1) * (a * D₂) ≤ 2 * m ^ 2 * a ^ 3 * D₀ := by
  have x : b * D₁ ≤ m * a * D₀ := by linarith [mul_le_mul_of_nonneg_left u₀ hm.le]
  have y : (2 * b - 1) * D₂ ≤ 2 * m * a * D₁ := by
    linarith [mul_le_mul_of_nonneg_left u₁ hm.le]
  have h : 0 < b := by linarith
  linarith [mul_le_mul_of_nonneg_left y (mul_pos h ha).le,
    mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 2 * m * a ^ 2)]

/-- Sharp inverse-moment inequality. Its equality case depends only on the electric
field, so an arbitrary additive constant in V is harmless. -/
theorem Radial.contact_bound (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (p : ∀ r, 0 < r → 0 < P r)
    (f : AntitoneOn (fraction P Q) (Ioi 0)) (hb : 1 / 2 < betaMean P Q) :
    contact P Q ≤ contactLimit m (betaMean P Q) ∧
    (contact P Q = contactLimit m (betaMean P Q) ↔
      ∀ r, 0 < r → V r = point (root (betaMean P Q)) r + (E - m * betaMean P Q)) := by
  let b := betaMean P Q
  let a := root b
  have b₀ : 0 < b := by unfold b; linarith
  have b₁ : b < 1 := h.beta_lt_one d l p
  have ha : 0 < a := root_pos b₀ b₁
  have hu : a < 1 := root_lt_one b₀ b₁
  have e : b = root a := by
    change b = √(1 - root b ^ 2)
    rw [root_sq b₀ b₁, sub_sub_cancel, Real.sqrt_sq b₀.le]
  have i {n : ℕ} (hn : n ≤ 2) := h.inverse_int d l hm p f hb hn
  have q {n : ℕ} (hn : n ≤ 2) := h.inverse_estimates d l p f ha hu e (i hn)
  have v₁ := h.first_virial d l (i (by decide))
  have v₂ := h.second_virial d (h.core_boundary d l hm p f hb) (i (by decide)) (i (by decide))
  have q₁ := q (n := 1) (by decide)
  have q₂ := q (n := 2) (by decide)
  have t := ladder hm ha (show 1 / 2 < root a by rw [← e]; exact hb)
    v₁ v₂ q₁.1 q₂.1 (q (n := 0) (by decide)).2.1 q₁.2.1
  rw [← e, invMoment_zero, ← weight] at t
  have w := h.weight_pos d l
  have hp : 0 < b * (2 * b - 1) := mul_pos b₀ (by change 1 / 2 < b at hb; linarith)
  have t₀ := mul_le_mul_of_nonneg_left q₂.2.1 hp.le
  change invMoment 2 (flow P Q) / weight P Q ≤ 2 * m ^ 2 * a ^ 3 / (b * (2 * b - 1)) ∧
    (invMoment 2 (flow P Q) / weight P Q = 2 * m ^ 2 * a ^ 3 / (b * (2 * b - 1)) ↔
      ∀ r, 0 < r → V r = point a r + (E - m * b))
  rw [div_le_div_iff₀ w hp, div_eq_div_iff w.ne' hp.ne', mul_comm _ (b * (2 * b - 1))]
  have g := h.ratio_gauge d p hm ha hu
  rw [← e] at g
  rw [← g]
  refine ⟨t₀.trans t, fun z => q₂.2.2.mp ?_, fun eq => ?_⟩
  · apply mul_left_cancel₀ hp.ne'
    exact le_antisymm t₀ (z.symm ▸ t)
  · have r₀ := (radial_equalities ha hu eq 0).2
    have r₁ := radial_equalities ha hu eq 1
    have r₂ := radial_equalities ha hu eq 2
    rw [r₁.1, ← e, r₀, invMoment_zero, ← weight] at v₁
    rw [r₂.1, ← e, r₁.2] at v₂
    rw [r₂.2]
    linear_combination b * a * v₂ + 2 * m * a ^ 2 * v₁

theorem Radial.inferred_mean (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (hb : b ≠ 0) :
    inferred (readout m b V P Q) = betaMean P Q := by
  rw [inferred, h.readout_eq d l hm hb, h.magnetic_identity d l]
  ring

/-- Eliminates the binding energy from the bound itself. g is the weak uniform
field readout, and the radial dipole response is an independent observable. -/
theorem magnetism_limits_contact (h : Eigen m E V (spinor P Q spinUp))
    (d : Regular P Q) (l : Localized P Q) (v : Source V)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) (p : ∀ r, 0 < r → 0 < P r)
    (hE : 0 < E) (he : E < m) (hb : b ≠ 0) (hg : 4 / 3 < readout m b V P Q) :
    let u := inferred (readout m b V P Q)
    1 / 2 < u ∧ u < 1 ∧ contact P Q ≤ contactLimit m u ∧
    (contact P Q = contactLimit m u ↔
      ∀ r, 0 < r → V r = point (root u) r + (E - m * u)) := by
  have t := h.radial
  have hm := hE.trans he
  have eq := t.inferred_mean d l hm hb
  have r : 1 / 2 < betaMean P Q := by rw [← eq, inferred]; linarith
  dsimp only
  rw [eq]
  exact ⟨r, t.beta_lt_one d l p, t.contact_bound d l hm p (t.flow_order d v c p hE he).2 r⟩

end Zitter.BoundElectron
