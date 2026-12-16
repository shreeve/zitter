/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapComparison

/-!
# A finite-cutoff nonlinear mass equation

The input is the Landau-gauge rainbow, quenched gap equation in four
dimensions with squared Euclidean momentum x. For a constant coupling
use a = 3α/(4π). An arbitrary local coefficient a(x) is also allowed
in the differential equation. This replacement need not implement
any particular running-coupling integral kernel.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

/-- Regularity, infrared condition, ultraviolet bare mass B at L = Λ²,
and the two first-order equations for M and its flux P = x²M'. -/
structure LadderGap (a : ℝ → ℝ) (L B : ℝ) (M P : ℝ → ℝ) : Prop where
  cutoff : 0 < L
  mass : ContinuousOn M (Icc 0 L)
  flux : ContinuousOn P (Icc 0 L)
  ir : P 0 = 0
  uv : P L + L * M L = L * B
  dm : ∀ x ∈ Ioo 0 L, HasDerivAt M (P x / x ^ 2) x
  dp : ∀ x ∈ Ioo 0 L, HasDerivAt P (-(a x) * x * M x / (x + M x ^ 2)) x

variable {a M P N Q : ℝ → ℝ} {L B C b x : ℝ}

theorem ladder_zero (a : ℝ → ℝ) (hl : 0 < L) :
    LadderGap a L 0 (fun _ => 0) (fun _ => 0) where
  cutoff := hl
  mass := continuousOn_const
  flux := continuousOn_const
  ir := rfl
  uv := by ring
  dm x _ := by simpa using hasDerivAt_const x (0 : ℝ)
  dp x _ := by simpa using hasDerivAt_const x (0 : ℝ)

/-- A constant mass is possible with the source supplying exactly that
mass and the interaction switched off. A wrong source always fails. -/
theorem ladder_free (hl : 0 < L) :
    LadderGap (fun _ => 0) L B (fun _ => C) (fun _ => 0) ↔ B = C := by
  constructor
  · intro h
    exact (mul_left_cancel₀ hl.ne' ((zero_add _).symm.trans h.uv)).symm
  · rintro rfl
    exact ⟨hl, continuousOn_const, continuousOn_const, rfl, zero_add _,
      fun x _ => by simpa using hasDerivAt_const x B,
      fun x _ => by simpa using hasDerivAt_const x (0 : ℝ)⟩

private theorem gap_secant {k : ℝ} (hx : 0 < x) (hk : 0 ≤ k)
    (hu : k ≤ b * (1 - b)) (u v : ℝ) :
    0 ≤ (-k * x * u / (x + u ^ 2) - -k * x * v / (x + v ^ 2)) * (u - v) +
      b * (1 - b) * (u - v) ^ 2 := by
  have du : 0 < x + u ^ 2 := by positivity
  have dv : 0 < x + v ^ 2 := by positivity
  have ha : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_nonneg (u + v)]
  calc
    _ ≤ (b * (1 - b) - k) * (u - v) ^ 2 +
        k * (u - v) ^ 2 * (x * (u ^ 2 + u * v + v ^ 2) + u ^ 2 * v ^ 2) /
          ((x + u ^ 2) * (x + v ^ 2)) := by
      have h := sub_nonneg.mpr hu
      positivity
    _ = _ := by field_simp; ring

/-- A uniform, one-sided coefficient bound gives a Lipschitz estimate
for the response to a change of bare mass in the nonlinear model. -/
theorem LadderGap.response (h : LadderGap a L B M P) (g : LadderGap a L C N Q)
    (hb : 0 ≤ b) (hb' : b < 1)
    (ha : ∀ t ∈ Ioo 0 L, a t ∈ Icc 0 (b * (1 - b))) (hx : x ∈ Icc 0 L) :
    (1 - b) * x ^ b * |M x - N x| ≤ L ^ b * |B - C| := by
  refine gap_comparison (D := fun t => M t - N t) (P := fun t => P t - Q t)
    (F := fun t => -a t * t * M t / (t + M t ^ 2) - -a t * t * N t / (t + N t ^ 2))
    h.cutoff hb hb' (h.mass.sub g.mass) (h.flux.sub g.flux)
    (by rw [h.ir, g.ir, sub_zero]) ?_ ?_ ?_ ?_ x hx
  · linear_combination h.uv - g.uv
  · intro t ht
    exact ((h.dm t ht).sub (g.dm t ht)).congr_deriv (sub_div ..).symm
  · exact fun t ht => (h.dp t ht).sub (g.dp t ht)
  · exact fun t ht => gap_secant ht.1 (ha t ht).1 (ha t ht).2 _ _

/-- Uniqueness at any fixed source, up to and including a = 1/4.
This does not assume a sign, a lower bound on the mass, or linearization. -/
theorem LadderGap.unique (h : LadderGap a L B M P) (g : LadderGap a L B N Q)
    (ha : ∀ t ∈ Ioo 0 L, a t ∈ Icc 0 (1 / 4)) : EqOn M N (Icc 0 L) := by
  have hsame : EqOn (fun t => M t - N t) (fun _ => 0) (Ioc 0 L) := by
    intro t ht
    have ht' := ht.1
    have hle := h.response g (b := 1 / 2) (by norm_num) (by norm_num)
      (by convert ha using 4; norm_num) (Ioc_subset_Icc_self ht)
    rw [sub_self, abs_zero, mul_zero] at hle
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hle (by positivity))
  have hcl : closure (Ioc 0 L) = Icc 0 L := closure_Ioc h.cutoff.ne
  have e := ContinuousWithinAt.eqOn_const_closure (fun t ht =>
    ((h.mass.sub g.mass) t (hcl ▸ ht)).mono Ioc_subset_Icc_self) hsame
  rw [hcl] at e
  exact fun t ht => sub_eq_zero.mp (e ht)

/-- No spontaneous mass for a ≤ 1/4 at a finite cutoff and zero source.
For a constant a = 3α/(4π) the threshold is α = π/3. -/
theorem LadderGap.no_gap (h : LadderGap a L 0 M P)
    (ha : ∀ t ∈ Ioo 0 L, a t ∈ Icc 0 (1 / 4)) :
    ∀ t ∈ Icc 0 L, M t = 0 :=
  fun _ ht => h.unique (ladder_zero a h.cutoff) ha ht

end Zitter.MassScale
