/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FamilyLattice

/-!
# Skipping levels on a single momentum line

Use the wide bands [206, 207] and [3470, 3480] in electron mass units.
A bulk coordinate orthogonal to the momentum line is allowed.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem step_bounds (p v : V) (i : ℤ) :
    ‖p + (i : ℝ) • v‖ - ‖p‖ ≤ i.natAbs * ‖v‖ ∧
    i.natAbs * ‖v‖ ≤ ‖p + (i : ℝ) • v‖ + ‖p‖ := by
  have h : ‖(i : ℝ) • v‖ = i.natAbs * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  rw [← h]
  constructor
  · linarith [norm_add_le p ((i : ℝ) • v)]
  · simpa only [add_sub_cancel_left] using norm_sub_le (p + (i : ℝ) • v) p

/-- The muon cannot be one, two or three steps away on a common
integer line, in either orientation. The nearest possible step
counts are four and sixty-seven. -/
theorem family_steps (p v : V) (n k : ℤ) (hp : ‖p‖ = 1)
    (hq : ‖p + (n : ℝ) • v‖ ∈ Icc 206 207)
    (ht : ‖p + (k : ℝ) • v‖ ∈ Icc 3470 3480) :
    4 ≤ n.natAbs ∧ 67 ≤ k.natAbs ∧ ‖v‖ ≤ 52 := by
  obtain ⟨a, b⟩ := step_bounds p v n
  obtain ⟨c, d⟩ := step_bounds p v k
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have hl : 50 * n.natAbs < 3 * k.natAbs := by
    by_contra! h
    have h' : 3 * (k.natAbs : ℝ) ≤ 50 * n.natAbs := by exact_mod_cast h
    linarith [hq.2, ht.1, mul_le_mul_of_nonneg_right h' hv]
  have hu : k.natAbs < 17 * n.natAbs := by
    by_contra! h
    have h' : 17 * (n.natAbs : ℝ) ≤ k.natAbs := by exact_mod_cast h
    linarith [hq.1, ht.2, mul_le_mul_of_nonneg_right h' hv]
  have h4 : 4 ≤ n.natAbs := by omega
  refine ⟨h4, by omega, ?_⟩
  have h4' : (4 : ℝ) ≤ n.natAbs := by exact_mod_cast h4
  linarith [hq.2, mul_le_mul_of_nonneg_right h4' hv]

/-- Even if the labels skip levels, at least 133 different momentum
states lie below the tau in this line. This counts states before any
projection or identification. -/
theorem line_crowding (p v : V) (n k : ℤ) (hp : ‖p‖ = 1)
    (hq : ‖p + (n : ℝ) • v‖ ∈ Icc 206 207)
    (ht : ‖p + (k : ℝ) • v‖ ∈ Icc 3470 3480) :
    ∃ f : Fin 133 → ℤ, Function.Injective f ∧
      Function.Injective (fun i => p + (f i : ℝ) • v) ∧
      ∀ i, ‖p + (f i : ℝ) • v‖ < ‖p + (k : ℝ) • v‖ := by
  obtain ⟨_, _, hv⟩ := family_steps p v n k hp hq ht
  have hne : v ≠ 0 := by
    intro e
    have h := hq.1
    rw [e, smul_zero, add_zero, hp] at h
    norm_num at h
  let f (i : Fin 133) : ℤ := (i.val : ℤ) - 66
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    omega
  refine ⟨f, hf, ?_, ?_⟩
  · intro i j h
    have e := add_left_cancel h
    have he : ((f i : ℝ) - (f j : ℝ)) • v = 0 := by rw [sub_smul, e, sub_self]
    apply hf
    exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hne)
  · intro i
    have hu : (f i).natAbs ≤ 66 := by unfold f; omega
    have h' : ((f i).natAbs : ℝ) ≤ 66 := by exact_mod_cast hu
    linarith [(step_bounds p v (f i)).1, ht.1,
      mul_le_mul h' hv (norm_nonneg _) (by norm_num)]

end Zitter.MassScale
