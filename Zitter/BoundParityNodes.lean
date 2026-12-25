/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityAxis

/-!
# Exactly n distinct upper-component zeros on the open radius
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Shot.axis_unique (h : Shot k e V F) (he : 0 ≤ e) (v : Electric z V Z) {i : ℕ}
    (hr : 0 < r) (hs : 0 < s) (p : F r = π / 2 + (i : ℝ) * π)
    (q : F s = π / 2 + (i : ℝ) * π) : r = s := by
  rcases lt_trichotomy r s with j|j|j
  · exact (q.not_gt (crosses hr j h.step (fun _ hx => vertical he v i hx) p.ge)).elim
  · exact j
  exact (p.not_gt (crosses hs j h.step (fun _ hx => vertical he v i hx) q.ge)).elim

theorem Shot.count_nodes (h : Shot k e V F) (v : Electric z V Z) (he : 0 ≤ e)
    (a : 0 ≤ b) (t₁ : Tendsto F atTop (𝓝 (b + n * π)))
    (w : ∀ r, 0 < r → -(π / 2) < F r ∧ F r < π / 2 + n * π)
    (y : ∀ r, 0 < r → (P r = 0 ↔ cos (F r) = 0)) :
    {r | 0 < r ∧ P r = 0}.encard = n := by
  choose t p q using h.axis a t₁
  let f : Fin n → {r | 0 < r ∧ P r = 0} := fun i => ⟨t i,p i,(y _ (p i)).mpr (by
    rw [q i,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero])⟩
  have j : Function.Bijective f := by
    constructor
    · intro i l w
      have e : t i = t l := congrArg Subtype.val w
      have o := q i
      rw [e,q l] at o
      apply Fin.ext
      exact_mod_cast (mul_right_cancel₀ pi_pos.ne' (add_left_cancel o)).symm
    intro r
    obtain ⟨i,w⟩ := axis_index (w r r.property.1).1
      (w r r.property.1).2 ((y _ r.property.1).mp r.property.2)
    exact ⟨i,Subtype.ext (h.axis_unique he v (p i) r.property.1 (q i) w)⟩
  rw [Set.encard,← ENat.card_congr (Equiv.ofBijective f j),ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

theorem Mode.nodes (h : Mode k n e V F) (v : Electric z V Z) (g : Channel k 1 e V P Q)
    (b : Regular P Q) : {r | 0 < r ∧ P r = 0}.encard = n := by
  obtain ⟨c,u,a⟩ := h.simple g b
  refine h.count_nodes v h.energy.1 (edge_bounds h.energy).1.le h.far ?_ ?_
  · intro r hr
    have t := h.bounds v hr
    exact ⟨t.2.1,by linarith only [t.2.2,pi_pos]⟩
  intro r hr
  rw [(a r hr).1,large,mul_eq_zero,mul_eq_zero]
  simp [u,(exp_pos _).ne']

/-- The energy is independent of the choice of shooting variables:
in the open gap it is the unique energy supporting a regular radial
spinor with exactly n zeros of its upper component. -/
theorem Ion.node_label (v : Ion z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (n : ℕ) (e : ℝ) :
    energyAt k V n = e ↔ e ∈ Ioo (-1 : ℝ) 1 ∧
      ∃ P Q, Channel k 1 e V P Q ∧ Regular P Q ∧ {r | 0 < r ∧ P r = 0}.encard = n := by
  constructor
  · rintro rfl
    obtain ⟨F,f⟩ := v.mode hk n
    exact ⟨⟨f.level.1,f.energy.2⟩,_,_,f.channel,f.reg,f.nodes v.toElectric f.channel f.reg⟩
  rintro ⟨a,P,Q,h,b,t⟩
  obtain ⟨m,rfl⟩ := (show e ∈ range (energyAt k V) from
    (v.spectrum hk).symm ▸ ⟨⟨a.1,P,Q,h,b⟩,a.2⟩)
  obtain ⟨_,f⟩ := v.mode hk m
  have w : (m : ℕ∞) = n := (f.nodes v.toElectric h b).symm.trans t
  rw [show n = m by exact_mod_cast w.symm]

end Zitter.BoundElectron.Parity
