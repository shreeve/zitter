/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTentCharges

/-!
# Two reversals suffice in any annulus at any subcritical coupling
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

theorem ForceBand.cartesian_levels (v : ForceBand Z z V) (l : ℕ) :
    let k := (l : ℝ) + 1
    IsLeast (angularLevels l true V) (bandLevel k V) ∧
    IsLeast (angularLevels (l + 1) false V) (bandLevel (-(k + 1)) V) := by
  intro k
  have hk : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  have i := v.level (Or.inr hk)
  have j := v.level (k := -(k + 1)) (Or.inl (by linarith only [hk]))
  exact ⟨v.cartesian _ _ (by simpa [signedMass,k] using i.1) i.2,
    v.cartesian _ _ (by simpa [signedMass,k] using j.1) j.2⟩

/-- An annulus of arbitrary width, arbitrary nonzero subcritical
central charge, and an arbitrarily small upper bound ρ on the change
in r² times the field. Both energies are the *same* as those of q.
There are exactly two sign changes in the voltage difference. -/
theorem local_doublet (l : ℕ) (p : 0 < ρ) (v : ρ < q) (u : q + ρ < 1)
    (ha : 0 < a) (i : a < b) (j : b < c) (m : c < d) :
    ∃ w : I × I, w.1 ∈ Ioo (0 : I) 1 ∧ w.2 ∈ Ioo (0 : I) 1 ∧
      let L := ripple (shellTent ρ a b) (shellTent ρ b c) (shellTent ρ c d) w
      let V := point q + L
      FieldChange ρ L ∧ StrictMonoOn V (Ioi 0) ∧
      (∀ r, 0 < r → r ≤ a ∨ d ≤ r → V r = point q r) ∧
      (∀ r, 0 < r → r ≤ b ∨ c ≤ r → point q r ≤ V r) ∧
      (∀ r ∈ Icc b c, V r ≤ point q r) ∧ Alternating V (point q) ∧
      ∃ e E : ℝ,
        IsLeast (angularLevels l true (point q)) e ∧
        IsLeast (angularLevels (l + 1) false (point q)) E ∧
        IsLeast (angularLevels l true V) e ∧
        IsLeast (angularLevels (l + 1) false V) E := by
  have hb := ha.trans i
  have hc := hb.trans j
  have h : ThreeLobes ρ a b c d (shellTent ρ a b) (shellTent ρ b c) (shellTent ρ c d) :=
    ⟨shellTent_lobe p ha i,shellTent_lobe p hb j,shellTent_lobe p hc m⟩
  let k := (l : ℝ) + 1
  have hk : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  have hn : 1 ≤ k + 1 := by linarith only [hk]
  obtain ⟨w,x,t,f,g⟩ := h.tune hk v u
  refine ⟨w,x,t,?_⟩
  intro L V
  have B : ForceBand (q + ρ) (q - ρ) V := (h.field w).band v u
  have y := le_add_of_nonneg_right (a := q) p.le
  have qp := p.trans v
  have qu := y.trans_lt u
  have z := (screen_point qp qu).toForceBand.cartesian_levels l
  have n := B.cartesian_levels l
  have z₁ := band_point_level (Or.inr hk) qp qu
  have z₂ := (band_point_level (Or.inl (neg_le_neg hn)) qp qu).trans
    (circular_point_energy hn qp qu)
  have e₁ : bandLevel k V = bandLevel k (point q) := g.csInf_eq.trans z₁.symm
  have e₂ : bandLevel (-(k + 1)) V = bandLevel (-(k + 1)) (point q) :=
    f.csInf_eq.trans z₂.symm
  refine ⟨h.field w,(h.field w).strict v,?_,?_,?_,
    B.must_alternate hk qp y g f (h.ne w t.2 q) (h.agree _ q),
    bandLevel k (point q),bandLevel (-(k + 1)) (point q),z.1,z.2,?_,?_⟩
  · intro r hr o
    exact add_eq_left.mpr (h.off w hr o)
  · intro r hr o
    exact le_add_of_nonneg_right (h.outside_positive w hr o)
  · intro r hr
    exact add_le_of_nonpos_right (h.middle_negative w (hb.trans_le hr.1) hr)
  · rw [← e₁]
    exact n.1
  rw [← e₂]
  exact n.2

end Zitter.BoundElectron
