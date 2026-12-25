/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseShot

/-!
# One angular trajectory satisfying both endpoint restrictions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {c R : ℝ}

/-- The shooting data at radius one form a compact rectangle. Every
finite collection of constraints on the angle is simultaneously attainable. -/
theorem phase_match (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (v : PhaseSource k V) (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (g : ContinuousOn V (Ioi 0))
    (p : ∃ y : ℝ, 0 < y ∧ ∀ x, 1 ≤ x → y ≤ effective V x)
    (h : 2 * R + z ≤ |k| * sin (2 * c)) (hc : 0 < c) :
    ∃ E ∈ Ico (0 : ℝ) 1, ∃ F : ℝ → ℝ,
      (∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r) ∧
      ∀ r, 0 < r → F r ∈ Icc (startAngle k) (π / 4) ∧
        (0 ≤ F r ∨ 0 ≤ E - 1 - V r) ∧ (r ≤ R → F r ≤ startAngle k + c) := by
  obtain ⟨f, i, d, u⟩ := phase_family k one_pos hz w g
  let S := (Icc (0 : ℝ) 1) ×ˢ Icc (startAngle k) (π / 4)
  let T := fun r : Ioi (0 : ℝ) => {x : ℝ × ℝ | f x r ∈ Icc (startAngle k) (π / 4) ∧
    (0 ≤ f x r ∨ 0 ≤ x.1 - 1 - V r) ∧ ((r : ℝ) ≤ R → f x r ≤ startAngle k + c)}
  have a : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have j (t : Ioi (0 : ℝ)) : IsClosed (T t) := by
    have v₁ := u t t.property
    have v₂ : IsClosed {x : ℝ × ℝ | (t : ℝ) ≤ R → f x t ≤ startAngle k + c} := by
      by_cases l : (t : ℝ) ≤ R
      · simp only [l, true_implies]
        exact isClosed_le v₁ continuous_const
      simp [l]
    exact (isClosed_Icc.preimage v₁).inter
      (((isClosed_le continuous_const v₁).union (isClosed_le continuous_const
        ((continuous_fst.sub continuous_const).sub continuous_const))).inter v₂)
  have n (l : Finset (Ioi (0 : ℝ))) : (S ∩ ⋂ r ∈ l, T r).Nonempty := by
    obtain ⟨A, B, hA, r, q⟩ := cover_radii l
    obtain ⟨E, he, y, dy, z₁⟩ := phase_shot hk hz hu v w g p h hc hA (r.1.trans r.2)
    let x := (E, y 1)
    refine ⟨x, ⟨he, (z₁ 1 r).1⟩, mem_iInter₂.mpr ?_⟩
    intro t ht
    have e := ray_phase_unique one_pos (d x) dy (i x) t.property
    change f x t ∈ Icc (startAngle k) (π / 4) ∧ (0 ≤ f x t ∨ 0 ≤ E - 1 - V t) ∧
      ((t : ℝ) ≤ R → f x t ≤ startAngle k + c)
    rw [e]
    exact z₁ _ (q t ht)
  obtain ⟨x, hx, tx⟩ := a.inter_iInter_nonempty T j n
  have t (r : ℝ) (hr : 0 < r) : x ∈ T ⟨r, hr⟩ := mem_iInter.mp tx _
  exact ⟨x.1, ⟨hx.1.1, phase_below p hx.1.2 (d x) (fun _ hr => (t _ hr).1.2)⟩,
    f x, d x, t⟩

/-- The shooting solution cannot touch the lower vertical axis, even if
there is a point charge at zero. -/
theorem phase_open (v : PhaseSource k V) (he : 0 ≤ E)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (w : ∀ r, 0 < r → startAngle k ≤ F r) (hr : 0 < r) :
    -(π / 2) < F r := by
  have i (x : ℝ) (p : 0 < x) := (start_range k).1.trans (w _ p)
  refine (i _ hr).lt_of_ne ?_
  intro y
  have a : IsLocalMin F r := by
    filter_upwards [lt_mem_nhds hr] with x hx using y.ge.trans (i x hx)
  have b := a.hasDerivAt_eq_zero (d r hr)
  rw [phaseField, ← y, show 2 * (-(π / 2)) = -π by ring, cos_neg,
    cos_pi, sin_neg, sin_pi] at b
  linarith only [b, v.nonpos hr, he]

end Zitter.BoundElectron
