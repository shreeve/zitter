/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleInsertion

/-!
# From a spacelike polarization to the causal photon line

Work on the connected open union of the left and upper half-planes.
The physical prescription is analytic continuation from spacelike
values, followed by insertion on the photon line. No spectral formula
enters the definition of a continuation.
-/

noncomputable section
namespace Zitter.Dressed
open Complex Set Filter Topology MeasureTheory

/-- Invariant momentum squared, approached from above on the real axis. -/
def domain : Set ℂ := {z | z.re < 0} ∪ {z | 0 < z.im}

theorem open_domain : IsOpen domain :=
  (isOpen_lt continuous_re continuous_const).union (isOpen_lt continuous_const continuous_im)

theorem connected_domain : IsPreconnected domain :=
  IsPreconnected.union (-1 + I) (by simp) (by simp)
    (convex_halfSpace_re_lt 0).isPreconnected (convex_halfSpace_im_gt 0).isPreconnected

theorem upper {z : ℂ} (hz : 0 < z.im) : z ∈ domain := Or.inr hz

theorem spacelike {t : ℝ} (ht : 0 < t) : -(t : ℂ) ∈ domain :=
  Or.inl (by simpa using ht)

theorem positive_pole {w : ℝ} (hw : 0 ≤ w) : (w : ℂ) ∉ domain := by
  simp [domain, hw.not_gt]

/-- G is the scalar line multiplying the two fermion propagators.
The physical rule is z G(z) = Π(-z) for spacelike z. -/
structure Continues (E : ℝ → ℝ) (G : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ G domain
  agrees : ∀ t : ℝ, 0 < t → -(t : ℂ) * G (-(t : ℂ)) = E t

variable {E : ℝ → ℝ} {G H : ℂ → ℂ}

theorem Continues.unique (g : Continues E G) (h : Continues E H) :
    EqOn G H domain := by
  let f (t : ℝ) := -(t : ℂ)
  have lim : Tendsto f (𝓝[>] 1) (𝓝[≠] (-1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have c : Continuous f := by unfold f; fun_prop
      simpa [f] using (c.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 1 := ne_of_gt ht
    simpa [f] using ne
  refine g.analytic.eqOn_of_preconnected_of_frequently_eq h.analytic connected_domain
    (show (-1 : ℂ) ∈ domain by simp [domain]) (lim.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pt : 0 < t := zero_lt_one.trans ht
  exact mul_left_cancel₀ (neg_ne_zero.mpr (ofReal_ne_zero.mpr pt.ne'))
    ((g.agrees t pt).trans (h.agrees t pt).symm)

/-- A changed normalization cannot have the same spacelike data. -/
theorem Continues.shift_fails (g : Continues E G) :
    ¬ Continues E (fun z => G z + 1) := by
  intro h
  have e := g.unique h (show (-1 : ℂ) ∈ domain by simp [domain])
  simp at e

/-- A positive distance from every massive pole on a neighborhood of z. -/
theorem separated {z : ℂ} (hz : z ∈ domain) :
    ∃ d > (0 : ℝ), ∀ᶠ x in 𝓝 z, ∀ w : ℝ, 0 ≤ w → d ≤ ‖x - (w : ℂ)‖ := by
  rcases hz with h|h
  · change z.re < 0 at h
    refine ⟨-z.re/2, by linarith, ?_⟩
    filter_upwards [continuous_re.continuousAt.eventually
      (gt_mem_nhds (show z.re < z.re/2 by linarith))] with x hx
    change x.re < z.re/2 at hx
    intro w hw
    apply le_trans _ (abs_re_le_norm _)
    rw [sub_re, ofReal_re]
    linarith [neg_le_abs (x.re-w)]
  change 0 < z.im at h
  refine ⟨z.im/2, by linarith, ?_⟩
  filter_upwards [continuous_im.continuousAt.eventually
    (lt_mem_nhds (show z.im/2 < z.im by linarith))] with x hx
  change z.im/2 < x.im at hx
  intro w _
  exact hx.le.trans (by simpa using (abs_im_le_norm (x-w)).trans' (le_abs_self _))

end Zitter.Dressed
