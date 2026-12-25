/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalTrial

/-!
# The distinguished phase depends continuously on the energy
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem Electric.wide_continuous (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (al : a ≤ 0) (hr : 0 < r) :
    ContinuousOn (fun e => trial k e V r) (Icc a (1 - a)) := by
  obtain ⟨c,R,p,u,d,h⟩ := wide_cut hk v.subcritical al
  obtain ⟨f,i,j,m⟩ := phase_family k d v.pos v.box v.cont
  let S := Icc (startAngle k - c) (startAngle k + c)
  let T := Icc a (1 - a)
  have b (x : T) := v.trial_wide hk al x.property
  let g : T → S := fun x => ⟨trial k x V R,
    (b x).band_wide v al x.property p u d h (right_mem_Ioc.mpr d)⟩
  have q (x : T) (y : ℝ) (hy : 0 < y) : f (x,g x) y = trial k x V y :=
    ray_phase_unique d (j _) (b x).step (i _) hy
  have t : Continuous g := by
    apply continuous_of_isClosed_graph
    let W (y : Ioc (0 : ℝ) R) := {x : T × S | f (x.1,x.2) y ∈ S}
    have l (y : Ioc (0 : ℝ) R) : IsClosed (W y) :=
      isClosed_Icc.preimage ((m _ y.property.1).comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)))
    have o : g.graph = ⋂ y, W y := by
      ext ⟨x,s⟩
      change g x = s ↔ _
      rw [mem_iInter]
      constructor
      · rintro rfl y
        change f (x,g x) y ∈ S
        rw [q x _ y.property.1]
        exact (b x).band_wide v al x.property p u d h y.property
      intro w
      have z₀ : Shot k x V (f (x,s)) := by
        refine ⟨hk,j _,c,p,u,?_⟩
        filter_upwards [Ioc_mem_nhdsGT d] with y hy
        have z₁ : f (x,s) y ∈ S := w ⟨y,hy⟩
        exact abs_le.mpr ⟨by linarith only [z₁.1],by linarith only [z₁.2]⟩
      exact Subtype.ext (((b x).agree z₀ d).trans (i _))
    rw [o]
    exact isClosed_iInter l
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((m _ hr).comp (continuous_subtypeVal.prodMk (continuous_subtypeVal.comp t))).congr
    (fun x => q x r hr)

theorem Electric.trial_continuous (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (al : a ≤ 0) (hr : 0 < r) :
    ContinuousOn (fun e => trial k e V r) (Icc a 1) :=
  (v.wide_continuous hk al hr).mono (Icc_subset_Icc le_rfl (by linarith only [al]))

end Zitter.BoundElectron.Parity
