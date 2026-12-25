/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityIdentity

/-!
# Monotonicity and rigidity of the comparison current
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem Pair.cont_free (h : Pair k e V F G) (v : Electric z V Z) :
    ContinuousOn (freePart k e V F G) (Ioi 0) := by
  intro r hr
  have a := (h.minus.channel.upper _ hr).continuousAt
  have b := (h.plus.channel.upper _ hr).continuousAt
  have c := (h.minus.channel.lower _ hr).continuousAt
  have d := (h.plus.channel.lower _ hr).continuousAt
  have t := v.cont.continuousAt (lt_mem_nhds (mem_Ioi.mp hr))
  exact (((a.mul b).sub (c.mul d)).sub
    ((continuousAt_const.sub t).mul ((a.mul b).add (c.mul d)))).continuousWithinAt

theorem Pair.cont (h : Pair k e V F G) :
    ContinuousOn (response k F G) (Ioi 0) :=
  fun _ hr => (h.step hr).continuousAt.continuousWithinAt

/-- Use a=1 for an extended nucleus and a=-1 for a screening cloud. -/
theorem Pair.change (h : Pair k e V F G) (v : Electric z V Z)
    (m : MonotoneOn (fun x => a * Z x) (Ioi 0)) (hr : 0 < r) (i : r ≤ s)
    (p : ∀ x ∈ Icc r s, response k F G x ≤ 0) :
    a * flux k e V Z F G s ≤ a * flux k e V Z F G r ∧
      ((∀ x ∈ Icc r s, response k F G x < 0) → a * Z r < a * Z s →
        a * flux k e V Z F G s < a * flux k e V Z F G r) := by
  have l : Icc r s ⊆ Ioi 0 := fun _ b => hr.trans_le b.1
  have c : ContinuousOn (fun x => a * freePart k e V F G x) (Icc r s) :=
    continuousOn_const.mul ((h.cont_free v).mono l)
  have d (x : ℝ) (hx : x ∈ Ico r s) :
      HasDerivWithinAt (fun y => a * freePart k e V F G y + response k F G y * (a * Z x))
        0 (Ici x) x := by
    have t := (h.fix v (hr.trans_le hx.1)).const_mul a
    rw [mul_zero] at t
    convert t using 1
    ext
    ring
  have f (x : ℝ) : a * flux k e V Z F G x =
      a * freePart k e V F G x + response k F G x * (a * Z x) := by
    unfold flux current freePart response
    ring
  rw [f s,f r]
  exact ⟨monotone_factor i c (h.cont.mono l) (m.mono l) p d,
    fun w t => strict_factor i c (h.cont.mono l) (m.mono l) w d t⟩

theorem Pair.sign (h : Pair k e V F G) (v : Electric z V Z)
    (m : MonotoneOn (fun x => a * Z x) (Ioi 0)) (hr : 0 < r)
    (p : ∀ x ∈ Ioc 0 r, response k F G x ≤ 0) : a * flux k e V Z F G r ≤ 0 := by
  have t := (h.flux_left v).const_mul a
  rw [mul_zero] at t
  apply ge_of_tendsto t
  filter_upwards [Ioc_mem_nhdsGT hr] with x hx using
    (h.change v m hx.1 hx.2 (fun _ u => p _ ⟨hx.1.trans_le u.1,u.2⟩)).1

end Zitter.BoundElectron.Parity
