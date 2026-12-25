/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDilation

/-!
# An inner bound on the kinetic energy from positivity of the lower component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Strict positivity, including in a cavity inside an empty shell. -/
theorem Fits.small_pos (f : Fits m z V a) (hr : 0 < r) : 0 < a.Q r := by
  refine (f.lower _ hr).1.lt_of_ne ?_
  intro e
  have j : IsLocalMin a.Q r := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact e.ge.trans (f.lower s hs).1
  have k := j.hasDerivAt_eq_zero (f.radial.lower _ hr)
  rw [← e, zero_div, sub_zero, mul_eq_zero] at k
  have i := k.resolve_right (f.pos _ hr).ne'
  have d : AntitoneOn a.Q (Ici r) := by
    apply downstream hr f.radial.lower
    intro s hs
    have t := hr.trans_le hs
    have u := f.source.potential hr t hs
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith) (f.pos _ t).le).trans
      (div_nonneg (f.lower _ t).1 t.le))
  have g : 0 ≤ -a.P r := by
    apply from_right (H := fun r => -a.P r) hr (by simpa using f.regular.rightP.neg)
      (fun s hs => (f.radial.upper _ hs).neg)
    intro s hs
    have t := hr.trans_le hs
    have l := (d (mem_Ici.mpr le_rfl) hs hs).trans e.ge
    exact neg_nonpos.mpr (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by linarith [f.mass, f.energy, (f.bounds _ t).2]) l).trans
        (div_nonneg (f.pos _ t).le t.le)))
  exact (f.pos _ hr).not_ge (neg_nonneg.mp g)

/-- For a monotone attractive potential the logarithmic derivative in the
Riccati equation controls the local kinetic energy, with no cap on the
central depth. -/
theorem Fits.kinetic (f : Fits m z V a) (hr : 0 < r) :
    (a.E - m - V r) * a.P r * r ≤ 3 * a.Q r := by
  let k := a.E - m - V r
  let Y := fun s => a.Q s / a.P s
  have y (s : ℝ) (hs : 0 < s) : 0 ≤ Y s ∧ Y s ≤ 1 :=
    ⟨div_nonneg (f.lower _ hs).1 (f.pos _ hs).le,
      (div_le_one (f.pos _ hs)).mpr (f.components s hs).2.le⟩
  have i (s : ℝ) (hs : 0 < s) : HasDerivAt Y (ratioField m a.E V s (Y s)) s := by
    refine ((f.radial.lower _ hs).fun_div (f.radial.upper _ hs)
      (f.pos _ hs).ne').congr_deriv ?_
    have := f.pos _ hs
    unfold ratioField Y
    field_simp
    ring
  let H := fun s : ℝ => 3 * s ^ 2 * Y s - k * s ^ 3
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt H (3 * s ^ 2 * ((V r - V s) + (m + a.E - V s) * Y s ^ 2)) s := by
    refine (((((hasDerivAt_id' s).pow 2).const_mul 3).mul (i _ hs)).sub
      (((hasDerivAt_id' s).pow 3).const_mul k)).congr_deriv ?_
    simp only [ratioField, k, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have x := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have l : Tendsto (fun s => 3 * s ^ 2 * Y s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (x.pow 2).const_mul 3 : Tendsto (fun s : ℝ => 3 * s ^ 2)
        (𝓝[>] 0) (𝓝 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_nonneg (by positivity) (y s hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs using
        mul_le_of_le_one_right (by positivity) (y s hs).2
  have t := from_left hr (by simpa using l.sub ((x.pow 3).const_mul k)) d (fun s hs sr =>
    mul_nonneg (by positivity) (add_nonneg
      (sub_nonneg.mpr (f.source.potential hs hr sr))
      (mul_nonneg (by linarith [f.mass, f.energy, (f.bounds _ hs).2]) (sq_nonneg _))))
  unfold H Y k at t
  have := f.pos _ hr
  field_simp at t
  rw [zero_mul] at t
  linarith only [nonneg_of_mul_nonneg_right t (sq_pos_of_pos hr)]

end Zitter.BoundElectron
