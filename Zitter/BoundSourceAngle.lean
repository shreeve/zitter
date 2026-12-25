/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountInterval

/-!
# Stability of the radial angle between two equal-energy states
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r R ε : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

/-- The Wronskian, controlled at the singular endpoint by the growth of its
companion inner product. The two energies agree. -/
theorem Fits.source_step (f : Fits m z V a) (g : Fits m z W b)
    (e : b.E = a.E) (p : 0 ≤ ε) (v : ∀ s, 0 < s → V s - W s ≤ ε / s)
    (hr : 0 < r) (h : r ≤ R) :
    b.Q r / b.P r - a.Q r / a.P r ≤ exp (2 * m * z * R) / root z * ε := by
  have j := root_pos f.charge f.subcritical
  let A := ε / (2 * root z)
  let K := fun s => exp (2 * m * z * s)
  let F := fun s => A * K s * mixed a b s - (a.P s * b.Q s - a.Q s * b.P s)
  have l : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have u := f.regular
    have w := g.regular
    have c : Continuous K := by unfold K; fun_prop
    simpa [F, mixed] using (((c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul A).mul
      ((u.leftP.mul w.leftP).add (u.leftQ.mul w.leftQ))).sub
        ((u.leftP.mul w.leftQ).sub (u.leftQ.mul w.leftP))
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt F
      ((A * (K s * (2 * m * z)) * mixed a b s +
        A * K s * deriv (mixed a b) s) - (b.E - a.E + V s - W s) * mixed a b s) s := by
    have c : HasDerivAt K (K s * (2 * m * z)) s := by
      simpa [K] using ((hasDerivAt_id' s).const_mul (2 * m * z)).exp
    exact (((c.const_mul A).mul (f.mixed_log g hs).1).sub (f.radial.wronskian g.radial hs))
  have hm := f.mass
  have hz := f.charge
  have t : 0 ≤ F r := from_left hr l d (by
    intro s hs _
    have y := f.pair_pos g hs
    have q : 1 ≤ K s := one_le_exp (by positivity)
    have i := mul_le_mul_of_nonneg_left (f.mixed_log g hs).2
      (show 0 ≤ A * K s by unfold A K; positivity)
    have k : A * (K s * (2 * m * z)) * mixed a b s +
        A * K s * (2 * (root z / s - m * z) * mixed a b s) =
        K s * (ε / s) * mixed a b s := by
      unfold A
      field_simp
      ring
    have u := (v s hs).trans (le_mul_of_one_le_left (div_nonneg p hs.le) q)
    rw [e, sub_self, zero_add]
    linarith only [i, k, mul_le_mul_of_nonneg_right u y.le])
  have i := f.pos r hr
  have k := g.pos r hr
  have u := (f.components r hr).2.le
  have w := (g.components r hr).2.le
  have y : mixed a b r ≤ 2 * (a.P r * b.P r) := by
    unfold mixed
    linarith only [mul_le_mul u w (g.components r hr).1 i.le]
  have q : K r ≤ K R := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))
  have c := mul_le_mul (mul_le_mul_of_nonneg_left q (show 0 ≤ A by unfold A; positivity))
    y (f.pair_pos g hr).le (by unfold A K; positivity)
  have o : a.P r * b.Q r - a.Q r * b.P r ≤ A * K R * (2 * (a.P r * b.P r)) :=
    (sub_nonneg.mp t).trans c
  unfold A K at o
  field_simp at o ⊢
  linarith only [o]

theorem Fits.source_angle (f : Fits m z V a) (g : Fits m z W b)
    (e : b.E = a.E) (p : 0 ≤ ε) (v : ∀ s, 0 < s → |W s - V s| ≤ ε / s)
    (hr : 0 < r) (h : r ≤ R) :
    |b.Q r / b.P r - a.Q r / a.P r| ≤ exp (2 * m * z * R) / root z * ε := by
  refine abs_le.mpr ⟨?_, f.source_step g e p (fun s hs => by
    linarith only [(abs_le.mp (v s hs)).1]) hr h⟩
  linarith only [g.source_step f e.symm p (fun s hs => (abs_le.mp (v s hs)).2) hr h]

end Zitter.BoundElectron
