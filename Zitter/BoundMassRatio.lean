/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSecant

/-!
# Stability of the small-to-large component ratio in the mass
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m n z r R M : ℝ} {V : ℝ → ℝ} {a b : Orbital}

/-- At a fixed positive radius both components have a uniform bound on the whole
inner interval relative to the upper component at that radius. -/
theorem Fits.inward (f : Fits m z V a) (hm : m ≤ M) (hr : 0 < r) (h : r ≤ R) :
    a.P r ≤ exp (2 * M * z * R) * a.P R := by
  have hp := hr.trans_le h
  have i := f.radial.left_comparison f.mass f.charge f.subcritical f.above f.bound
    f.bounds f.pos f.lower hr hp h
  have t := (div_le_div_iff₀ (ground_pos (2 * m) z hr) (ground_pos (2 * m) z hp)).mp i
  have w : ground (2 * m) z r ≤ exp (2 * M * z * R) * ground (2 * m) z R := by
    have u := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) f.charge.le) hp.le
    have v := mul_pos (mul_pos f.mass f.charge) hr
    rw [ground, ground, mul_left_comm, ← exp_add]
    exact mul_le_mul (rpow_le_rpow hr.le h (root_pos f.charge f.subcritical).le)
      (exp_le_exp.mpr (by linarith only [u, v])) (exp_pos _).le (by positivity)
  apply le_of_mul_le_mul_right _ (ground_pos (2 * m) z hp)
  refine t.trans ?_
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left w (f.pos _ hp).le

theorem Fits.mass_lipschitz (f : Fits m z V a) (g : Fits n z V b) :
    |b.E - a.E| ≤ |n - m| := by
  obtain ⟨e, l, u⟩ := f.mass_secant g
  rw [e, abs_mul, abs_of_pos ((root_pos f.charge f.subcritical).trans_le l)]
  exact mul_le_of_le_one_right (abs_nonneg _) u

theorem Fits.mass_cross_bound (f : Fits m z V a) (g : Fits n z V b) (hr : 0 < r) :
    (b.E - a.E) * mixed a b r - (n - m) * scalar a b r ≤
      2 * |n - m| * (a.P r * b.P r) := by
  have t := f.mass_lipschitz g
  have l := (abs_le.mp t).2
  have i := mul_nonneg (f.components _ hr).1 (g.components _ hr).1
  have u := (mul_pos (f.pos _ hr) (g.pos _ hr)).le
  have k := mul_le_mul (f.components _ hr).2.le (g.components _ hr).2.le
    (g.components _ hr).1 (f.pos _ hr).le
  unfold mixed scalar
  linarith only [mul_le_mul_of_nonneg_right l (add_nonneg u i),
    mul_le_mul_of_nonneg_right (neg_le_abs (n - m)) (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_right (le_abs_self (n - m)) (sub_nonneg.mpr k)]

theorem Fits.ratio_step (f : Fits m z V a) (g : Fits n z V b) (u : m ≤ M) (v : n ≤ M)
    (hr : 0 < r) (h : r ≤ R) :
    b.Q r / b.P r - a.Q r / a.P r ≤ (2 * exp (2 * M * z * R) ^ 2) * |n - m| * r := by
  let K := exp (2 * M * z * R)
  have up (x : ℝ) (hx : 0 < x) (xt : x ≤ r) :
      a.P x * b.P x ≤ K * a.P r * (K * b.P r) := by
    have t : exp (2 * M * z * r) ≤ K :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left h
        (mul_nonneg (mul_nonneg zero_le_two (f.mass.trans_le u).le) f.charge.le))
    exact mul_le_mul
      ((f.inward u hx xt).trans (mul_le_mul_of_nonneg_right t (f.pos r hr).le))
      ((g.inward v hx xt).trans (mul_le_mul_of_nonneg_right t (g.pos r hr).le))
      (g.pos _ hx).le (mul_pos (exp_pos _) (f.pos _ hr)).le
  let C := 2 * |n - m| * (K * a.P r * (K * b.P r))
  have l := (f.regular.leftP.mul g.regular.leftQ).sub (f.regular.leftQ.mul g.regular.leftP)
  have j : Tendsto (fun s => C * s - (a.P s * b.Q s - a.Q s * b.P s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
      (a := 0))).const_mul C).sub l)
  have e := from_left hr j (fun s hs => ((hasDerivAt_id' s).const_mul C).fun_sub
    (f.mass_wronskian g hs)) (fun x hx xt => by
      rw [mul_one]
      exact sub_nonneg.mpr ((f.mass_cross_bound g hx).trans
        (mul_le_mul_of_nonneg_left (up x hx xt) (by positivity))))
  have i := f.pos r hr
  have t := g.pos r hr
  field_simp
  unfold C K at e
  linarith only [e]

theorem Fits.ratio_distance (f : Fits m z V a) (g : Fits n z V b) (u : m ≤ M) (v : n ≤ M)
    (hr : 0 < r) (h : r ≤ R) :
    |b.Q r / b.P r - a.Q r / a.P r| ≤ (2 * exp (2 * M * z * R) ^ 2) * |n - m| * r := by
  refine abs_le.mpr ⟨?_, f.ratio_step g u v hr h⟩
  have w := g.ratio_step f v u hr h
  rw [abs_sub_comm] at w
  linarith only [w]

end Zitter.BoundElectron
