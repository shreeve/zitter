/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnAux

/-!
# Upper comparison for a Riccati trace
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {r z : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Use a lower bound on the quadratic loss. The discrepancy of the
denominator from one is kept in the inequality. -/
theorem quotient_upper {x c s : ℝ} {H G : ℝ → ℝ}
    (h : HasDerivAt H x r) (g : HasDerivAt G (-s) r)
    (p : 0 ≤ H r) (q : 0 ≤ G r) (nc : 0 ≤ c) (u : x + s * H r ^ 2 ≤ -c) :
    ∃ y, HasDerivAt (fun t => H t / (1 + G t * H t)) y r ∧ y ≤ -c + 2 * c * G r * H r := by
  have a : 0 < 1 + G r * H r := by positivity
  refine ⟨_, h.fun_div ((g.mul h).const_add 1) a.ne', ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos a)]
  linarith only [u, show 0 ≤ c * (G r * H r) ^ 2 by positivity,
    show 0 ≤ c * (G r * H r) ^ 3 by positivity]

theorem Fits.sn_deriv (f : Fits 1 z V a) (hr : 0 < r) (v : V r = point z r) :
    ∃ y, HasDerivAt (tinTrace z a) y r ∧
      y ≤ -((a.E - root z) * ground 1 z r ^ 2) ∧
      y + mixing 1 a.E z V r * (ground 1 z r *
        (tilt z a.P a.Q r / parallelPart z a.P a.Q r)) ^ 2 =
        -((a.E - root z) * ground 1 z r ^ 2) := by
  have k := frame_sign f.charge (f.pos _ hr) (f.lower _ hr).1 (f.lower _ hr).2
  have i := mixing_positive f.mass f.energy f.charge f.subcritical hr (f.bounds _ hr).2
  refine ⟨_, f.radial.riccati_comparison f.charge f.subcritical hr k.1, ?_, ?_⟩
  · rw [v, one_mul, sub_self]
    linarith only [mul_nonneg i.le (sq_nonneg (ground 1 z r *
      (tilt z a.P a.Q r / parallelPart z a.P a.Q r)))]
  · rw [v, one_mul, sub_self]
    ring

theorem Fits.sn_trace_drop (f : Fits 1 z V a) {R : ℝ} (p : 0 < R)
    (v : ∀ r, R ≤ r → V r = point z r) :
    AntitoneOn (tinTrace z a) (Ici R) := by
  have k : 0 ≤ a.E - root z := by linarith only [f.floor]
  have h (s : ℝ) (hs : R ≤ s) :
      HasDerivAt (tinTrace z a) (deriv (tinTrace z a) s) s ∧ deriv (tinTrace z a) s ≤ 0 := by
    obtain ⟨y, d, i, _⟩ := f.sn_deriv (p.trans_le hs) (v s hs)
    rw [d.deriv]
    exact ⟨d, i.trans (neg_nonpos.mpr (by positivity))⟩
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun _ hr => (h _ hr).1.continuousAt.continuousWithinAt)
    (fun _ hr => (h _ (interior_subset hr)).1.hasDerivWithinAt)
    (fun _ hr => (h _ (interior_subset hr)).2)

end Zitter.BoundElectron
