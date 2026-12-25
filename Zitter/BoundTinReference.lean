/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinAverage

/-!
# Comparing the weighted charge loss with the exact point wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z E : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

theorem Fits.tin_reference (f : Fits m z V a) :
    ((∫ r in Ioi (0 : ℝ), tinLoss m z V r * density a.P a.Q r) / weight a.P a.Q) *
      radialMass m z ≤ ∫ r in Ioi (0 : ℝ), tinLoss m z V r * ground m z r ^ 2 := by
  have hm := f.mass
  have hz := f.charge
  have hu := f.subcritical
  have g := ground_radial m hz hu
  have j := g.floor_localized (ground_regular hm hz hu) hm hz hu
  have i := f.tin_int (fun _ hr => (f.radial.density_cont hr).continuousWithinAt) f.localized.norm
  have k := f.tin_int (fun _ hr => (g.density_cont hr).continuousWithinAt) j.norm
  have t := f.radial.decreasing_reference f.regular f.localized f.source f.pos hm hz hu
    f.floor f.bound f.tin_order i k
  let c := 1 + ratio z ^ 2
  have pc : 0 < c := by unfold c; positivity
  have pm := radialMass_pos hm hz hu
  have e : weight (ground m z) (small m z) = c * radialMass m z := by
    have y : density (ground m z) (small m z) = fun r => c * ground m z r ^ 2 := by
      funext x
      unfold c density small
      ring
    rw [weight, y, integral_const_mul, (ground_sq_int hm hz hu).2]
  have y : (fun r => tinLoss m z V r * density (ground m z) (small m z) r) =
      fun r => c * (tinLoss m z V r * ground m z r ^ 2) := by
    funext r
    unfold c density small
    ring
  rw [e, y, integral_const_mul, mul_div_mul_left _ _ pc.ne'] at t
  exact (le_div_iff₀ pm).mp t

end Zitter.BoundElectron
