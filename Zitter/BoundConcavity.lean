/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngleFlux
import Zitter.BoundEnclosed

/-!
# Strict concavity of the 1s level in the spherical charge measure
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z w t u : ℝ} {V W U : ℝ → ℝ} {a b c : Orbital}

/-- If the middle potential is the pointwise mixture then the 1s energy is at
least the same mixture of the energies, with equality only for identical
potentials on the open ray. No common total charge is required. -/
theorem Fits.concavity (f : Fits m z V a) (g : Fits m w W b) (h : Fits m u U c)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ r, 0 < r → W r = (1 - t) * V r + t * U r) :
    (1 - t) * a.E + t * c.E ≤ b.E ∧
    ((1 - t) * a.E + t * c.E = b.E → EqOn V U (Ioi 0)) := by
  let e := b.E - ((1 - t) * a.E + t * c.E)
  let v := fun r => (1 - t) * angleCoefficient m V W a b r * angleGap a b r ^ 2
  let w' := fun r => t * angleCoefficient m U W c b r * angleGap c b r ^ 2
  let F := fun r => (1 - t) * angleFlux a b r + t * angleFlux c b r
  let D := fun r => e * density b.P b.Q r - v r - w' r
  have i := sub_pos.mpr ht.2
  have j := ht.1
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt F (D r) r := by
    refine (((f.angle_flux g hr).const_mul (1 - t)).add
      ((h.angle_flux g hr).const_mul t)).congr_deriv ?_
    unfold D v w' e
    rw [hv _ hr]
    ring
  have l {L : Filter ℝ} (p : ∀ᶠ r in L, 0 < r) (b' : Tendsto (density b.P b.Q) L (𝓝 0)) :
      Tendsto F L (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((f.angle_limit g p b').const_mul (1 - t)).add
      ((h.angle_limit g p b').const_mul t)
  have x (r : ℝ) (hr : 0 < r) : 0 ≤ v r :=
    mul_nonneg (mul_pos i (f.angle_pos g hr)).le (sq_nonneg _)
  have y (r : ℝ) (hr : 0 < r) : 0 ≤ w' r :=
    mul_nonneg (mul_pos j (h.angle_pos g hr)).le (sq_nonneg _)
  rcases lt_or_ge ((1 - t) * a.E + t * c.E) b.E with k|k
  · exact ⟨k.le, fun a => (k.ne a).elim⟩
  have n (r : ℝ) (hr : 0 < r) : e * density b.P b.Q r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (density_positive (g.pos _ hr) b.Q).le
  have q := vanish_of_decreasing (l self_mem_nhdsWithin g.regular.density_limits.1)
    (l (eventually_gt_atTop _) g.regular.density_limits.2) d (fun r hr => by
      unfold D
      linarith only [n r hr, x r hr, y r hr])
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (density_positive (g.pos _ one_pos) b.Q)
    have s := (q 1 one_pos).2
    unfold D e at s
    linarith only [s, x 1 one_pos, y 1 one_pos]
  · intro _
    have p := f.angle_zero g (fun r hr => by
      have s := (q r hr).2
      unfold D at s
      have a' : v r = 0 := by linarith only [s, n r hr, x r hr, y r hr]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp a').resolve_left (mul_pos i (f.angle_pos g hr)).ne'))
    have r' := h.angle_zero g (fun r hr => by
      have s := (q r hr).2
      unfold D at s
      have a' : w' r = 0 := by linarith only [s, n r hr, x r hr, y r hr]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp a').resolve_left (mul_pos j (h.angle_pos g hr)).ne'))
    exact p.2.trans r'.2.symm

/-- Strict concavity for all pairs of distinct positive spherical charge
measures of strength below one. They can have different total charges,
arbitrary tails, and a point component at the origin. -/
theorem energy_strict_concave (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1) (hn : μ ≠ ν) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) * (orbital μ m).E + t * (orbital ν m).E < (orbital (blend μ ν t) m).E := by
  have i := Ioo_subset_Icc_self ht
  have j := (blend_eval (μ := μ) (ν := ν) i (integrable_const 1) (integrable_const 1)).2
  simp only [integral_const, smul_eq_mul, mul_one] at j
  have v := sub_pos.mpr ht.2
  have p := ht.1
  have g := orbital_spec (blend μ ν t) hm (by rw [j]; positivity) (by
    rw [j]
    linarith only [mul_lt_mul_of_pos_left hu v, mul_lt_mul_of_pos_left hu' p])
  have q := (orbital_spec μ hm hz hu).concavity g (orbital_spec ν hm hz' hu') ht
    (fun _ hr => blend_potential μ ν i hr)
  exact q.1.lt_of_ne (fun e => hn (shells_injective μ ν (q.2 e)))

end Zitter.BoundElectron
