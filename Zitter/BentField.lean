/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BentWave
import Zitter.ChannelData

/-!
# The tilted solution has a prescribed external field

The potential is continuous through each join. The scalar source
test excludes all nonzero amplitudes of the constructed wave.
A static spinor at rest can therefore test the Dirac bound without
being an example of the coupled problem.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {e L z k t : ℝ} {x : Spacetime} {y : Space}

theorem bendZ_continuous (he : 0 < e) (L : ℝ) :
    Continuous (fun p : ℝ × ℝ => bendZ e L p.1 p.2) := by
  have v := (contDiff_one_iff_deriv.mp (bendTilt_smooth e L)).2
  exact (((bendSlope_smooth e L).continuous.comp continuous_fst).mul
    ((v.comp continuous_fst).sub continuous_snd)).sub
    ((((bendStretch_smooth e L).continuous.comp continuous_fst).mul
      ((bendSign_continuous he).comp continuous_fst)).div_const _)

private theorem bendField_continuous {f g p q r u v : Spacetime → ℝ}
    (cf : Continuous f) (cg : Continuous g) (cp : Continuous p) (cq : Continuous q)
    (cr : Continuous r) (cu : Continuous u) (cv : Continuous v) :
    Continuous (fun x => bendField (1 / 2) (cos (f x)) (sin (f x)) (cos (g x)) (sin (g x))
      (p x) (q x) (r x) (u x) (v x)) := by
  have a := Real.continuous_cos.comp cf
  have b := Real.continuous_sin.comp cf
  have j := Real.continuous_cos.comp cg
  have k := Real.continuous_sin.comp cg
  apply continuous_pi
  intro i
  fin_cases i
  · exact cu.sub (continuous_const.mul ((a.pow 2).sub (b.pow 2)))
  · exact ((j.pow 2).sub (k.pow 2)).mul cq
  · exact (((j.pow 2).sub (k.pow 2)).neg.mul (cp.sub cv)).add
      (((continuous_const.mul j).mul k).mul cr)
  exact ((continuous_const.mul j).mul k).neg.mul cq

private theorem bendGradient_continuous (he : 0 < e) (L : ℝ) (i : Fin 4) :
    Continuous (fun x : Spacetime => bendGradient e L x i) := by
  have c (j : Fin 4) : Continuous (fun x : Spacetime => x j) := continuous_apply j
  have p := ((bendShift_smooth e L).continuous.comp (c 3)).sub (c 1)
  have q := (bendZ_continuous he L).comp ((c 3).prodMk p)
  simp only [Function.comp_def] at p q
  fin_cases i
  · exact continuous_const (y := (0 : ℝ))
  · exact p
  · exact (c 2).neg
  exact q

theorem bentPotential_continuous (he : 0 < e) (L : ℝ) :
    Continuous (bentPotential e L) := by
  have a := bendAngle_smooth he
  have h := bendTilt_smooth e L
  have c (i : Fin 4) : Continuous (fun x : Spacetime => x i) := continuous_apply i
  have f := a.continuous.comp (c 3)
  have g := h.continuous.comp (c 3)
  have u := (contDiff_one_iff_deriv.mp a).2.comp (c 3)
  have v := (contDiff_one_iff_deriv.mp h).2.comp (c 3)
  simp only [Function.comp_def] at f g u v
  have c' := bendGradient_continuous he L
  unfold bentPotential
  exact bendField_continuous f g (c' 1) (c' 2) (c' 3) u v

theorem bent_external (e L : ℝ) (hk : k ≠ 0) :
    ¬ MaxwellSource 1 (bentPotential e L) (bentWave e L k) := by
  intro src
  have p := translated_scalar_source src one_ne_zero (v := basis 1)
    (fun z => by simp [bentPotential, bendField, basis]) 0
  have a : bendLog e L (basis 1) < bendLog e L 0 := by
    norm_num [bendLog, basis, bendShift]
    linarith
  rw [zero_add, bentWave, bentWave, bend_density, bend_density, mul_pow, mul_pow] at p
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (exp_lt_exp.mpr a) (exp_pos _).le
    (by decide : (2:ℕ) ≠ 0)) (sq_pos_of_ne_zero hk)).ne p

end Zitter.SelfField
