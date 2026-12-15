/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MatchedRadius

/-!
# Two explicit current curves of the equal Loss--Yau pair

The massless case gives the unit lightlike helix. At positive
mass the very same loop carries oscillatory motion. A straight
axis path realizes the upper bound on spatial displacement.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

theorem lossClock_rate (m : ℝ) (x : Spacetime) :
    currentRate (lossClock m x) = basis 0 + (-cos (2*m*x 0)) • hopfUnit x :=
  currentRate_eq (lossClock_density_pos _ _).ne' (lossClock_flow _ _)

theorem lossClock_run (h : ∀ r, HasDerivAt σ (hopfUnit (σ r)) r)
    (e : ∀ r, σ r 0 = 0) (m t : ℝ) :
    CurrentStep (lossClock m) (hopfRun σ (-1) m 0) t := by
  have k := hopfRun_time e (-1) m t
  refine ⟨k, lossClock_density_pos _ _, ?_⟩
  rw [lossClock_rate, k]
  have d := hopfRun_deriv h (-1) m 0 t
  rwa [massTurn, neg_one_mul, Complex.neg_re, Complex.exp_ofReal_mul_I_re] at d

theorem lossClock_light (m : ℝ) (x : Spacetime) (t : x 0 = 0) :
    Q (waveCurrent (lossClock m x)) = 0 := by
  rw [hopf_rate_null_iff (lossClock_density_pos m x).ne' (lossClock_rate m x), t]
  norm_num

/-- A unit-speed circle through (-1,0,0), on the time-zero slice. -/
def equatorArc (s : ℝ) : Spacetime := ![0,-cos s,-sin s,0]

theorem equatorArc_examples :
    equatorArc 0 = -basis 1 ∧ equatorArc π = basis 1 ∧
    ‖hopfU (equatorArc 0)‖ = 1 := by
  have a (s) : hopfV (equatorArc s) = 0 := by
    have p : lossDen (equatorArc s) = 2 := by
      simp [lossDen, equatorArc]
      linarith [sin_sq_add_cos_sq s]
    rw [hopfV,p]
    apply Complex.ext <;> simp [equatorArc]
  refine ⟨?_,?_,(hopfU_bound _).2.mpr (a _)⟩ <;> funext i <;> fin_cases i <;>
    norm_num [equatorArc, basis, Pi.single_apply, Fin.ext_iff]

theorem equatorArc_deriv (s : ℝ) :
    HasDerivAt equatorArc (hopfUnit (equatorArc s)) s := by
  have p : lossDen (equatorArc s) = 2 := by
    simp [lossDen, equatorArc]
    linarith [sin_sq_add_cos_sq s]
  have h : hopfUnit (equatorArc s) = ![0,sin s,-cos s,0] := by
    rw [hopfUnit,p]
    funext i
    fin_cases i <;> norm_num [equatorArc, lossAxis]
    all_goals nlinarith [sin_sq_add_cos_sq s]
  rw [h]
  have e : HasDerivAt (fun r => -cos r) (sin s) s := by
    simpa only [neg_neg] using! (Real.hasDerivAt_cos s).neg
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact e
  · exact (Real.hasDerivAt_sin s).neg
  exact hasDerivAt_const _ _

theorem lossClock_equator (m t : ℝ) :
    CurrentStep (lossClock m) (hopfRun equatorArc (-1) m 0) t :=
  lossClock_run equatorArc_deriv (fun _ => rfl) m t

theorem massless_equator (s : ℝ) :
    CurrentStep (lossClock 0) (zitterPos (-1)) s ∧
    Q (waveCurrent (lossClock 0 (zitterPos (-1) s))) = 0 ∧
    ∀ t, ¬FirstStop (zitterPos (-1)) s t := by
  have a : hopfRun equatorArc (-1) 0 0 = zitterPos (-1) := by
    funext t i
    fin_cases i <;> simp [hopfRun, massArc, equatorArc, zitterPos, basis,
      div_neg, Fin.ext_iff]
  have d (t) := lossClock_equator 0 t
  rw [a] at d
  refine ⟨d s, ?_, fun t stop => ?_⟩
  · rw [hopf_rate_null_iff (d s).2.1.ne' (lossClock_rate _ _)]
    norm_num
  have h := (d t).2.2
  rw [lossClock_rate] at h
  have p := (pathSpeed_hopf h).symm.trans stop.2.1
  norm_num at p

theorem lossClock_axis (m t : ℝ) :
    CurrentStep (lossClock m) (hopfRun (fun s => s • basis 3) (-1) m 0) t := by
  refine lossClock_run (fun r => ?_) (fun _ => by simp [basis]) m t
  have a : hopfU (r • basis 3) = 0 := by simp [hopfU_zero_iff,basis]
  rw [hopfUnit_axis a]
  simpa only [one_smul] using (hasDerivAt_id' r).smul_const (basis 3)

end Zitter.SelfField
