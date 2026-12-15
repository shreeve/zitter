/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingRatio

/-!
# A rotating coordinate on the Hopf base

The only path information needed in the polynomial calculation
is its projected motion. The lift may move arbitrarily along
its fibres. The reference light-speed helix is one example.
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

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

/-- Uniform rotation of a complex chart coordinate. -/
def ringPoint (z : ℂ) (ω t : ℝ) : ℂ := z * helixPhase (-ω) t

theorem ringPoint_zero (z : ℂ) (ω : ℝ) : ringPoint z ω 0 = z := by
  rw [ringPoint, helixPhase_zero, mul_one]

theorem ringPoint_examples :
    (∀ t, ringPoint 0 1 t = 0) ∧ ringPoint 1 2 0 = 1 ∧ ringPoint 1 2 (π/2) = -1 := by
  refine ⟨by simp [ringPoint],ringPoint_zero _ _,?_⟩
  rw [ringPoint, helixPhase_neg, helixPhase, show 2*(π/2) = π by ring, Complex.exp_pi_mul_I]
  norm_num

theorem zitter_projection (h : ω ≠ 0) (t : ℝ) :
    zitterPos ω t 0 = t ∧ hopfU (zitterPos ω t) ≠ 0 ∧
      hopfRatio (zitterPos ω t) = ringPoint (ringRatio ω) ω t :=
  ⟨rfl, zitter_off_axis h t, zitter_hopfRatio h t⟩

theorem ringPoint_period (z : ℂ) (h : ω ≠ 0) (t : ℝ) :
    ringPoint z ω (t + 2*π/ω) = ringPoint z ω t := by
  rw [ringPoint,ringPoint,helixPhase_neg,helixPhase_neg,helixPhase_period h]

theorem helixPhase_analytic (ω : ℝ) : AnalyticOnNhd ℝ (helixPhase ω) univ := by
  have e : AnalyticOnNhd ℝ Complex.exp univ := analyticOnNhd_cexp.restrictScalars
  intro x _
  have b : AnalyticAt ℝ (fun t => ω*t) x := analyticAt_const.mul analyticAt_id
  have a : AnalyticAt ℝ (fun t : ℝ => ↑(ω*t) * Complex.I) x :=
    ((Complex.ofRealCLM.analyticAt _).comp b).mul analyticAt_const
  exact (e _ (mem_univ _)).comp a

theorem ringPoint_analytic (z : ℂ) (ω : ℝ) : AnalyticOnNhd ℝ (ringPoint z ω) univ :=
  analyticOnNhd_const.mul (helixPhase_analytic _)

theorem ring_eval_analytic (z : ℂ) (ω : ℝ) (p : Polynomial ℂ) :
    AnalyticOnNhd ℝ (fun t => p.eval (ringPoint z ω t)) univ :=
  (ringPoint_analytic z ω).aeval_polynomial p

theorem hopfPair_spot (hp : p.natDegree ≤ k) (hr : p'.natDegree ≤ k)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t) (m t : ℝ) :
    NullAt (hopfPair k p p' m) (γ t) ↔
      let A := p.eval (ringPoint z ω t)
      let B := p'.eval (ringPoint z ω t) * helixPhase (2*m) t
      A ≠ 0 ∧ (B = A ∨ B = -A) := by
  obtain ⟨d,h,b⟩ := path t
  have e := lossWave_NullAt m (hopfForm k p (γ t)) (hopfForm k p' (γ t)) (γ t)
  unfold NullAt at e ⊢
  simp only [hopfPair]
  rw [e,hopfForm_apply hp h,hopfForm_apply hr h,b]
  have u := pow_ne_zero k h
  rw [massTurn, d, mul_assoc (hopfU (γ t) ^ k) (p'.eval _) _,
    ← mul_neg (hopfU (γ t) ^ k), mul_right_inj' u, mul_right_inj' u, ne_eq,
    mul_eq_zero, or_iff_right u]
  rfl

end Zitter.SelfField
