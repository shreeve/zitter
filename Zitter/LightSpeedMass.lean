/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ConeLimit

/-!
# The speed-only formula and its time calibration

The square root of the deficit in squared speed divided
by twice the elapsed coordinate time tends to the absolute
mass. This is a local observation rule in a prescribed field,
with the time scale supplied by the observer.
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

theorem currentRate_deficit {v : Col} (h : 0 < waveCurrent v 0) :
    Q (currentRate v) = 1 - ∑ i : Fin 3, currentRate v i.succ ^ 2 := by
  have a : currentRate v 0 = 1 := by
    simp only [currentRate,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ h.ne']
  rw [Q_apply,a,Fin.sum_univ_three]
  simp only [Fin.reduceSucc]
  ring

theorem light_speed_mass
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spot : NullAt ψ (γ s))
    (d : HasDerivAt γ (basis 0 + b • hopfUnit (γ s)) s) :
    Tendsto (fun r => √(1 - ∑ i : Fin 3, currentRate (ψ (γ r)) i.succ ^ 2) / (2*|r-s|))
      (𝓝[≠] s) (𝓝 |m|) := by
  have a := hopf_cone_limit (c := 1) (b := b) eq hψ zero charge spot (by rwa [one_smul])
  have p : ContinuousAt (fun r => waveCurrent (ψ (γ r)) 0) s :=
    ((smooth_current 0).continuous.comp hψ.continuous).continuousAt.comp d.continuousAt
  have k : ∀ᶠ r in 𝓝[≠] s, 0 < waveCurrent (ψ (γ r)) 0 :=
    (p.eventually (lt_mem_nhds spot.1)).filter_mono nhdsWithin_le_nhds
  have z := a.sqrt.div_const 2
  rw [mul_one,sqrt_sq_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at z
  refine z.congr' ?_
  filter_upwards [k] with r h
  rw [currentRate_deficit h,Real.sqrt_div' _ (sq_nonneg _),sqrt_sq_eq_abs,div_div,
    mul_comm |r-s|]

theorem light_speed_mass_current
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (step : CurrentStep ψ γ s) (light : Q (waveCurrent (ψ (γ s))) = 0) :
    Tendsto (fun r => √(1 - ∑ i : Fin 3, currentRate (ψ (γ r)) i.succ ^ 2) / (2*|r-s|))
      (𝓝[≠] s) (𝓝 |m|) := by
  obtain ⟨_,a,d⟩ := step
  rw [hopf_point_rate eq hψ zero charge a] at d
  exact light_speed_mass eq hψ zero charge ⟨a,light⟩ d

end Zitter.SelfField
