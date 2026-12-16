/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PathTravel

/-!
# From a lightlike crossing to the first stop

A speed-one event fixes the magnitude of the complex coefficient.
The spatial travel to the first zero of speed is the reduced
Compton length divided by two in natural units.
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

theorem FirstStop.unique {b : ℝ} (h : FirstStop γ s r) (k : FirstStop γ s b) : r = b := by
  apply le_antisymm
  · exact le_of_not_gt fun a => h.2.2 b ⟨k.1,a⟩ k.2.1
  exact le_of_not_gt fun a => k.2.2 r ⟨h.1,a⟩ h.2.1

theorem hopf_path_speed
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (s : ℝ) :
    pathSpeed γ s = |hopfSpeed (ψ (γ s)) (γ s)| := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hopf_current_at eq hψ zero charge path s
  rw [hopf_rate_reading (path s).2.1.ne' (h s)]
  exact pathSpeed_hopf (by rw [← h]; exact (path s).2.2)

theorem hopf_light_path
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (r : ℝ) :
    pathSpeed γ r = |cos (2 * m * (r - s))| := by
  obtain ⟨_,z,_,_,_,_,_,h⟩ := hopf_current_at eq hψ zero charge path s
  have p : |hopfSpeed (ψ (γ s)) (γ s)| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow, hopf_rate_reading (path s).2.1.ne' (h s)]
    exact (hopf_rate_null_iff (path s).2.1.ne' (h s)).mp light
  have e := hopf_light_speed eq hψ zero charge path light (r-s)
  rw [add_sub_cancel] at e
  rw [hopf_path_speed eq hψ zero charge path, e, abs_mul, p, one_mul]

private theorem to_stop (hm : 0 < m) (s : ℝ) : 2*m*((s + π/(4*m))-s) = π/2 := by
  field_simp
  ring

theorem cosine_first_stop (hm : 0 < m)
    (v : ∀ r, pathSpeed γ r = |cos (2 * m * (r - s))|) :
    FirstStop γ s (s + π/(4*m)) := by
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_,fun r hr => ?_⟩
  · rw [v, to_stop hm, cos_pi_div_two, abs_zero]
  have a := mul_lt_mul_of_pos_left (sub_lt_sub_right hr.2 s) (by positivity : 0 < 2*m)
  rw [to_stop hm s] at a
  have b := mul_pos (by positivity : 0 < 2*m) (sub_pos.mpr hr.1)
  rw [v]
  exact (abs_pos.mpr (cos_pos_of_mem_Ioo ⟨(by linarith [pi_pos]),a⟩).ne').ne'

theorem cosine_stop_travel (hm : 0 < m)
    (v : ∀ r, pathSpeed γ r = |cos (2 * m * (r - s))|) (stop : FirstStop γ s r) :
    pathTravel γ s r = 1 / (2*m) := by
  have e := stop.unique (cosine_first_stop hm v)
  subst r
  have e1 := (cosine_first_stop hm v).1.le
  let b := s + π/(4*m)
  have a : pathTravel γ s b = ∫ t in s..b, cos (2*m*(t-s)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le e1] at ht
    have a := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) (by positivity : 0 ≤ 2*m)
    rw [to_stop hm s] at a
    have c := mul_nonneg (by positivity : 0 ≤ 2*m) (sub_nonneg.mpr ht.1)
    exact (v t).trans (abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos]),a⟩))
  let F := fun t => sin (2*m*(t-s)) / (2*m)
  have d (t) : HasDerivAt F (cos (2*m*(t-s))) t := by
    have k := ((((hasDerivAt_id' t).sub_const s).const_mul (2*m)).sin).div_const (2*m)
    rwa [mul_one, mul_div_cancel_right₀ _ (by positivity : 2*m ≠ 0)] at k
  have c : Continuous (fun t => cos (2*m*(t-s))) := by fun_prop
  rw [a,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable s b)]
  simp [F, b, show 2*m*(π/(4*m)) = π/2 by field_simp; ring]

theorem hopf_first_stop (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) :
    FirstStop γ s (s + π/(4*m)) ∧ pathTravel γ s (s + π/(4*m)) = 1 / (2*m) := by
  have v := hopf_light_path eq hψ zero charge path light
  exact ⟨cosine_first_stop hm v,cosine_stop_travel hm v (cosine_first_stop hm v)⟩

theorem hopf_travel_mass (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (stop : FirstStop γ s r) :
    m = 1 / (2 * pathTravel γ s r) := by
  rw [cosine_stop_travel hm (hopf_light_path eq hψ zero charge path light) stop]
  field_simp

end Zitter.SelfField
