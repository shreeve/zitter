/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EquatorMotion

/-!
# Attainment and ambiguity in the same normalized family

All examples use the same external field, with g = 3, and are
solutions of the full matrix equation. The loop and the initial
wave do not depend on the mass.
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

theorem lossClock_hopf (m : ℝ) :
    DiracMatrixA m 1 1 (hopfPotential 1 3) (lossClock m) ∧
    (∀ x, spatialAction 1 (hopfPotential 1 3) (lossClock m) x = 0) := by
  rw [(hopfPotential_examples 1).2]
  exact ⟨lossClock_dirac one_ne_zero m, loss_zero_mode one_ne_zero m _ _⟩

theorem equator_first_stop (hm : 0 < m) :
    let γ := hopfRun equatorArc (-1) m 0
    FirstStop γ 0 (π/(4*m)) ∧ pathTravel γ 0 (π/(4*m)) = 1 / (2*m) := by
  obtain ⟨eq,z⟩ := lossClock_hopf m
  have l := lossClock_light m _ (lossClock_equator m 0).1
  simpa only [zero_add] using (hopf_first_stop hm eq (lossClock_smooth m) z
    ((lossClock_charge m 0).trans_ne one_ne_zero) (lossClock_equator m) l)

theorem equator_whole_turns {n : ℕ} (hn : 0 < n) :
    let m := 1 / (4 * π * n)
    let γ := hopfRun equatorArc (-1) m 0
    FirstStop γ 0 (π/(4*m)) ∧ pathTravel γ 0 (π/(4*m)) = 2 * π * n ∧
      ∀ i : Fin 3, γ 0 i.succ = γ (π/(4*m)) i.succ := by
  intro m γ
  have h : 0 < m := by unfold m; positivity
  have e : 1 / (2*m) = 2 * π * n := by unfold m; field_simp; ring
  obtain ⟨eq,z⟩ := lossClock_hopf m
  obtain ⟨a,b⟩ := equator_first_stop h
  have l := lossClock_light m _ (lossClock_equator m 0).1
  refine ⟨a,b.trans e,?_⟩
  apply (hopf_stop_coincides h eq (lossClock_smooth m) z
    ((lossClock_charge m 0).trans_ne one_ne_zero) (lossClock_equator m) l a).mpr
  rw [hopfRun_start, equatorArc_examples.2.2]
  exact ⟨n,hn,e⟩

theorem equator_one_radian :
    let γ := hopfRun equatorArc (-1) (1/2) 0
    FirstStop γ 0 (π/2) ∧ pathTravel γ 0 (π/2) = 1 ∧
      spatialSeparation (γ 0) (γ (π/2)) = 2 * sin (1/2) ∧
      ∀ t, spatialSeparation (γ 0) (γ t) < 1 := by
  dsimp only
  have hm : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨eq,z⟩ := lossClock_hopf (1/2)
  obtain ⟨a,b⟩ := equator_first_stop hm
  have l := lossClock_light (1/2) _ (lossClock_equator (1/2) 0).1
  obtain ⟨_,c,d,k⟩ := hopf_matched_radius hm eq (lossClock_smooth _) z
    ((lossClock_charge _ 0).trans_ne one_ne_zero) (lossClock_equator _) l a
    (by rw [hopfRun_start, equatorArc_examples.2.2]; norm_num)
  norm_num at a b c d k
  refine ⟨a,b,?_,fun t => (d t).trans_lt k⟩
  rw [c]
  ring

theorem lossClock_diameter (hm : 0 < m) :
    let γ := hopfRun (fun s => s • basis 3) (-1) m 0
    let b := π/(4*m)
    spatialSeparation (γ (-b)) (γ b) = 1/m := by
  let b := π/(4*m)
  have p : 2*m*b = π/2 := by unfold b; field_simp; ring
  have a : massArc (-1) m b = -(1/(2*m)) := by
    rw [massArc,ite_eq_right hm.ne',massTurn,neg_one_mul,Complex.neg_im,
      Complex.exp_ofReal_mul_I_im,p,sin_pi_div_two,neg_div]
  have c : massArc (-1) m (-b) = 1/(2*m) := by
    rw [massArc,ite_eq_right hm.ne',massTurn,neg_one_mul,Complex.neg_im,
      Complex.exp_ofReal_mul_I_im,mul_neg,p,sin_neg,sin_pi_div_two,neg_neg]
  have d : massArc (-1) m 0 = 0 := by simp [massArc, massTurn]
  let γ := hopfRun (fun s => s • basis 3) (-1) m 0
  have e : γ b = γ (-b) + (-(1/m)) • basis 3 + (2*b) • basis 0 := by
    simp only [γ, hopfRun, a, c, d, sub_zero]
    module
  change spatialSeparation (γ (-b)) (γ b) = _
  rw [e, spatialSeparation_time, spatialSeparation_axis, abs_neg, abs_of_pos (by positivity)]

end Zitter.SelfField
