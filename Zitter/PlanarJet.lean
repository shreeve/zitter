/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarMaxwell

/-!
# The first two wave derivatives on the central plane

The initial amplitude slopes are fixed. Only the difference m-w
between the mass and the initial potential slope enters the second
derivative. It cancels entirely from the second derivative of j/σ.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
variable {m q w : ℝ} {u : ℝ → State} {z : State}

theorem planar_amplitude_jet (e : u 0 = planarSeed m w)
    (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let a := fun y => u y 0
    let b := fun y => u y 1
    HasDerivAt a (-1) 0 ∧ HasDerivAt b 0 0 ∧
    HasDerivAt (deriv a) (w-m) 0 ∧ HasDerivAt (deriv b) (w-m) 0 := by
  intro a b
  have a' : deriv a = fun y => m * u y 0 - u y 3 * u y 1 :=
    funext fun y => (planar_components (d y)).1.deriv
  have b' : deriv b = fun y => u y 2 * u y 0 - m * u y 1 :=
    funext fun y => (planar_components (d y)).2.1.deriv
  have f := d 0
  rw [e, (planar_system_examples m q w).2] at f
  have v := hasDerivAt_pi.mp f
  have h : HasDerivAt a (-1) 0 := v 0
  have k : HasDerivAt b 0 0 := v 1
  have p : HasDerivAt (fun y => u y 2) w 0 := v 2
  have l : HasDerivAt (fun y => u y 3) (-w) 0 := v 3
  refine ⟨h,k,?_,?_⟩
  · rw [a']
    convert (h.const_mul m).sub (l.mul k) using 1
    rw [show b 0 = 1 by unfold b; rw [e]; rfl]
    ring
  · rw [b']
    convert (p.mul h).sub (k.const_mul m) using 1
    rw [show a 0 = 1 by unfold a; rw [e]; rfl, show u 0 2 = m by rw [e]; rfl]
    ring

private theorem second_ratio {a b : ℝ → ℝ} {p l v : ℝ}
    (ha : a 0 = 1) (hb : b 0 = 1) (af : Differentiable ℝ a) (bf : Differentiable ℝ b)
    (ap : HasDerivAt a p 0) (bl : HasDerivAt b l 0)
    (av : HasDerivAt (deriv a) v 0) (bv : HasDerivAt (deriv b) v 0) :
    HasDerivAt (fun y => a y / b y) (p-l) 0 ∧
    HasDerivAt (deriv (fun y => a y / b y)) (2*l*(l-p)) 0 := by
  have h : b 0 ≠ 0 := hb.symm ▸ one_ne_zero
  have e : deriv (fun y => a y / b y) =ᶠ[𝓝 0]
      fun y => (deriv a y * b y - a y * deriv b y) / b y ^ 2 := by
    filter_upwards [bf.continuous.continuousAt.eventually_ne h] with y hy
    exact ((af y).hasDerivAt.fun_div (bf y).hasDerivAt hy).deriv
  refine ⟨?_, e.hasDerivAt_iff.mpr ?_⟩
  · simpa [ha,hb] using ap.fun_div bl h
  · convert ((av.fun_mul bl).fun_sub (ap.fun_mul bv)).fun_div
      (bl.fun_pow 2) (pow_ne_zero 2 h) using 1
    simp [ap.deriv,bl.deriv,ha,hb]
    ring

private abbrev L : Spacetime := ![1/2,0,-1/2,0]
private abbrev R : Spacetime := ![1/2,0,1/2,0]

private theorem light_pair (ha : z 0 ≠ 0) (hb : z 1 ≠ 0) :
    massDirection (densityMatrix (planarColumn z)) =
      (z 0 / z 1) • L + (z 1 / z 0) • R := by
  rw [density_direction,planar_scalar,planar_current]
  funext i
  fin_cases i <;> simp [L,R] <;> field_simp
  ring

/-- Two derivatives of j/σ on the central line. The ratio cancels
the common second derivative of the two amplitudes. -/
theorem planar_direction_jet (e : u 0 = planarSeed m w)
    (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let U := massDirection ∘ densityMatrix ∘ planarColumn ∘ u
    HasDerivAt U ![0,0,1,0] 0 ∧ HasDerivAt (deriv U) ![1,0,1,0] 0 := by
  intro U
  let a := fun y => u y 0
  let b := fun y => u y 1
  have ha : a 0 = 1 := by rw [show a 0 = u 0 0 from rfl, e]; rfl
  have hb : b 0 = 1 := by rw [show b 0 = u 0 1 from rfl, e]; rfl
  have af : Differentiable ℝ a :=
    fun y => (planar_components (d y)).1.differentiableAt
  have bf : Differentiable ℝ b :=
    fun y => (planar_components (d y)).2.1.differentiableAt
  obtain ⟨p,l,v,r⟩ := planar_amplitude_jet e d
  obtain ⟨f,g⟩ := second_ratio ha hb af bf p l v r
  obtain ⟨h,k⟩ := second_ratio hb ha bf af l p r v
  let F := fun y => a y / b y
  let G := fun y => b y / a y
  have ne := (af.continuous.continuousAt.eventually_ne (ha.trans_ne one_ne_zero)).and
    (bf.continuous.continuousAt.eventually_ne (hb.trans_ne one_ne_zero))
  have eq : U =ᶠ[𝓝 0] (fun y => F y • L + G y • R) :=
    ne.mono fun y hy => light_pair hy.1 hy.2
  have de : deriv U =ᶠ[𝓝 0] fun y => deriv F y • L + deriv G y • R := by
    apply eq.deriv.trans
    filter_upwards [ne] with y hy
    have mf : DifferentiableAt ℝ F y := (af y).div (bf y) hy.2
    have mg : DifferentiableAt ℝ G y := (bf y).div (af y) hy.1
    exact ((mf.hasDerivAt.smul_const L).add (mg.hasDerivAt.smul_const R)).deriv
  refine ⟨eq.hasDerivAt_iff.mpr ?_,de.hasDerivAt_iff.mpr ?_⟩
  · convert (f.smul_const L).fun_add (h.smul_const R) using 1
    funext i
    fin_cases i <;> norm_num [L,R]
  · convert (g.smul_const L).fun_add (k.smul_const R) using 1
    funext i
    fin_cases i <;> norm_num [L,R]

end Zitter.SelfField
