/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MagneticCrossing
import Zitter.ScaleDynamics

/-!
# Local measurements at arbitrary external length

Undo the spatial and temporal dilation on a solution. No
ansatz for the column is made. Coordinate speed is unchanged,
the magnetic field scales quadratically and the mass linearly.
The same identity follows at every positive inverse length.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime
open scoped Matrix
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s r : ℝ} {a : Pot} {x : Spacetime}

theorem dilate_null_event (hr : 0 < r) (ψ : Spinor) (x : Spacetime) :
    NullAt (dilateWave r ψ) x ↔ NullAt ψ (r • x) :=
  NullAt_smul (ψ := fun w => ψ (r • w)) (x := x)
    (show r * √r ≠ 0 by positivity)

theorem unscale_hopf (hr : 0 < r)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) :
    let φ := dilateWave r⁻¹ ψ
    DiracMatrixA (r⁻¹*m) 1 q (hopfPotential q g) φ ∧ ContDiff ℝ 2 φ ∧
      (∀ x, spatialAction q (hopfPotential q g) φ x = 0) ∧ chargeAt φ (r*t) ≠ 0 := by
  intro φ
  have a : dilatePotential r⁻¹ (dilatePotential r (hopfPotential q g)) = hopfPotential q g := by
    rw [dilatePotential_comp,inv_mul_cancel₀ hr.ne',dilatePotential_one]
  refine ⟨?_,dilate_smooth hψ _ _,fun x => ?_,?_⟩
  · exact a ▸ dilate_dirac eq r⁻¹
  · have b := dilate_spatialAction (hψ.differentiable (by decide)) q r⁻¹
      (dilatePotential r (hopfPotential q g)) x
    rw [a,zero,smul_zero] at b
    exact b
  · unfold φ
    rwa [dilate_charge (inv_pos.mpr hr),inv_mul_cancel_left₀ hr.ne']

theorem unscale_shell (hr : 0 < r)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P) :
    let φ := dilateWave r⁻¹ ψ
    DiracMatrixA (r⁻¹*m) 1 q (hopfPotential q g) φ ∧ ContDiff ℝ 2 φ ∧
      (∀ x, spatialAction q (hopfPotential q g) φ x = 0) ∧ chargeAt φ (r*t) ≠ 0 ∧
      ∀ w : Spacetime, w 0 = r*t → lossDen w = 2 → waveCurrent (φ w) 0 = (r⁻¹)^3*P := by
  intro φ
  obtain ⟨e,h,z,c⟩ := unscale_hopf hr eq hψ zero charge
  refine ⟨e,h,z,c,fun w u v => ?_⟩
  have y : (r⁻¹ • w) 0 = t := by
    rw [Pi.smul_apply,smul_eq_mul,u,inv_mul_cancel_left₀ hr.ne']
  unfold φ
  rw [dilate_current (inv_pos.mpr hr),Pi.smul_apply,smul_eq_mul,
    shell _ y (by rwa [smul_inv_smul₀ hr.ne'])]

theorem unscale_sampling (hr : 0 < r) (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    let δ := fun t : ℝ => r • γ (r⁻¹*t)
    δ (r*s) = r • γ s ∧ HasDerivAt δ (deriv γ s) (r*s) ∧
      ∃ᶠ w in 𝓝[≠] (r*s), δ w 0 = w ∧ NullAt (dilateWave r⁻¹ ψ) (δ w) := by
  intro δ
  refine ⟨by simp only [δ,inv_mul_cancel_left₀ hr.ne'],?_,?_⟩
  · have d : HasDerivAt (fun t => r⁻¹*t) r⁻¹ (r*s) := by
      simpa using (hasDerivAt_id' (r*s)).const_mul r⁻¹
    have b : HasDerivAt γ (deriv γ s) (r⁻¹*(r*s)) := by
      rw [inv_mul_cancel_left₀ hr.ne']
      exact h.hasDerivAt
    simpa only [Function.comp_def,smul_inv_smul₀ hr.ne'] using!
      (b.scomp (r*s) d).const_smul r
  have k : Tendsto (fun w => r*w) (𝓝[≠] s) (𝓝[≠] (r*s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.mul continuous_id).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ne
    exact fun e => ne (mul_left_cancel₀ hr.ne' e)
  apply k.frequently
  refine spots.mono fun w y => ?_
  simp only [δ,inv_mul_cancel_left₀ hr.ne',Pi.smul_apply,smul_eq_mul,y.1,
    dilate_null_event (inv_pos.mpr hr),inv_smul_smul₀ hr.ne',y.2,and_self]


theorem scaled_magnetic_crossing (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    let H := chargeMagnetic q (dilatePotential r (hopfPotential q g)) (γ s)
    let v : Space := fun i => deriv γ s i.succ
    q ≠ 0 ∧ |g| = 5 ∧ 0 < radius3 H ∧ radius3 (H ⨯₃ v) ^ 2 = 5*m^2 * radius3 H := by
  intro H v
  obtain ⟨e,u,z,c,b⟩ := unscale_shell hr eq hψ zero charge shell
  obtain ⟨y,d,k⟩ := unscale_sampling hr h spots
  have l := mul_ne_zero (inv_ne_zero hr.ne') hm
  obtain ⟨hq,hg,_⟩ := round_spot_transverse l e u z c b d.differentiableAt k
  obtain ⟨p,qb⟩ := round_magnetic_crossing l e u z c b d.differentiableAt k
  dsimp only at y
  rw [y] at p qb
  rw [d.deriv] at qb
  have a := (hopfPotential_smooth hq g).differentiable (by decide)
  unfold H v
  rw [dilate_chargeMagnetic a,radius3_smul,abs_of_nonneg (sq_nonneg r)]
  refine ⟨hq,hg,mul_pos (sq_pos_of_pos hr) p,?_⟩
  rw [map_smul,LinearMap.smul_apply,radius3_smul,abs_of_nonneg (sq_nonneg r),mul_pow,qb]
  field_simp

theorem mass_from_local_field (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    let H := chargeMagnetic q (dilatePotential r (hopfPotential q g)) (γ s)
    let v : Space := fun i => deriv γ s i.succ
    m = radius3 (H ⨯₃ v) / √(5 * radius3 H) := by
  intro H v
  obtain ⟨_,_,p,e⟩ := scaled_magnetic_crossing hr hm.ne' eq hψ zero charge shell h spots
  change 0 < radius3 H at p
  rw [eq_div_iff (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (show 0 ≤ radius3 _ from norm_nonneg _)).mp
  rw [mul_pow,sq_sqrt (by positivity),e]
  ring

/-!
## Moving a complete track between length scales

Space and time scale by the same factor. The sampling
velocity vector, and hence the speed, is unchanged.
Roundness is preserved even though a named shell changes
its radius.
-/

theorem dilate_null_track (hr : 0 < r) (p : NullTrack ψ γ) :
    let δ := fun t : ℝ => r⁻¹ • γ (r*t)
    NullTrack (dilateWave r ψ) δ ∧
      (∀ t, deriv δ t = deriv γ (r*t)) ∧
      ∀ t, pathSpeed δ t = pathSpeed γ (r*t) := by
  intro δ
  have y (t : ℝ) : HasDerivAt δ (deriv γ (r*t)) t := by
    have e : HasDerivAt (fun t => r*t) r t := by simpa using (hasDerivAt_id' t).const_mul r
    simpa only [Function.comp_def,inv_smul_smul₀ hr.ne'] using!
      (((p.1 (r*t)).hasDerivAt.scomp t e).const_smul r⁻¹)
  refine ⟨⟨fun t => (y t).differentiableAt,fun t => ?_⟩,fun t => (y t).deriv,fun t => ?_⟩
  · rw [dilate_null_event hr]
    simp only [δ,Pi.smul_apply,smul_eq_mul,(p.2 _).1,inv_mul_cancel_left₀ hr.ne',
      smul_inv_smul₀ hr.ne',(p.2 _).2,and_self]
  rw [pathSpeed,(y t).deriv]
  rfl

theorem dilate_radial (hr : 0 < r) (k : RadialDensity ψ (r * t)) :
    RadialDensity (dilateWave r ψ) t := by
  intro x w a b e
  have u (z : Spacetime) : lossDen (r • z) = 1 + r^2*(lossDen z-1) := by
    simp only [lossDen,Pi.smul_apply,smul_eq_mul]
    ring
  have l : lossDen (r • x) = lossDen (r • w) := by rw [u,u,e]
  simp only [dilate_current hr,Pi.smul_apply,smul_eq_mul]
  rw [k _ _ (by rw [Pi.smul_apply,smul_eq_mul,a]) (by rw [Pi.smul_apply,smul_eq_mul,b]) l]

theorem scaled_shell_zero (hr : 0 < r) (a : RadialDensity ψ 0) :
    ∃ P : ℝ, ∀ w : Spacetime, w 0 = 0 → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P := by
  refine ⟨waveCurrent (ψ (r⁻¹ • basis 1)) 0,fun w u e =>
    a _ _ u (by simp [basis]) ?_⟩
  have j : 1 + r^2*(lossDen w - 1) = 2 := by
    rw [← e]
    simp only [lossDen,Pi.smul_apply,smul_eq_mul]
    ring
  simp [lossDen,basis] at j ⊢
  field_simp
  linarith

theorem scaled_causal_floor (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r))
    (causal : pathSpeed γ s ≤ 1) :
    5*m^2 ≤ radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) (γ s)) := by
  let H := chargeMagnetic q (dilatePotential r (hopfPotential q g)) (γ s)
  let v : Space := fun i => deriv γ s i.succ
  obtain ⟨_,_,p,e⟩ := scaled_magnetic_crossing hr hm eq hψ zero charge shell h spots
  change radius3 (H ⨯₃ v) ^ 2 = _ at e
  rw [radius3_cross] at e
  have y : radius3 v ^ 2 ≤ 1 := by
    have b : 0 ≤ pathSpeed γ s := norm_nonneg _
    exact (sq_le_sq₀ b zero_le_one).mpr causal |>.trans_eq (one_pow _)
  apply (mul_le_mul_iff_left₀ p).mp
  change 5*m^2*radius3 H ≤ radius3 H * radius3 H
  nlinarith [mul_le_mul_of_nonneg_left y (sq_nonneg (radius3 H)),sq_nonneg (H ⬝ᵥ v)]


theorem dilate_round_track (hr : 0 < r)
    (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q a ψ x = 0)
    (wave : ∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t)
    (path : NullTrack ψ γ) :
    ∃ φ : Spinor, ContDiff ℝ 2 φ ∧ DiracMatrixA (r*m) 1 q (dilatePotential r a) φ ∧
      (∀ x, spatialAction q (dilatePotential r a) φ x = 0) ∧
      (∀ t, chargeAt φ t = 1 ∧ RadialDensity φ t) ∧
      ∃ δ, NullTrack φ δ ∧ (∀ t, δ t = r⁻¹ • γ (r*t)) ∧
        ∀ t, pathSpeed δ t = pathSpeed γ (r*t) := by
  obtain ⟨k,_,d⟩ := dilate_null_track hr path
  refine ⟨dilateWave r ψ,dilate_smooth hψ _ _,dilate_dirac eq r,fun x => ?_,fun t => ?_,
    _,k,fun _ => rfl,d⟩
  · rw [dilate_spatialAction (hψ.differentiable (by decide)),zero,smul_zero]
  exact ⟨(dilate_charge hr ψ t).trans (wave _).1,dilate_radial hr (wave _).2⟩

theorem scaled_track_bound (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) :
    q ≠ 0 ∧ |g| = 5 ∧ 2*m ≤ (1+√2)*V*r := by
  obtain ⟨e,u,z,c,b⟩ := unscale_shell hr eq hψ zero charge shell
  obtain ⟨k,_,d⟩ := dilate_null_track (inv_pos.mpr hr) path
  obtain ⟨hq,hg,v,_⟩ := round_track_bound (by positivity : 0 < r⁻¹*m) e u z c b k
    (fun t => (d t).trans_le (cap _))
  refine ⟨hq,hg,?_⟩
  rw [inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ hr] at v
  exact v

end Zitter.SelfField
