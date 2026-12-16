/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TwoTori

/-!
# A unit-speed circle with identical four-current for two masses

Fix either strength sign and the inverse length r of the external
field. A probe following the specified flash sees identical readings
for every time. A second probe left at the initial spatial position
reads opposite ends of the possible speed interval after a quarter lap.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}

/-- Either positive real chart radius from the strength-seven
classification gives a concrete equatorial example at any length. -/
theorem twin_circle (hr : 0 < r) (hq : q ≠ 0) (hg : |g| = 7)
    {R : ℝ} (hR : 0 < R) (a : R ^ 2 = 4 ∨ R ^ 2 = 2 / 3) :
    let ρ := √(1+R^2)-R
    let m := r * (1/(2*ρ))
    let γ := fun t => r⁻¹ • levelRing ρ 0 (2*(1/(2*ρ))) 0 (r*t)
    let A := dilatePotential r (hopfPotential q g)
    0 < ρ ∧ 0 < m ∧ (∀ t, pathSpeed γ t = 1) ∧
      (∀ s, IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} (π/m)) ∧
      ∃ ψ φ : Spinor, ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 φ ∧
        DiracMatrixA m 1 q A ψ ∧ DiracMatrixA (2*m) 1 q A φ ∧
        (∀ x, spatialAction q A ψ x = 0 ∧ spatialAction q A φ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ chargeAt φ t = 1) ∧
        NullTrack ψ γ ∧ NullTrack φ γ ∧ (∀ t, waveCurrent (ψ (γ t)) = waveCurrent (φ (γ t))) ∧
        ∀ s, let y := γ s + (π/(4*m)) • basis 0
             0 < waveCurrent (ψ y) 0 ∧ 0 < waveCurrent (φ y) 0 ∧
             (∑ i : Fin 3, currentRate (ψ y) i.succ ^ 2) = 0 ∧
             (∑ i : Fin 3, currentRate (φ y) i.succ ^ 2) = 1 ∧
             waveCurrent (ψ y) ≠ waveCurrent (φ y) := by
  intro ρ m γ A
  obtain ⟨p,e⟩ := inner_ratio hR
  change 0 < ρ at p
  let m₀ := 1/(2*ρ)
  have b : 0 < m₀ := by unfold m₀; positivity
  have h : 0 < m := mul_pos hr b
  have z : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  obtain ⟨ψ,φ,u,v,c⟩ := matched_seven hq hg (z:=↑R)
    (by rwa [Complex.norm_real,Real.norm_eq_abs,sq_abs]) m₀
  obtain ⟨l,k,w,speed,period⟩ := c.equator z (by positivity) p e
  obtain ⟨ls,_,speed'⟩ := dilate_null_track hr l
  have ks := (dilate_null_track hr k).1
  obtain ⟨j,i,d,f⟩ := u.dilate hr
  obtain ⟨j',i',d',f'⟩ := v.dilate hr
  rw [show r*(2*m₀) = 2*m by change r*(2*m₀) = 2*(r*m₀);ring] at i'
  refine ⟨p,h,fun t => ?_,fun s => ?_,_,_,j,j',i,i',fun x => ⟨d x,d' x⟩,
    fun t => ⟨f t,f' t⟩,ls,ks,fun t => ?_,fun s => ?_⟩
  · exact (speed' t).trans ((speed _).trans (show ρ*(2*m₀) = 1 by unfold m₀; field_simp))
  · let L := fun t => hopfLabel (levelRing ρ 0 (2*m₀) 0 t)
    have y (t) : hopfLabel (r • γ t) = L (r*t) := by unfold γ;rw [smul_inv_smul₀ hr.ne']
    have g : IsLeast {u : ℝ | 0 < u ∧ L (r*s+u) = L (r*s)} (2*π/(2*m₀)) := period _
    have eq : r*(π/m) = 2*π/(2*m₀) := by change r*(π/(r*m₀)) = _;field_simp
    refine ⟨⟨by positivity,by rw [y,y,mul_add,eq];exact g.1.2⟩,fun t u => ?_⟩
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [eq]
    apply g.2
    exact ⟨mul_pos hr u.1,by rw [← mul_add,← y,← y];exact u.2⟩
  · rw [dilate_current hr,dilate_current hr]
    unfold γ
    rw [smul_inv_smul₀ hr.ne',w]
  exact quarter_lap_test hr h i j d (f 0) i' j' d' (f' 0) (ls.2 s).2 (ks.2 s).2

end Zitter.SelfField
