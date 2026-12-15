/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ReturnMass

/-!
# Leave a probe where the lightlike current was seen

At a fixed spatial point a flash fixes the origin of the clock.
A later speed is an absolute cosine, independent of the orbit or
charge scale. This statement uses just one flash.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {r m t q g s T : ℝ} {x : Spacetime}
variable {γ : ℝ → Spacetime} {k : ℕ}

theorem fixed_flash_speed
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (spot : NullAt ψ x) (δ : ℝ) :
    let y := x + δ • basis 0
    0 < waveCurrent (ψ y) 0 ∧
      ∑ i : Fin 3, currentRate (ψ y) i.succ ^ 2 = cos (2*m*δ)^2 := by
  intro y
  obtain ⟨σ,z,a,_,_,hz,b⟩ := hopf_line_rate eq hψ zero charge spot.1
  have h := (b 0 (x 0)).2
  simp only [a,sub_self,zero_smul,add_zero] at h
  have e := (hopf_rate_null_iff spot.1.ne' h).mp spot.2
  have p := b 0 (x 0 + δ)
  simp only [a,add_sub_cancel_left] at p
  refine ⟨p.1,?_⟩
  have w := hopf_rate_deficit p.1.ne' p.2
  rw [currentRate_deficit p.1,massTurn_deficit hz e] at w
  unfold y
  linarith only [w,sin_sq_add_cos_sq (2*m*δ)]

theorem scaled_flash_speed (hr : 0 < r)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (spot : NullAt ψ x) (δ : ℝ) :
    let y := x + δ • basis 0
    0 < waveCurrent (ψ y) 0 ∧
      ∑ i : Fin 3, currentRate (ψ y) i.succ ^ 2 = cos (2*m*δ)^2 := by
  intro y
  obtain ⟨e,h,w,c⟩ := unscale_hopf hr eq hψ zero charge
  have p := inv_pos.mpr hr
  have a : NullAt (dilateWave r⁻¹ ψ) (r • x) := by
    rwa [dilate_null_event p,inv_smul_smul₀ hr.ne']
  have b := fixed_flash_speed e h w c a (r*δ)
  have f : r • x + (r*δ) • basis 0 = r • y := by rw [mul_smul,← smul_add]
  dsimp only at b
  simp only [f,currentRate_dilate p,dilate_current p,inv_smul_smul₀ hr.ne',Pi.smul_apply,
    smul_eq_mul,mul_pos_iff_of_pos_left (pow_pos p 3),
    show 2*(r⁻¹*m)*(r*δ) = 2*m*δ by field_simp] at b
  exact b

end Zitter.SelfField
