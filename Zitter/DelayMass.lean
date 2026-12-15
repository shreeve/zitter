/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FixedFlash
import Zitter.MatchedModes

/-!
# One additional scalar measurement resolves every winding

Start at a flash, leave a probe fixed there, and sample the current
speed T/(4k) later. Here T is the first return to the original field
line. The degree k supplies the upper frequency bound internally.
For two candidates a longer delay gives maximal separation.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {r m t q g s T : ℝ} {x : Spacetime}
variable {γ : ℝ → Spacetime} {k : ℕ}

/-- The angle 2mδ lies in [0,π/2] at this delay for every allowed
mass. No assumption about a shell or about the speed of the track. -/
theorem delayed_mass (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (hg : |g| = 3 + 2 * k) (path : NullTrack ψ γ)
    (first : IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} T) :
    let δ : ℝ := T/(4*k)
    let y := γ s + δ • basis 0
    let v := √(∑ i : Fin 3, currentRate (ψ y) i.succ ^ 2)
    0 < δ ∧ 0 < waveCurrent (ψ y) 0 ∧ m = arccos v / (2*δ) := by
  intro δ y v
  obtain ⟨n,hn,hnk,h⟩ := mass_from_fibre_time hr hm eq hψ zero charge hg path first
  have hp : 0 < T := first.1.1
  have hk := lt_of_lt_of_le hn hnk
  have d : 0 < δ := by unfold δ; positivity
  have a : 2*m*δ = n * π/(2*k) := by rw [h]; unfold δ; field_simp; ring
  have b : 2*m*δ ≤ π/2 := by
    rw [a,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ k by exact_mod_cast hnk) pi_pos.le]
  have p : 0 < 2*m*δ := by positivity
  have u := cos_nonneg_of_mem_Icc (x := 2*m*δ) ⟨by linarith [pi_pos],b⟩
  obtain ⟨pos,e⟩ := scaled_flash_speed hr eq hψ zero charge (path.2 s).2 δ
  refine ⟨d,pos,?_⟩
  unfold v y
  rw [e,sqrt_sq u,arccos_cos p.le (by linarith [pi_pos])]
  field_simp

/-- When the two candidates differ by a factor of two, a quarter
of the common lap separates them at the two ends of the speed range. -/
theorem quarter_lap_test {φ : Spinor} (hr : 0 < r) (hm : 0 < m)
    (e : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (h : ContDiff ℝ 2 ψ)
    (d : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (p : chargeAt ψ 0 = 1)
    (e' : DiracMatrixA (2 * m) 1 q (dilatePotential r (hopfPotential q g)) φ)
    (h' : ContDiff ℝ 2 φ)
    (d' : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) φ x = 0)
    (p' : chargeAt φ 0 = 1) (a : NullAt ψ x) (b : NullAt φ x) :
    let y := x + (π/(4*m)) • basis 0
    0 < waveCurrent (ψ y) 0 ∧ 0 < waveCurrent (φ y) 0 ∧
    (∑ i : Fin 3, currentRate (ψ y) i.succ ^ 2) = 0 ∧
    (∑ i : Fin 3, currentRate (φ y) i.succ ^ 2) = 1 ∧
    waveCurrent (ψ y) ≠ waveCurrent (φ y) := by
  intro y
  obtain ⟨u,v⟩ := scaled_flash_speed hr e h d (p.trans_ne one_ne_zero) a (π/(4*m))
  obtain ⟨u',v'⟩ := scaled_flash_speed hr e' h' d' (p'.trans_ne one_ne_zero) b (π/(4*m))
  rw [show 2*m*(π/(4*m)) = π/2 by field_simp; norm_num,cos_pi_div_two,zero_pow (by decide)] at v
  rw [show 2*(2*m)*(π/(4*m)) = π by field_simp; norm_num,cos_pi,neg_sq,one_pow] at v'
  refine ⟨u,u',v,v',?_⟩
  intro w
  unfold y at w
  simp only [currentRate,w] at v
  unfold currentRate at v'
  exact zero_ne_one (v.symm.trans v')

end Zitter.SelfField
