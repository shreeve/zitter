/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PeriodicLift

/-!
# The earliest return to a magnetic field line

Between two nonzero lightlike events on the same Hopf
fibre, the phase can advance by a half turn. Along one
continuous path of such events the sign cannot switch,
so the phase advance must be a whole number of turns.
No roundness or speed bound enters the return obstruction.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {r s u : ℝ} {x y : Spacetime} {z : ℂ}

theorem mass_phase_integer (m u : ℝ) :
    helixPhase (2*m) u = 1 ↔ ∃ n : ℤ, m * u = n * π := by
  rw [helixPhase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,b⟩
    have k := congrArg Complex.im b
    simp only [Complex.ofReal_re,Complex.mul_re,Complex.mul_im,
      Complex.intCast_re,Complex.intCast_im,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,
      Complex.I_re,Complex.I_im] at k
    exact ⟨n,by linarith⟩
  rintro ⟨n,b⟩
  refine ⟨n,?_⟩
  rw [mul_assoc (2:ℝ),b]
  push_cast
  ring

private theorem positive_turn (hm : 0 < m) (hu : 0 < u)
    (h : ∃ n : ℤ, m * u = n * π) :
    ∃ n : ℕ, 0 < n ∧ u = n * (π / m) := by
  obtain ⟨n,p⟩ := h
  have y : 0 < (n : ℝ) := pos_of_mul_pos_left (p ▸ mul_pos hm hu) pi_pos.le
  have a : 0 < n := by exact_mod_cast y
  refine ⟨n.toNat,by omega,?_⟩
  rw [show (n.toNat:ℝ) = n by exact_mod_cast Int.toNat_of_nonneg a.le,← mul_div_assoc]
  exact (eq_div_iff hm.ne').mpr ((mul_comm _ _).trans p)

/-- Two readings from a common fibre have a half-turn ambiguity.
The same sign removes it. The premise on x and y is purely
geometric and includes equality of the spatial locations. -/
theorem hopf_fibre_flash
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (h : NullAt ψ x) (k : NullAt ψ y)
    (hz : ‖z‖ = 1) (a : hopfU y = z * hopfU x) (b : hopfV y = z * hopfV x) :
    (∃ n : ℤ, 2 * m * (y 0 - x 0) = n * π) ∧
      (sectorContrast (ψ y) = sectorContrast (ψ x) ↔
        ∃ n : ℤ, m * (y 0 - x 0) = n * π) := by
  have p := (hopf_contrast_light eq hψ zero charge h.1).mp h
  have q := (hopf_contrast_light eq hψ zero charge k.1).mp k
  have v := hopf_contrast_transport eq hψ zero charge hz a b
  change sectorContrast (ψ y) =
    sectorContrast (ψ x) * helixPhase (2*m) (y 0 - x 0) at v
  have t : helixPhase (2*m) (y 0 - x 0) = 1 ∨ helixPhase (2*m) (y 0 - x 0) = -1 := by
    rcases p with p|p <;> rw [v,p] at q <;> simpa [or_comm,neg_eq_iff_eq_neg] using q
  have n : sectorContrast (ψ x) ≠ 0 := by rcases p with p|p <;> simp [p]
  refine ⟨(mass_phase_integer (2*m) _).mp ?_,?_⟩
  · rw [show 2*(2*m) = 2*m + 2*m by ring]
    have e (k w : ℝ) : helixPhase (k+k) w = (helixPhase k w)^2 := by
      rw [helixPhase,helixPhase,add_mul,Complex.ofReal_add,add_mul,Complex.exp_add,sq]
    rw [e]
    exact sq_eq_one_iff.mpr t
  rw [v,← mass_phase_integer,mul_eq_left₀ n]

/-- Continuous tracking alone rules out a half-cycle return.
This applies to every finite nonzero Hopf zero mode in the given
potential, including non-round densities and nodes off the path. -/
theorem scaled_fibre_return (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (cont : Continuous γ) (track : ∀ t, γ t 0 = t ∧ NullAt ψ (γ t))
    (gap : s < u) (hz : ‖z‖ = 1)
    (a : hopfU (r • γ u) = z * hopfU (r • γ s))
    (b : hopfV (r • γ u) = z * hopfV (r • γ s)) :
    ∃ n : ℕ, 0 < n ∧ u - s = n * (π / m) := by
  obtain ⟨e,h,w,c⟩ := unscale_hopf hr eq hψ zero charge
  let φ := dilateWave r⁻¹ ψ
  let δ : ℝ → Spacetime := fun t => r • γ t
  have k t : NullAt φ (δ t) := by
    rw [show φ = dilateWave r⁻¹ ψ by rfl,dilate_null_event (inv_pos.mpr hr)]
    unfold δ
    rw [inv_smul_smul₀ hr.ne']
    exact (track t).2
  have d : Continuous δ := cont.const_smul r
  have p : Continuous (fun t => sectorContrast (φ (δ t))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (contrast_diff h (k t).1).continuousAt.comp d.continuousAt
  obtain ⟨ε,_,same⟩ := continuous_unit_sign p fun t =>
    (hopf_contrast_light e h w c (k t).1).mp (k t)
  have y := (hopf_fibre_flash e h w c (k s) (k u) hz a b).2.mp ((same u).trans (same s).symm)
  have j : r⁻¹*m * (δ u 0 - δ s 0) = m*(u-s) := by
    simp only [δ,Pi.smul_apply,smul_eq_mul,(track _).1]
    field_simp
  rw [j] at y
  exact positive_turn hm (sub_pos.mpr gap) y

end Zitter.SelfField
