/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FlashTangent

/-!
# All velocities of a flash at a given event

At strength five the allowed tangents form a translated
line. The closest point to zero spatial velocity is fixed by
the transverse measurement. Every point of the line is
realized on an analytic track with one phase period, even
though no speed control is imposed away from the given event.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {r s : ℝ} {x w v : Spacetime} {δ : ℝ → Spacetime}

theorem RepeatingTrack.congr {φ : Spinor} (p : RepeatingTrack m ψ γ)
    (e : ∀ x, NullAt ψ x ↔ NullAt φ x) : RepeatingTrack m φ γ :=
  ⟨p.mass,⟨p.track.1,fun t => ⟨(p.track.2 t).1,(e _).mp (p.track.2 t).2⟩⟩,p.analytic,p.period⟩

theorem dilate_repeating (hr : 0 < r) (p : RepeatingTrack (r⁻¹ * m) (dilateWave r⁻¹ ψ) γ) :
    let δ := fun t : ℝ => r⁻¹ • γ (r*t)
    RepeatingTrack m ψ δ ∧ ∀ t, deriv δ t = deriv γ (r*t) := by
  intro δ
  have hm : m ≠ 0 := right_ne_zero_of_mul p.mass
  obtain ⟨path,d,_⟩ := dilate_null_track hr p.track
  rw [dilateWave_comp hr,mul_inv_cancel₀ hr.ne',dilateWave_one] at path
  refine ⟨⟨hm,path,fun t _ => ?_,fun t i => ?_⟩,d⟩
  · have a : AnalyticAt ℝ (fun u => r*u) t := analyticAt_const.mul analyticAt_id
    have v : AnalyticAt ℝ (fun _ : ℝ => r⁻¹) t := analyticAt_const
    exact v.smul ((p.analytic _ (mem_univ _)).comp a)
  have e : r * (t + π / m) = r*t + π / (r⁻¹ * m) := by field_simp
  simp only [δ,e,Pi.smul_apply,p.period]

/-- The entire line of compatible tangents in coordinate time.
The field is prescribed. The only roundness input is density
on one shell at one time. The negative-strength partner has
the same line direction up to orientation. -/
theorem scaled_flash_tangents (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (hg : |g| = 5) (spot : NullAt ψ x) :
    let B := radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) x)
    let N := hopfUnit (r • x)
    0 < B ∧ ∃ w : Spacetime, w 0 = 1 ∧ (∑ i : Fin 3, N i.succ * w i.succ) = 0 ∧
      B * radius3 (fun i => w i.succ) ^ 2 = 5 * m ^ 2 ∧
      (∀ γ : ℝ → Spacetime, γ (x 0) = x → DifferentiableAt ℝ γ (x 0) →
        (∃ᶠ s in 𝓝[≠] (x 0), γ s 0 = s ∧ NullAt ψ (γ s)) →
        ∃ k : ℝ, deriv γ (x 0) = w + k • N) ∧
      ∀ k : ℝ, ∃ γ, RepeatingTrack m ψ γ ∧ γ (x 0) = x ∧ deriv γ (x 0) = w + k • N := by
  intro B N
  obtain ⟨e,u,z,c,b⟩ := unscale_shell hr eq hψ zero charge shell
  obtain ⟨a,b',c',d,mix,n,_⟩ := round_five_data hg e u z c b
  have hq := (round_shell_strength u z c b).1
  have init := (n (r • x)).mpr (by
    rw [dilate_null_event (inv_pos.mpr hr),inv_smul_smul₀ hr.ne']
    exact spot)
  obtain ⟨w,time,perp,size,all,realize⟩ :=
    unitary_tangent_line (mul_ne_zero (inv_ne_zero hr.ne') hm) mix init
  have f : B = 20*r^2/lossDen (r • x)^2 := scaled_hopf_size hq hg r x
  have pos := lossDen_pos (r • x)
  refine ⟨by rw [f]; positivity,w,time,perp,?_,fun γ j h spots => ?_,fun k => ?_⟩
  · rw [size,f]
    field_simp
    ring
  · obtain ⟨y,hd,l⟩ := unscale_sampling hr h spots
    rw [j] at y
    obtain ⟨k,k1⟩ := all _ y hd.differentiableAt (l.mono fun _ t => ⟨t.1,(n _).mpr t.2⟩)
    rw [Pi.smul_apply,smul_eq_mul,hd.deriv] at k1
    exact ⟨k,k1⟩
  obtain ⟨γ,p,j,v⟩ := realize k
  obtain ⟨q,o⟩ := dilate_repeating hr (p.congr n)
  refine ⟨_,q,?_,(o _).trans v⟩
  change γ (r * x 0) = r • x at j
  rw [j,inv_smul_smul₀ hr.ne']

theorem scaled_sampling_event (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    |g| = 5 ∧ NullAt ψ (γ s) := by
  obtain ⟨e,u,z,c,b⟩ := unscale_shell hr eq hψ zero charge shell
  obtain ⟨y,d,k⟩ := unscale_sampling hr h spots
  obtain ⟨_,hg,n,_⟩ := round_spot_transverse (mul_ne_zero (inv_ne_zero hr.ne') hm)
    e u z c b d.differentiableAt k
  dsimp only at y
  rw [y,dilate_null_event (inv_pos.mpr hr),inv_smul_smul₀ hr.ne'] at n
  exact ⟨hg,n⟩

/-- If the velocity is sampled from any cluster of flashes,
an all-time analytic track can match the entire first derivative
at that event and close spatially in one phase cycle. -/
theorem scaled_tangent_extension (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    ∃ δ, RepeatingTrack m ψ δ ∧ δ s = γ s ∧ deriv δ s = deriv γ s := by
  obtain ⟨hg,n⟩ := scaled_sampling_event hr hm eq hψ zero charge shell h spots
  obtain ⟨_,w,_,_,_,a,b⟩ := scaled_flash_tangents hr hm eq hψ zero charge shell hg n
  rw [(spot_time_deriv h spots).1] at a b
  obtain ⟨k,j⟩ := a γ rfl h spots
  obtain ⟨δ,p,u,v⟩ := b k
  exact ⟨δ,p,u,v.trans j.symm⟩

end Zitter.SelfField
