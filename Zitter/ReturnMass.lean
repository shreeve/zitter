/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WindingAlias

/-!
# A sharp count of indistinguishable masses

Time the first return to a given field line. For fixed
amplitude and period there are at most k possible masses.
One common circle at any fixed positive speed attains every
one of them, even when recording current velocity as well
as the spot motion. This is a statement about restricted data.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {r m V ω T ρ s q g : ℝ} {k n : ℕ} {γ : ℝ → Spacetime}
variable {z : ℂ}
variable {ψ : Spinor} {t : ℝ}

theorem mass_from_fibre_time (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (hg : |g| = 3 + 2 * k) (path : NullTrack ψ γ)
    (first : IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} T) :
    ∃ n : ℕ, 0 < n ∧ n ≤ k ∧ m = n * π / T := by
  obtain ⟨_,a,n,b,hn,hk,p,_⟩ := scaled_fibre_clock hr hm eq hψ zero charge path
  have w : (a:ℝ) = k := by linarith
  have y : a = k := by exact_mod_cast w
  have e : T = n * (π/m) := first.unique (p s)
  refine ⟨n,hn,hk.trans y.le,?_⟩
  rw [eq_div_iff first.1.1.ne',e]
  field_simp

theorem scaled_circle_speed (hr : 0 < r) (hρ : 0 < ρ) (hω : 0 < ω) (s : ℝ) :
    let γ := fun t => r⁻¹ • levelRing ρ 1 (ω / r) 0 (r * t)
    pathSpeed γ s = ρ * (ω / r) := by
  intro γ
  obtain ⟨d,a⟩ := levelRing_speed hρ 1 0 (div_pos hω hr)
  have e : HasDerivAt (fun t => r*t) r s := by simpa using (hasDerivAt_id' s).const_mul r
  have w : HasDerivAt γ (deriv (levelRing ρ 1 (ω/r) 0) (r*s)) s := by
    simpa only [Function.comp_def,inv_smul_smul₀ hr.ne'] using!
      (((d _).hasDerivAt.scomp s e).const_smul r⁻¹)
  rw [← a (r*s),pathSpeed,w.deriv]
  rfl

/-- With the potential, charge, first period and even the whole
trajectory and normalized current velocity fixed, all k masses
occur on this same circle. Each wave has total charge one. -/
theorem common_track_masses (hr : 0 < r) (hT : 0 < T) (hv : 0 < V)
    (hq : q ≠ 0) (hg : |g| = 3 + 2 * k) (hk : 0 < k) :
    ∃ γ : ℝ → Spacetime, (∀ s, pathSpeed γ s = V) ∧
      (∀ s, IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} T) ∧
      (∃ ψ, NullTrack ψ γ) ∧
      ∀ m : ℝ, 0 < m →
        ((∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
          DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
          (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
          (∀ t, chargeAt ψ t = 1) ∧ NullTrack ψ γ ∧
          ∀ t, currentRate (ψ (γ t)) =
            basis 0 + (if 0 ≤ g then (-1 : ℝ) else 1) • hopfUnit (r • γ t)) ↔
        ∃ n : ℕ, 0 < n ∧ n ≤ k ∧ m = n * π / T) := by
  let ω := 2 * π / T
  let ρ := V / (ω / r)
  have a : 0 < ω := by unfold ω; positivity
  have b : 0 < ρ := by unfold ρ; positivity
  let γ := fun t => r⁻¹ • levelRing ρ 1 (ω / r) 0 (r * t)
  have time (s : ℝ) :
      IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} T := by
    have j := scaled_circle_first hr b a s
    rw [show 2*π / ω = T by unfold ω; rw [div_div_cancel₀ (by positivity : 2*π ≠ 0)]] at j
    exact j
  refine ⟨γ,fun s => ?_,time,?_,fun m hm => ?_⟩
  · exact (scaled_circle_speed hr b a s).trans (div_mul_cancel₀ _ (div_pos a hr).ne')
  · obtain ⟨ψ,_,_,_,_,p,_⟩ := scaled_circle_wave hr b a hq hg hk
      (m := π/T) (by unfold ω;push_cast;ring)
    exact ⟨ψ,p⟩
  constructor
  · rintro ⟨ψ,h,e,z,c,p,_⟩
    exact mass_from_fibre_time hr hm e h z ((c 0).trans_ne one_ne_zero) hg p (time 0)
  rintro ⟨n,_,nk,rfl⟩
  exact scaled_circle_wave hr b a hq hg nk (by unfold ω;ring)

end Zitter.SelfField
