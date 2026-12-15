/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FibreMatch

/-!
# Every pair of allowed masses can agree on every travelling probe

One wave has one unit of number charge, and so does the other.
The same external field and the same clock are used in both.
The selected torus may depend on the pair. A single torus for all
masses at once would be a stronger statement.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}
variable {ρ : ℝ}

theorem matched_mass_pair (hq : q ≠ 0) (hg : |g| = 3 + 2 * k)
    (hij : i < j) (hj : j ≤ k) (f : 2 * m = i * ω) (f' : 2 * M = j * ω) :
    ∃ r : ℝ, 0 < r ∧ ∃ ψ φ,
      UnitHopfMode q g m ψ ∧ UnitHopfMode q g M φ ∧ FibreMatch ψ φ ↑r ω := by
  obtain ⟨r,⟨hr,b⟩,_⟩ := ringWeight_unique hij hj
  have z : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨r,hr,?_⟩
  exact fibre_match_powers (Nat.zero_le _) (hij.le.trans hj) (Nat.zero_le _) hj hq z
    (by simpa using f) (by simpa using f') hg (by rw [b])

/-- For any two positive masses, at a given angular frequency and
fixed potential, agreement on some rotating fibre is equivalent to
both individual winding conditions. -/
theorem fibre_match_spectrum (hm : 0 < m) (hmM : m < M) (hω : 0 < ω) (q g : ℝ) :
    (∃ z ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g M φ ∧ FibreMatch ψ φ z ω) ↔
      q ≠ 0 ∧ ∃ k i j : ℕ, |g| = 3 + 2*k ∧ 0 < i ∧ i < j ∧ j ≤ k ∧
        2*m = i*ω ∧ 2*M = j*ω := by
  constructor
  · rintro ⟨_,_,_,h,h',v⟩
    obtain ⟨p,_,e⟩ := v.winding hm hmM hω h h'
    exact ⟨p,e⟩
  rintro ⟨p,k,i,j,a,_,b,c,u,v⟩
  obtain ⟨r,_,w⟩ := matched_mass_pair p a b c u v
  exact ⟨↑r,w⟩

/-- Equator with prescribed positive real ratio. -/
theorem inner_ratio (hr : 0 < r) :
    let ρ := √(1+r^2)-r
    0 < ρ ∧ levelRatio ρ 0 0 = r := by
  intro ρ
  have h : 0 < ρ := sub_pos.mpr ((lt_sqrt hr.le).mpr (by linarith))
  refine ⟨h,?_⟩
  have a : (1-ρ^2)/(2*ρ) = r := by
    rw [div_eq_iff (by positivity)]
    unfold ρ
    linear_combination -sq_sqrt (by positivity : 0 ≤ 1+r^2)
  apply Complex.ext <;> simp [levelRatio,helixPhase,a]

theorem FibreMatch.equator (f : FibreMatch ψ φ z ω) (hz : z ≠ 0) (hω : 0 < ω)
    (hρ : 0 < ρ) (e : levelRatio ρ 0 0 = z) :
    let γ := levelRing ρ 0 ω 0
    NullTrack ψ γ ∧ NullTrack φ γ ∧
      (∀ t, waveCurrent (ψ (γ t)) = waveCurrent (φ (γ t))) ∧
      (∀ t, pathSpeed γ t = ρ * ω) ∧
      ∀ s, IsLeast {u : ℝ | 0 < u ∧ hopfLabel (γ (s + u)) = hopfLabel (γ s)} (2*π/ω) := by
  intro γ
  obtain ⟨d,w⟩ := levelRing_speed hρ 0 0 hω
  have p (t) : γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t :=
    e ▸ levelRing_projection hρ 0 ω 0 t
  obtain ⟨a,b,c⟩ := f.track d p
  refine ⟨a,b,c,w,fun s => ?_⟩
  have u (t) : hopfLabel (γ t) = some (ringPoint z ω t) := by
    rw [hopfLabel,ite_eq_right (p t).2.1,(p t).2.2]
  simp only [u,Option.some.injEq]
  exact ringPoint_first hz hω s

/-- The two explicit degree-two calibrations. For the first the upper
power is the same. For the second the lower power is the same. -/
theorem matched_seven (hq : q ≠ 0) (hg : |g| = 7)
    (hz : ‖z‖ ^ 2 = 4 ∨ ‖z‖ ^ 2 = 2 / 3) (m : ℝ) :
    ∃ ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g (2*m) φ ∧ FibreMatch ψ φ z (2*m) := by
  have p : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have h : |g| = 3 + 2 * (2:ℕ) := by norm_num; linarith
  rcases hz with a|a
  · exact fibre_match_powers (k:=2) (i:=0) (j:=1) (a:=0) (b:=2)
      (by decide) (by decide) (by decide) (by decide) hq p
      (by push_cast;ring) (by push_cast;ring) h (by rw [(ringWeight_seven p).1.mpr a])
  exact fibre_match_powers (k:=2) (i:=1) (j:=2) (a:=0) (b:=2)
    (by decide) (by decide) (by decide) (by decide) hq p
    (by push_cast;ring) (by push_cast;ring) h (by rw [(ringWeight_seven p).2.mpr a])

end Zitter.SelfField
