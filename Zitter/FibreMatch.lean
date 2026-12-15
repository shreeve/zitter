/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DelayMass

/-!
# What agrees on the rotating set of detector positions

The detector records the full four-current while the selected field
line changes. We also allow simultaneous density observations anywhere
on the swept torus. The comparison includes nonzero density at flashes.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}
variable {γ : ℝ → Spacetime}

/-- Observations at unit field length, with no equation built into
the test. The spectrum theorem specifies positive angular rate and
positive distinct masses, and derives z ≠ 0. -/
structure FibreMatch (ψ φ : Spinor) (z : ℂ) (ω : ℝ) : Prop where
  density : ∀ x, hopfU x ≠ 0 → ‖hopfRatio x‖ = ‖z‖ →
    waveCurrent (ψ x) 0 = waveCurrent (φ x) 0
  flash : ∀ x, hopfU x ≠ 0 → hopfRatio x = ringPoint z ω (x 0) →
    NullAt ψ x ∧ NullAt φ x ∧ waveCurrent (ψ x) = waveCurrent (φ x)

theorem FibreMatch.chart (h : FibreMatch ψ φ z ω) (t : ℝ) :
    let x := hopfChart t (ringPoint z ω t)
    NullAt ψ x ∧ NullAt φ x ∧ waveCurrent (ψ x) = waveCurrent (φ x) :=
  h.flash _ (hopfChart_off_axis _ _) (hopfRatio_chart _ _)

theorem FibreMatch.track (h : FibreMatch ψ φ z ω)
    (d : Differentiable ℝ γ)
    (p : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t) :
    NullTrack ψ γ ∧ NullTrack φ γ ∧ ∀ t, waveCurrent (ψ (γ t)) = waveCurrent (φ (γ t)) := by
  have e (t) := h.flash (γ t) (p t).2.1 (by rw [(p t).1,(p t).2.2])
  exact ⟨⟨d,fun t => ⟨(p t).1,(e t).1⟩⟩,
    ⟨d,fun t => ⟨(p t).1,(e t).2.1⟩⟩,fun t => (e t).2.2⟩

theorem FibreMatch.flip (h : FibreMatch ψ φ z ω) :
    FibreMatch (fun x => sectorFlip (ψ x)) (fun x => sectorFlip (φ x)) z ω := by
  constructor
  · intro x p e
    rw [flip_density,flip_density,h.density x p e]
  intro x p e
  obtain ⟨u,v,c⟩ := h.flash x p e
  refine ⟨NullAt_flip.mpr u,NullAt_flip.mpr v,?_⟩
  funext l
  cases l using Fin.cases with
  | zero => rw [flip_density,flip_density,c]
  | succ i => rw [flip_flow,flip_flow,c]

theorem fibre_match_powers (hi : i ≤ k) (hj : j ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (hq : q ≠ 0) (hz : z ≠ 0) (f : 2 * m + i * ω = j * ω)
    (f' : 2 * M + a * ω = b * ω) (hg : |g| = 3 + 2 * k)
    (w : ringWeight k i z + ringWeight k j z = ringWeight k a z + ringWeight k b z) :
    ∃ ψ φ, UnitHopfMode q g m ψ ∧ UnitHopfMode q g M φ ∧ FibreMatch ψ φ z ω := by
  by_cases e : 0 ≤ g
  · rw [abs_of_nonneg e] at hg
    obtain ⟨_,_,h,h',d,b⟩ := matched_ring_modes hi hj ha hb hq hz f f' w
    rw [hg]
    exact ⟨_,_,h,h',d,b⟩
  rw [abs_of_neg (not_le.mp e)] at hg
  obtain ⟨_,_,h,h',d,b⟩ := matched_ring_modes hi hj ha hb (neg_ne_zero.mpr hq) hz f f' w
  have u := h.flip
  have v := h'.flip
  rw [neg_neg,← hg,neg_neg] at u v
  exact ⟨_,_,u,v,(FibreMatch.mk d b).flip⟩

theorem fibreMatch_examples (ω : ℝ) :
    (∃ ψ φ, FibreMatch ψ φ 2 ω) ∧ ¬FibreMatch 0 0 2 ω := by
  have w := (ringWeight_seven (z:=2) two_ne_zero).1.mpr (by norm_num)
  obtain ⟨ψ,φ,_,_,h⟩ := fibre_match_powers (k:=2) (i:=0) (j:=1) (a:=0) (b:=2)
    (m:=ω/2) (M:=ω) (g:=7) (by decide) (by decide) (by decide) (by decide)
    one_ne_zero (z:=2) two_ne_zero (by push_cast;ring) (by push_cast;ring)
    (by norm_num) (by rw [w])
  refine ⟨⟨ψ,φ,h⟩,fun p => ?_⟩
  have u := (p.chart 0).1.1
  simp [waveCurrent] at u

theorem FibreMatch.winding (f : FibreMatch ψ φ z ω) (hm : 0 < m) (hmM : m < M)
    (hω : 0 < ω) (h : UnitHopfMode q g m ψ) (h' : UnitHopfMode q g M φ) :
    q ≠ 0 ∧ z ≠ 0 ∧ ∃ k i j : ℕ, |g| = 3 + 2*k ∧ 0 < i ∧ i < j ∧ j ≤ k ∧
      2*m = i*ω ∧ 2*M = j*ω := by
  let γ := fun t => hopfChart t (ringPoint z ω t)
  have p (t) : γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t :=
    ⟨rfl,hopfChart_off_axis _ _,hopfRatio_chart _ _⟩
  obtain ⟨hq,hz,k,i,r,hi,_,u⟩ := hopf_ring_necessary hm h.dirac h.smooth h.zero p
    ((h.charge 0).trans_ne one_ne_zero) hω (s:=0)
    (Eventually.of_forall (fun t => (f.chart t).1)).frequently
  obtain ⟨_,_,l,j,r',_,hj,v⟩ := hopf_ring_necessary (hm.trans hmM) h'.dirac h'.smooth
    h'.zero p ((h'.charge 0).trans_ne one_ne_zero) hω (s:=0)
    (Eventually.of_forall (fun t => (f.chart t).2.1)).frequently
  have e : (k:ℝ) = l := by linarith
  have a : k = l := by exact_mod_cast e
  have b : (i:ℝ) < j := (mul_lt_mul_iff_left₀ hω).mp (by linarith)
  exact ⟨hq,hz,k,i,j,r,hi,by exact_mod_cast b,hj.trans a.ge,u,v⟩

end Zitter.SelfField
