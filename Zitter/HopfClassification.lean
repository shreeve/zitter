/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfTime

/-!
# Classification in the prescribed positive fields

At strength 3 + 2k a finite spatial zero mode on one slice is
specified by two independent forms. The full Dirac equation in
the given temporal gauge fixes both phases at all later and earlier
times, with no additional assumptions on time dependence.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

theorem hopf_slice_forms
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) :
    ∃ p r : Polynomial ℂ, p.natDegree ≤ k ∧ r.natDegree ≤ k ∧
      ∀ w : Spacetime, w 0 = t → ψ w = hopfPair k p r 0 w := by
  obtain ⟨p,⟨hp,a⟩,_⟩ := hopfScalar_form hq hg hψ zero hi weight (.inl rfl)
  obtain ⟨r,⟨hr,b⟩,_⟩ := hopfScalar_form hq hg hψ zero hi weight (.inr rfl)
  refine ⟨p,r,hp,hr,fun w hw => ?_⟩
  rw [aligned_loss (hopf_aligned_at hq hg hψ zero hi hw), a _ hw, b _ hw]
  rfl

theorem hopf_pair_classification (hq : q ≠ 0) (m : ℝ) (k : ℕ) (ψ : Spinor) :
    (ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q (3 + 2 * k)) ψ ∧
      (∀ x, spatialAction q (hopfPotential q (3 + 2 * k)) ψ x = 0) ∧
      Integrable (fun y => waveCurrent (ψ (slice 0 y)) 0)) ↔
    ∃! p : Polynomial ℂ × Polynomial ℂ, p.1.natDegree ≤ k ∧ p.2.natDegree ≤ k ∧
      ψ = hopfPair k p.1 p.2 m := by
  constructor
  · rintro ⟨hψ, eq, zero, hi⟩
    have hg : 0 < (3 + 2 * k : ℝ) := by positivity
    obtain ⟨p,r,hp,hr,h⟩ := hopf_slice_forms hq hg hψ (fun y => zero (slice 0 y)) hi
      (k := k) rfl
    have e : ψ = hopfPair k p r m := by
      refine hopf_time_unique eq hψ zero (hopfPair_dirac hq hp hr m) (hopfPair_smooth hp hr m)
        (hopfPair_zero hq hp hr m) (fun y => ?_)
      rw [h _ rfl, hopfPair_initial k p r m rfl]
      rfl
    refine ⟨(p,r),⟨hp,hr,e⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,hc⟩
    obtain ⟨u,v⟩ := hopfPair_injective ha hb hp hr (hc.symm.trans e)
    exact Prod.ext u v
  rintro ⟨⟨p,r⟩,⟨hp,hr,e⟩,_⟩
  rw [e]
  exact ⟨hopfPair_smooth hp hr m, hopfPair_dirac hq hp hr m, hopfPair_zero hq hp hr m,
    hopfPair_integrable hp hr m 0⟩

end Zitter.SelfField
