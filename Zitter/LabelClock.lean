/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FibrePeriod

/-!
# The least return time determines a finite set of masses

The least positive label period is independent of where
the clock starts. All later returns occur at its multiples.
The number of possible cycles is bounded by the field
amplitude. Neither a shell nor a prescribed trajectory
enters this argument.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

open Polynomial
variable {k n : ℕ} {p p' : Polynomial ℂ} {x y : Spacetime} {z ε : ℂ}
variable {γ δ : ℝ → Spacetime} {m r s u t T : ℝ}

theorem least_label_period {α : Type*} {L : ℝ → α} {P : ℝ} (pos : 0 < P)
    (bound : ∃ n : ℕ, 0 < n ∧ n ≤ k ∧ Function.Periodic L (n * P))
    (propagate : ∀ s (n : ℕ), L (s + n * P) = L s → Function.Periodic L (n * P))
    (lattice : ∀ s u, 0 < u → L (s + u) = L s → ∃ n : ℕ, 0 < n ∧ u = n * P) :
    ∃ n : ℕ, 0 < n ∧ n ≤ k ∧
      (∀ s, IsLeast {u : ℝ | 0 < u ∧ L (s + u) = L s} (n * P)) ∧
      ∀ s u, 0 < u → (L (s + u) = L s ↔ ∃ j : ℕ, 0 < j ∧ u = j * (n * P)) := by
  classical
  let n := Nat.find bound
  obtain ⟨hn,hk,hp⟩ : 0 < n ∧ n ≤ k ∧ Function.Periodic L (n * P) := Nat.find_spec bound
  have dvd (i : ℕ) (h : Function.Periodic L (i * P)) : n ∣ i := by
    apply Nat.dvd_of_mod_eq_zero
    have z : Function.Periodic L ((↑(i % n) : ℝ) * P) := by
      rw [Nat.mod_eq_sub_mul_div,Nat.cast_sub (Nat.mul_div_le _ _),Nat.cast_mul,sub_mul,
        mul_comm (n:ℝ),mul_assoc,sub_eq_add_neg]
      exact h.add_period (hp.nat_mul _).neg
    by_contra p
    have a := Nat.mod_lt i hn
    exact (Nat.find_min bound a) ⟨Nat.pos_of_ne_zero p,a.le.trans hk,z⟩
  have e (s u) (hu : 0 < u) : L (s + u) = L s ↔ ∃ j : ℕ, 0 < j ∧ u = j * (n * P) := by
    constructor
    · intro a
      obtain ⟨i,hi,rfl⟩ := lattice s u hu a
      obtain ⟨j,hj⟩ := dvd i (propagate s i a)
      rw [hj] at hi ⊢
      exact ⟨j,Nat.pos_of_ne_zero (right_ne_zero_of_mul hi.ne'),by push_cast;ring⟩
    rintro ⟨j,_,rfl⟩
    exact hp.nat_mul j s
  refine ⟨n,hn,hk,fun s => ⟨⟨by positivity,hp s⟩,?_⟩,e⟩
  intro u h
  obtain ⟨j,hj,rfl⟩ := (e s u h.1).mp h.2
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj)

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g : ℝ}

theorem scaled_hopf_pair_track (hr : 0 < r)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : NullTrack ψ γ) :
    ∃ (k : ℕ) (p p' : Polynomial ℂ), |g| = 3 + 2*k ∧ p.natDegree ≤ k ∧ p'.natDegree ≤ k ∧
      NullTrack (hopfPair k p p' (r⁻¹ * m)) (fun s => r • γ (r⁻¹ * s)) := by
  obtain ⟨e,h,w,c⟩ := unscale_hopf hr eq hψ zero charge
  obtain ⟨k,p,p',b,u,v,z⟩ := hopf_signed_pair e h w c
  have a := (dilate_null_track (inv_pos.mpr hr) path).1
  rw [inv_inv] at a
  refine ⟨k,p,p',b,u,v,?_⟩
  rcases z with z|z
  · rwa [← z]
  rwa [← z,nullTrack_flip]

theorem scaled_label_periods (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : NullTrack ψ γ) :
    let L := fun t => hopfLabel (r • γ t)
    ∃ k : ℕ, |g| = 3 + 2*k ∧ (∃ n : ℕ, 0 < n ∧ n ≤ k ∧ Function.Periodic L (n * (π/m))) ∧
      ∀ s (n : ℕ), L (s + n * (π/m)) = L s → Function.Periodic L (n * (π/m)) := by
  intro L
  obtain ⟨k,p,p',b,u,v,d⟩ := scaled_hopf_pair_track hr eq hψ zero charge path
  obtain ⟨⟨n,hn,hk,hp⟩,w⟩ := hopfPair_label_period u v (by positivity) d
  let F := fun t => hopfLabel (r • γ (r⁻¹ * t))
  have a (t) : F (r*t) = L t := by simp only [F,L,inv_mul_cancel_left₀ hr.ne']
  have j (s : ℝ) (l : ℕ) : r*s + l * (π / (r⁻¹*m)) = r * (s + l * (π/m)) := by
    field_simp
  have e (l : ℕ) (p : Function.Periodic F (l * (π / (r⁻¹*m)))) :
      Function.Periodic L (l * (π/m)) := by
    intro s
    rw [← a,← a s,← j,p]
  refine ⟨k,b,⟨n,hn,hk,e n hp⟩,fun s l o => e l (w (r*s) l ?_)⟩
  change F _ = F _
  rw [j,a,a,o]

/-- No spherical density assumption or shape restriction.
The first return time of the fibre label is the same at every
start time. Its integer ambiguity is at most the degree k fixed
by the prescribed amplitude. -/
theorem scaled_fibre_clock (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : NullTrack ψ γ) :
    let L := fun t => hopfLabel (r • γ t)
    q ≠ 0 ∧ ∃ k n : ℕ, |g| = 3 + 2*k ∧ 0 < n ∧ n ≤ k ∧
      (∀ s, IsLeast {u : ℝ | 0 < u ∧ L (s + u) = L s} (n * (π / m))) ∧
      ∀ s u, 0 < u → (L (s + u) = L s ↔ ∃ j : ℕ, 0 < j ∧ u = j * (n * (π / m))) := by
  intro L
  obtain ⟨_,h,w,c⟩ := unscale_hopf hr eq hψ zero charge
  obtain ⟨hq,_,_⟩ := hopf_amplitude h (fun _ => w _) c
  obtain ⟨k,b,y,f⟩ := scaled_label_periods hr hm eq hψ zero charge path
  have lattice (s u : ℝ) (hu : 0 < u) (e : L (s + u) = L s) :
      ∃ n : ℕ, 0 < n ∧ u = n * (π / m) := by
    obtain ⟨n,p,a⟩ := scaled_label_return hr hm eq hψ zero charge path
      (lt_add_of_pos_right s hu) e
    rw [add_sub_cancel_left] at a
    exact ⟨n,p,a⟩
  obtain ⟨n,p,a,l,g⟩ := least_label_period (div_pos pi_pos hm) y f lattice
  exact ⟨hq,k,n,b,p,a,l,g⟩

theorem scaled_first_five (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (hg : |g| = 5) (path : NullTrack ψ γ) (s : ℝ) :
    IsLeast {u : ℝ | 0 < u ∧ hopfLabel (r • γ (s + u)) = hopfLabel (r • γ s)} (π / m) := by
  obtain ⟨_,k,n,b,p,a,l,_⟩ := scaled_fibre_clock hr hm eq hψ zero charge path
  have y : (k:ℝ) = 1 := by linarith
  have h : k = 1 := by exact_mod_cast y
  have z : n = 1 := by omega
  simpa only [z,Nat.cast_one,one_mul] using l s

end Zitter.SelfField
