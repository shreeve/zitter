/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TangentLine

/-!
# Counting possible velocities at fixed speed

The apparent transverse speed is compulsory. The signed
parallel component has two choices above threshold, one
at threshold and none below it. This test concerns the
speed at one event. The track itself can be chosen to
repeat, with no cap elsewhere.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {r s : ℝ} {x w v : Spacetime} {δ : ℝ → Spacetime}

/-- Tangents in coordinate time sampled at a cluster of nonzero
lightlike readings, with spatial speed V at x. No restriction is
placed on the speed at other events. -/
def flashVelocities (ψ : Spinor) (x : Spacetime) (V : ℝ) : Set Spacetime :=
  {v | ∃ γ : ℝ → Spacetime, γ (x 0) = x ∧ DifferentiableAt ℝ γ (x 0) ∧
    (∃ᶠ s in 𝓝[≠] (x 0), γ s 0 = s ∧ NullAt ψ (γ s)) ∧
    deriv γ (x 0) = v ∧ radius3 (fun i => v i.succ) = V}

theorem flash_velocity_analytic (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P) :
    v ∈ flashVelocities ψ x V ↔
      ∃ γ, RepeatingTrack m ψ γ ∧ γ (x 0) = x ∧ deriv γ (x 0) = v ∧ pathSpeed γ (x 0) = V := by
  constructor
  · rintro ⟨γ,j,h,n,y,f⟩
    obtain ⟨δ,p,o,l⟩ := scaled_tangent_extension hr hm eq hψ zero charge shell h n
    exact ⟨δ,p,o.trans j,l.trans y,by rw [pathSpeed,l,y];exact f⟩
  rintro ⟨γ,p,j,y,f⟩
  exact ⟨γ,j,p.track.1 _,(Eventually.of_forall p.track.2).frequently,y,by rw [← y];exact f⟩

theorem hopf_shift_speed (x : Spacetime)
    (p : (∑ i : Fin 3, hopfUnit x i.succ * w i.succ) = 0) (k : ℝ) :
    radius3 (fun i => (w + k • hopfUnit x) i.succ) ^ 2 =
      radius3 (fun i => w i.succ) ^ 2 + k ^ 2 := by
  have h (a b : ℝ) : (b + k * a)^2 = b^2 + 2*k*(a*b) + k ^ 2*a^2 := by ring
  simp only [radius3_sq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,Finset.sum_add_distrib,
    ← Finset.mul_sum,p,hopfUnit_length,mul_one,mul_zero,add_zero]

private theorem line_count {S : Set Spacetime} {a : ℝ}
    (e : ∀ v, v ∈ S ↔ ∃ k : ℝ, k ^ 2 = a ∧ v = w + k • hopfUnit x) :
    S.encard = if a < 0 then 0 else if a = 0 then 1 else 2 := by
  split
  next h =>
    rw [encard_eq_zero,eq_empty_iff_forall_notMem]
    intro v y
    obtain ⟨k,p,_⟩ := (e v).mp y
    exact (sq_nonneg k).not_gt (p.trans_lt h)
  next h =>
    split
    next z =>
      have y : S = {w} := by
        ext v
        simp [e,z]
      rw [y,encard_singleton]
    next z =>
      have pos : 0 < a := lt_of_le_of_ne (not_lt.mp h) (Ne.symm z)
      have p : S = {w + √a • hopfUnit x,w + (-√a) • hopfUnit x} := by
        ext v
        rw [e,mem_insert_iff,mem_singleton_iff]
        constructor
        · rintro ⟨k,q,rfl⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (q.trans (sq_sqrt pos.le).symm) with rfl|rfl
          · exact .inl rfl
          exact .inr rfl
        rintro (rfl|rfl)
        · exact ⟨_,sq_sqrt pos.le,rfl⟩
        exact ⟨-√a,by rw [neg_sq,sq_sqrt pos.le],rfl⟩
      rw [p,encard_pair]
      intro b
      have j := congrArg (fun u : Spacetime =>
        ∑ i : Fin 3, hopfUnit x i.succ * u i.succ) b
      rw [hopf_shift_projection,hopf_shift_projection] at j
      linarith [sqrt_pos.mpr pos]

theorem scaled_flash_choices (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (hg : |g| = 5) (spot : NullAt ψ x) (hv : 0 ≤ V) :
    let B := radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) x)
    (flashVelocities ψ x V).encard =
      if B * V ^ 2 < 5 * m ^ 2 then 0 else if B * V ^ 2 = 5 * m ^ 2 then 1 else 2 := by
  intro B
  obtain ⟨pos,w,_,perp,f,all,realize⟩ :=
    scaled_flash_tangents hr hm eq hψ zero charge shell hg spot
  change 0 < B at pos
  let A := radius3 (fun i => w i.succ) ^ 2
  change B * A = 5 * m ^ 2 at f
  have e (v) : v ∈ flashVelocities ψ x V ↔
      ∃ k : ℝ, k ^ 2 = V^2 - A ∧ v = w + k • hopfUnit (r • x) := by
    constructor
    · rintro ⟨γ,j,h,n,rfl,b⟩
      obtain ⟨k,y⟩ := all γ j h n
      refine ⟨k,?_,y⟩
      rw [← b,y,hopf_shift_speed _ perp]
      unfold A
      ring
    rintro ⟨k,y,rfl⟩
    obtain ⟨γ,p,j,u⟩ := realize k
    refine ⟨γ,j,p.track.1 _,(Eventually.of_forall p.track.2).frequently,u,
      (sq_eq_sq₀ (norm_nonneg _) hv).mp ?_⟩
    change radius3 (fun i => (w + k • hopfUnit (r • x)) i.succ) ^ 2 = V ^ 2
    rw [hopf_shift_speed _ perp,y]
    unfold A
    ring
  rw [line_count e,← f]
  simp only [mul_lt_mul_iff_right₀ pos,mul_right_inj' pos.ne',sub_neg,sub_eq_zero]

/-- At any field length this is the exact threshold for the initial
speed on a repeating track. A bound over the whole history is a
separate condition. -/
theorem scaled_flash_speeds (hr : 0 < r) (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P) :
    (∃ γ, RepeatingTrack m ψ γ ∧ γ (x 0) = x ∧ pathSpeed γ (x 0) = V) ↔
      0 ≤ V ∧ |g| = 5 ∧ NullAt ψ x ∧
      5 * m ^ 2 ≤ radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) x) * V ^ 2 := by
  let B := radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) x)
  have choice (h : 0 ≤ V) (j : |g| = 5) (n : NullAt ψ x) :
      (flashVelocities ψ x V).Nonempty ↔ 5*m^2 ≤ B*V^2 := by
    rw [← Set.encard_pos,scaled_flash_choices hr hm eq hψ zero charge shell j n h]
    change 0 < (if B*V^2 < 5*m^2 then (0 : ℕ∞) else if B*V^2 = 5*m^2 then 1 else 2) ↔ _
    split
    next a => simp [not_le.mpr a]
    next a =>
      split <;> simp [le_of_not_gt a]
  constructor
  · rintro ⟨γ,p,y,h⟩
    have hv : 0 ≤ V := h ▸ (show 0 ≤ pathSpeed γ (x 0) from norm_nonneg _)
    have e := scaled_sampling_event hr hm eq hψ zero charge shell
      (p.track.1 (x 0)) (Eventually.of_forall p.track.2).frequently
    rw [y] at e
    refine ⟨hv,e.1,e.2,(choice hv e.1 e.2).mp ⟨deriv γ (x 0),?_⟩⟩
    exact (flash_velocity_analytic hr hm eq hψ zero charge shell).mpr ⟨γ,p,y,rfl,h⟩
  rintro ⟨hv,j,n,e⟩
  obtain ⟨v,w⟩ := (choice hv j n).mpr e
  obtain ⟨γ,p,y,_,h⟩ := (flash_velocity_analytic hr hm eq hψ zero charge shell).mp w
  exact ⟨γ,p,y,h⟩

end Zitter.SelfField
