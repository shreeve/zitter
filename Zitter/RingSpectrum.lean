/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairNormalization

/-!
# Necessary conditions and normalized examples for each winding

Fix a positive mass and a positive angular rate. A finite
spatial zero mode in the prescribed field can display the
pattern precisely at the allowed integer ratios. No
restriction on the radial shape is used here.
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

variable {ω s b : ℝ} {n : ℕ}
variable {γ : ℝ → Spacetime}

theorem positive_ring_necessary (hm : 0 < m) (hg : 0 ≤ g)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (charge : chargeAt ψ t ≠ 0) (hω : 0 < ω)
    (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    q ≠ 0 ∧ z ≠ 0 ∧ ∃ k n : ℕ, |g| = 3 + 2*k ∧ 0 < n ∧ n ≤ k ∧ 2*m = n*ω := by
  obtain ⟨hq,k,b⟩ := hopf_amplitude hψ (fun y => zero (slice t y)) charge
  have c := (hopf_charge_static eq hψ zero 0 t).trans_ne charge
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ 0).trans_ne c)
  rw [abs_of_nonneg hg] at b
  rw [b] at eq zero
  obtain ⟨⟨p,r⟩,⟨hp,hr,e⟩,_⟩ :=
    (hopf_pair_classification hq m k ψ).mp ⟨hψ,eq,zero,i⟩
  rw [e] at spots
  obtain ⟨v,n,_,hn,nk,d,_⟩ := ring_necessary hm hp hr path hω spots
  exact ⟨hq,v,k,n,(abs_of_nonneg hg).trans b,hn,nk,d⟩

theorem hopf_ring_necessary (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (charge : chargeAt ψ t ≠ 0) (hω : 0 < ω)
    (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    q ≠ 0 ∧ z ≠ 0 ∧ ∃ k n : ℕ, |g| = 3 + 2*k ∧ 0 < n ∧ n ≤ k ∧ 2*m = n*ω := by
  rcases le_total 0 g with a|a
  · exact positive_ring_necessary hm a eq hψ zero path charge hω spots
  obtain ⟨e,z⟩ := hopf_flip_full eq hψ zero
  have h := positive_ring_necessary hm (neg_nonneg.mpr a) e (flip_smooth hψ) z path
    ((flip_charge ψ t).trans_ne charge) hω (s := s) (spots.mono fun _ w => NullAt_flip.mpr w)
  simpa only [neg_ne_zero, abs_neg] using h

theorem locked_loss_rate (hu : u ≠ 0) (lock : massTurn v m (x 0) = u) :
    currentRate (lossWave m u v x) = basis 0 + (-1 : ℝ) • hopfUnit x := by
  have b : ‖v‖ = ‖u‖ := by rw [← massTurn_norm v m (x 0),lock]
  have d : ‖u‖^2 + ‖v‖^2 ≠ 0 := by rw [b]; positivity
  have e : massTurn (-2 * star u * v / ↑(‖u‖^2 + ‖v‖^2)) m (x 0) = -1 := by
    rw [massTurn,div_mul_eq_mul_div,div_eq_iff (Complex.ofReal_ne_zero.mpr d),
      mul_assoc (-2 * star u),show v * Complex.exp (↑(2*m*x 0) * Complex.I) = u from lock,
      b,Complex.ofReal_add,complex_sq_eq]
    ring
  rw [lossWave_rate d,e,Complex.neg_re,Complex.one_re]

theorem positive_ring_rate (hq : q ≠ 0) (hω : 0 < ω) (hne : z ≠ 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (nk : n ≤ k) (e : 2 * m = n * ω) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q (3 + 2*k)) ψ ∧
        (∀ x, spatialAction q (hopfPotential q (3 + 2*k)) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
        (∀ t, NullAt ψ (γ t) ∧ currentRate (ψ (γ t)) = basis 0 + (-1 : ℝ) • hopfUnit (γ t)) := by
  let r := C ((1:ℂ) / z ^ n) * (X ^ n * 1)
  have d : r.natDegree = n := by
    have w := ring_degree (p := 1) (p' := r) (n := n) (.inl rfl) hne one_ne_zero rfl
    simpa only [natDegree_one,zero_add] using w
  have hr := d.trans_le nk
  have hp : (1:Polynomial ℂ).natDegree ≤ k := by simp
  have b := ring_sufficient hp hr path (ε := 1) (.inl rfl) hω hne e rfl (fun t => by simp)
  obtain ⟨c,hc,h⟩ := hopfPair_normalize hp hr (b 0).1
  have a : (C c * (1:Polynomial ℂ)).natDegree ≤ k := by rwa [natDegree_C_mul hc]
  have f : (C c * r).natDegree ≤ k := by rwa [natDegree_C_mul hc]
  refine ⟨_,hopfPair_smooth a f m,hopfPair_dirac hq a f m,hopfPair_zero hq a f m,
    h,fun s => ⟨(hopfPair_scaled_spot hc).mpr (b s),?_⟩⟩
  obtain ⟨t,u,w⟩ := path s
  have j := (ring_polynomial_iff hω hne e 1 (p := 1) (p' := r)).mpr rfl s
  rw [one_mul] at j
  unfold hopfPair
  apply locked_loss_rate
  · rw [hopfForm_scale,hopfForm_apply hp u]
    exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ u) (by simp))
  rw [hopfForm_scale k c r,hopfForm_scale k c 1,hopfForm_apply hp u,hopfForm_apply hr u,w,t]
  change c * (hopfU (γ s)^k * r.eval (ringPoint z ω s)) * helixPhase (2*m) s = _
  rw [mul_assoc,mul_assoc,j]

theorem positive_ring_example (hq : q ≠ 0) (hω : 0 < ω) (hne : z ≠ 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (nk : n ≤ k) (e : 2 * m = n * ω) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q (3 + 2*k)) ψ ∧
        (∀ x, spatialAction q (hopfPotential q (3 + 2*k)) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
        (∀ t, NullAt ψ (γ t)) := by
  obtain ⟨ψ,h,d,w,c,a⟩ := positive_ring_rate hq hω hne path nk e
  exact ⟨ψ,h,d,w,c,fun s => (a s).1⟩

theorem hopf_ring_spectrum (hm : 0 < m) (q g : ℝ)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
        0 < ω ∧ ∀ t, NullAt ψ (γ t)) ↔
    0 < ω ∧ q ≠ 0 ∧ z ≠ 0 ∧ ∃ k n : ℕ, |g| = 3 + 2*k ∧ 0 < n ∧ n ≤ k ∧ 2*m = n*ω := by
  constructor
  · rintro ⟨ψ,hψ,e,z,c,h⟩
    exact ⟨h.1,hopf_ring_necessary hm e hψ z path ((c 0).trans_ne one_ne_zero)
      h.1 (s := 0) (Eventually.of_forall h.2).frequently⟩
  rintro ⟨hω,hq,hne,k,n,b,_,nk,e⟩
  rcases le_total 0 g with a|a
  · rw [abs_of_nonneg a] at b
    rw [b]
    obtain ⟨ψ,hψ,w,d,c,h⟩ := positive_ring_example hq hω hne path nk e
    exact ⟨ψ,hψ,w,d,c,hω,h⟩
  rw [abs_of_nonpos a] at b
  obtain ⟨ψ,hψ,w,d,c,h⟩ := positive_ring_example (neg_ne_zero.mpr hq) hω hne path nk e
  rw [← b] at w d
  obtain ⟨v,u⟩ := hopf_flip_full w hψ d
  rw [neg_neg,neg_neg] at v u
  exact ⟨_,flip_smooth hψ,v,u,fun t => (flip_charge ψ t).trans (c t),
    hω,fun t => NullAt_flip.mpr (h t)⟩

theorem hopf_zitter_spectrum (hm : 0 < m) (q g ω : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
        NullHelix ψ ω) ↔
    0 < ω ∧ q ≠ 0 ∧ ω ≠ 1 ∧ ∃ k n : ℕ, |g| = 3 + 2*k ∧ 0 < n ∧ n ≤ k ∧ 2*m = n*ω := by
  by_cases h : 0 < ω
  · have e := hopf_ring_spectrum hm q g (zitter_projection h.ne')
    rw [ne_eq (↑(ringRatio ω) : ℂ),Complex.ofReal_eq_zero, ringRatio_zero_iff h] at e
    exact e
  simp [NullHelix,h]

end Zitter.SelfField
