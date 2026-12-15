/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CircleModulus

/-!
# What density along a flash path measures

For a rotating projection, normalize the local density by the known
geometric factor. The remaining datum is the squared modulus of one
polynomial. Its degree plus the number of windings is at most k.
A monomial then has exactly the two charge costs already calculated.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}
variable {p p' : Polynomial ℂ} {γ : ℝ → Spacetime}

theorem UnitHopfMode.represent (h : UnitHopfMode q g m ψ) (hg : |g| = 3 + 2 * k) :
    ∃ p p' : Polynomial ℂ, p.natDegree ≤ k ∧ p'.natDegree ≤ k ∧
      chargeAt (hopfPair k p p' m) 0 = 1 ∧
      (∀ x, waveCurrent (ψ x) 0 = waveCurrent (hopfPair k p p' m x) 0) ∧
      ∀ x, NullAt ψ x ↔ NullAt (hopfPair k p p' m) x := by
  obtain ⟨l,p,p',a,b,d,e⟩ := hopf_signed_pair h.dirac h.smooth h.zero
    ((h.charge 0).trans_ne one_ne_zero)
  have v : (l:ℝ) = k := by linarith
  obtain rfl : l = k := by exact_mod_cast v
  refine ⟨p,p',b,d,?_⟩
  rcases e with e|e
  · simp only [← e,h.charge,iff_self,forall_const,and_self]
  rw [← e,flip_charge,h.charge]
  exact ⟨rfl,fun x => (flip_density _).symm,fun _ => NullAt_flip.symm⟩

private theorem flash_density (hp : p.natDegree ≤ k) (hu : hopfU x ≠ 0)
    (h : NullAt (hopfPair k p p' m) x) :
    waveCurrent (hopfPair k p p' m x) 0 = ‖p.eval (hopfRatio x)‖ ^ 2 *
      (2 * ‖hopfU x ^ k‖ ^ 2 * (lossDen x)⁻¹ ^ 2) := by
  have a := h.2
  rw [hopfPair,lossWave_null_iff] at a
  have e : ‖hopfForm k p' x‖ = ‖hopfForm k p x‖ := by
    rw [← massTurn_norm (hopfForm k p' x) m (x 0)]
    rcases a with w|w <;> simp [w]
  rw [hopfPair_density,e,hopfForm_apply hp hu,norm_mul,mul_pow]
  ring

private theorem power_cost (h : i + n ≤ k) (hz : z ≠ 0) {ε : ℂ} (he : ε = 1 ∨ ε = -1)
    (hp : p = C c * X ^ i) (e : p' = C (ε / z ^ n) * (X ^ n * p))
    (u : chargeAt (hopfPair k p p' m) 0 = 1) :
    ‖p.eval z‖ ^ 2 * (ringWeight k i z + ringWeight k (i + n) z) = 1 := by
  have a : i ≤ k := by omega
  have b : p' = C (ε * c / z^n) * X ^ (i + n) := by
    rw [e,hp,pow_add,show ε*c/z^n = ε/z^n*c by ring,map_mul]
    ring
  rw [hp,b,hopfPair_power_charge a h] at u
  have d : ‖ε‖ = 1 := by rcases he with rfl|rfl <;> simp
  rw [hp,eval_mul,eval_C,eval_pow,eval_X,ringWeight,ite_eq_left a,ringWeight,ite_eq_left h]
  rw [norm_div,norm_mul,d,one_mul,norm_pow] at u
  rw [norm_mul,norm_pow,pow_add]
  rw [← u]
  have p := norm_ne_zero_iff.mpr hz
  simp only [← pow_mul,mul_comm n 2,div_pow]
  field_simp
  ring

theorem UnitHopfMode.ring_profile (h : UnitHopfMode q g m ψ)
    (hg : |g| = 3 + 2 * k) (hm : 0 < m) (hω : 0 < ω) (freq : 2 * m = n * ω)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (spots : ∀ t, NullAt ψ (γ t)) :
    ∃ p : Polynomial ℂ, p.natDegree+n ≤ k ∧ p.eval z ≠ 0 ∧
      (∀ t, waveCurrent (ψ (γ t)) 0 = ‖p.eval (ringPoint z ω t)‖ ^ 2 *
        (2 * ‖hopfU (γ t) ^ k‖ ^ 2 * (lossDen (γ t))⁻¹ ^ 2)) ∧
      ∀ c : ℂ, p = C c * X ^ p.natDegree →
        ‖p.eval z‖ ^ 2 * (ringWeight k p.natDegree z + ringWeight k (p.natDegree+n) z) = 1 := by
  obtain ⟨p,p',hp,hp',u,d,s⟩ := h.represent hg
  have fl (t) := (s _).mp (spots t)
  obtain ⟨_,y,hz,j,ε,_,_,e,he,q,b⟩ :=
    (hopfPair_orbit_iff hp hp' path hm).mp ⟨hω,fl⟩
  have a : (j:ℝ) = n := mul_right_cancel₀ hω.ne' (e.symm.trans freq)
  obtain rfl : j = n := by exact_mod_cast a
  refine ⟨p,q,by simpa only [ringPoint_zero] using y 0,fun t => ?_,
    fun _ hc => power_cost q hz he hc b u⟩
  rw [d,flash_density hp (path t).2.1 (fl t),(path t).2.2]

end Zitter.SelfField
