/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PeriodicLift

/-!
# Tangents to the moving set of lightlike readings

The rates of the mixed coordinates fix the along-field
part of the velocity. Subtracting two such measurements
at the same event gives a pure common rotation, hence
a displacement parallel to the field.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {m l k s : ℝ} {a b c d : ℂ} {x y : Spacetime} {γ δ : ℝ → Spacetime}

theorem unitary_phase_projection (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (spot : NullAt (hopfMix m a b c d) (γ s)) (h : DifferentiableAt ℝ γ s)
    (e : HasDerivAt (fun r => hopfLinear a b (γ r)) (↑l * Complex.I * hopfLinear a b (γ s)) s)
    (f : HasDerivAt (fun r => hopfLinear c d (γ r)) (↑k * Complex.I * hopfLinear c d (γ s)) s) :
    (∑ i : Fin 3, hopfUnit (γ s) i.succ * deriv γ s i.succ) =
      (l + k) * lossDen (γ s) / 4 := by
  obtain ⟨p,q,_⟩ := unitary_null_values mix spot
  have z := unitary_vertical_rate mix h e f
  rw [Complex.add_im,phase_imaginary_half p,phase_imaginary_half q] at z
  have w := lossDen_pos (γ s)
  field_simp at z
  linarith

theorem unitary_launch (hm : m ≠ 0) (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (spot : NullAt (hopfMix m a b c d) x) (k : ℝ) :
    ∃ γ, RepeatingTrack m (hopfMix m a b c d) γ ∧ γ (x 0) = x ∧
      (∑ i : Fin 3, hopfUnit x i.succ * deriv γ (x 0) i.succ) = k ∧
      pathSpeed γ (x 0) ^ 2 = (m * lossDen x / 2) ^ 2 + k ^ 2 := by
  obtain ⟨γ,p,j,f,g⟩ := unitary_periodic_lift hm mix spot (m + 2*k/lossDen x)
  have n := (p.track.2 (x 0)).2
  have d := p.track.1 (x 0)
  have e := unitary_phase_projection (l := m + 2*k/lossDen x)
    (k := m + 2*k/lossDen x - 2*m) mix n d (by rw [j];exact f) (by rw [j];exact g)
  have y := (unitary_spot_transverse mix d (Eventually.of_forall p.track.2).frequently).2
  rw [j] at e y
  have b : (∑ i : Fin 3, hopfUnit x i.succ * deriv γ (x 0) i.succ) = k := by
    have r := lossDen_pos x
    rw [e]
    field_simp
    ring
  rw [b] at y
  exact ⟨γ,p,j,b,by linarith⟩

private theorem vertical_of_length (h : y 0 = 0)
    (proj : (∑ i : Fin 3, hopfUnit x i.succ * y i.succ) = k)
    (len : radius3 (fun i => y i.succ) ^ 2 = k ^ 2) :
    y = k • hopfUnit x := by
  let v : Space := fun i => y i.succ - k * hopfUnit x i.succ
  have norm : radius3 v ^ 2 = 0 := by
    rw [radius3_sq] at len ⊢
    have e (a b : ℝ) : (b - k * a)^2 = b^2 - 2*k*(a*b) + k^2*a^2 := by ring
    simp only [v,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      len,proj,hopfUnit_length]
    ring
  have w := (radius3_zero_iff v).mp (sq_eq_zero_iff.mp norm)
  funext i
  refine Fin.cases (by rw [h,Pi.smul_apply,hopfUnit_zero,smul_zero]) (fun j => ?_) i
  exact sub_eq_zero.mp (congrFun w j)

theorem unitary_common_rate (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (spot : NullAt (hopfMix m a b c d) (γ s)) (h : DifferentiableAt ℝ γ s)
    (time : deriv γ s 0 = 0)
    (e : HasDerivAt (fun r => hopfLinear a b (γ r)) (↑l * Complex.I * hopfLinear a b (γ s)) s)
    (f : HasDerivAt (fun r => hopfLinear c d (γ r)) (↑l * Complex.I * hopfLinear c d (γ s)) s) :
    deriv γ s = (l * lossDen (γ s) / 2) • hopfUnit (γ s) := by
  obtain ⟨p,q,_⟩ := unitary_null_values mix spot
  obtain ⟨u,v,a,b,n⟩ := unitary_metric mix h
  rw [a.unique e,b.unique f,phase_norm_half p,phase_norm_half q,hopf_scale] at n
  refine vertical_of_length time ?_ ?_
  · rw [unitary_phase_projection mix spot h e f]
    ring
  change pathSpeed γ s ^ 2 = _
  have r := lossDen_pos (γ s)
  field_simp at n
  linarith

private theorem phase_difference {f : Spacetime → ℂ} {z w : ℂ}
    (d : Differentiable ℝ f)
    (h : DifferentiableAt ℝ γ s) (p : DifferentiableAt ℝ δ s) (j : γ s = δ s)
    (e : HasDerivAt (fun t => f (γ t)) z s)
    (y : HasDerivAt (fun t => f (δ t)) w s) :
    HasDerivAt (fun t => f (γ t - δ t + δ s)) (z - w) s := by
  have a := e.unique ((d _).hasFDerivAt.comp_hasDerivAt s h.hasDerivAt)
  have b := y.unique ((d _).hasFDerivAt.comp_hasDerivAt s p.hasDerivAt)
  have c := (d _).hasFDerivAt.comp_hasDerivAt s
    ((h.hasDerivAt.sub p.hasDerivAt).add_const (δ s))
  simp only [Pi.sub_apply,sub_add_cancel,map_sub] at c
  rw [j] at a c
  rw [a,b]
  exact c

theorem spot_time_deriv {ψ : Spacetime → Fin 4 → ℂ}
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    γ s 0 = s ∧ deriv γ s 0 = 1 := by
  have a := (hasDerivAt_pi.mp h.hasDerivAt 0).sub (hasDerivAt_id' s)
  obtain ⟨b,c⟩ := frequent_constant_deriv a (spots.mono fun _ w => sub_eq_zero.mpr w.1)
  exact ⟨sub_eq_zero.mp b,sub_eq_zero.mp c⟩

theorem unitary_tangent_difference (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt (hopfMix m a b c d) (γ r))
    (p : DifferentiableAt ℝ δ s) (other : ∃ᶠ r in 𝓝[≠] s, δ r 0 = r ∧
      NullAt (hopfMix m a b c d) (δ r)) (j : γ s = δ s) :
    ∃ k : ℝ, deriv γ s = deriv δ s + k • hopfUnit (γ s) := by
  obtain ⟨n,l,f,g,_⟩ := unitary_spot_motion mix h spots
  obtain ⟨_,k,u,v,_⟩ := unitary_spot_motion mix p other
  let θ := fun t => γ t - δ t + δ s
  have hd : HasDerivAt θ (deriv γ s - deriv δ s) s :=
    (h.hasDerivAt.sub p.hasDerivAt).add_const _
  have a0 : θ s = γ s := sub_add_cancel _ _
  have time : deriv θ s 0 = 0 := by
    rw [hd.deriv,Pi.sub_apply,(spot_time_deriv h spots).2,(spot_time_deriv p other).2,sub_self]
  have e := phase_difference ((hopfLinear_smooth a b).differentiable (by decide)) h p j f u
  have z := phase_difference ((hopfLinear_smooth c d).differentiable (by decide)) h p j g v
  have r : deriv θ s = ((l-k) * lossDen (θ s) / 2) • hopfUnit (θ s) := by
    have atθ : NullAt (hopfMix m a b c d) (θ s) := by rw [a0]; exact n
    refine unitary_common_rate (l := l-k) mix atθ hd.differentiableAt time ?_ ?_
    · rw [a0,j]
      rw [j,← sub_mul,← sub_mul,← Complex.ofReal_sub] at e
      exact e
    rw [a0,j]
    rw [j,← sub_mul,← sub_mul,← Complex.ofReal_sub,sub_sub_sub_cancel_right] at z
    exact z
  rw [hd.deriv,a0] at r
  exact ⟨(l-k) * lossDen (γ s) / 2,by rw [← r]; abel⟩

theorem hopf_shift_projection (x y : Spacetime) (k : ℝ) :
    (∑ i : Fin 3, hopfUnit x i.succ * (y + k • hopfUnit x) i.succ) =
    (∑ i : Fin 3, hopfUnit x i.succ * y i.succ) + k := by
  have e (u v : ℝ) : u * (v + k * u) = u*v + k*u^2 := by ring
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,Finset.sum_add_distrib,
    ← Finset.mul_sum,hopfUnit_length,mul_one]

theorem unitary_tangent_line (hm : m ≠ 0) (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (spot : NullAt (hopfMix m a b c d) x) :
    ∃ w : Spacetime, w 0 = 1 ∧ (∑ i : Fin 3, hopfUnit x i.succ * w i.succ) = 0 ∧
      radius3 (fun i => w i.succ) ^ 2 = (m * lossDen x / 2) ^ 2 ∧
      (∀ γ : ℝ → Spacetime, γ (x 0) = x → DifferentiableAt ℝ γ (x 0) →
        (∃ᶠ r in 𝓝[≠] (x 0), γ r 0 = r ∧ NullAt (hopfMix m a b c d) (γ r)) →
        ∃ k : ℝ, deriv γ (x 0) = w + k • hopfUnit x) ∧
      ∀ k : ℝ, ∃ γ, RepeatingTrack m (hopfMix m a b c d) γ ∧ γ (x 0) = x ∧
        deriv γ (x 0) = w + k • hopfUnit x := by
  obtain ⟨δ,p,j,b0,v⟩ := unitary_launch hm mix spot 0
  have diff := p.track.1 (x 0)
  have n : ∃ᶠ r in 𝓝[≠] (x 0), δ r 0 = r ∧ NullAt (hopfMix m a b c d) (δ r) :=
    (Eventually.of_forall p.track.2).frequently
  have all (γ : ℝ → Spacetime) (y : γ (x 0) = x) (h : DifferentiableAt ℝ γ (x 0))
      (a : ∃ᶠ r in 𝓝[≠] (x 0), γ r 0 = r ∧ NullAt (hopfMix m a b c d) (γ r)) :
      ∃ k : ℝ, deriv γ (x 0) = deriv δ (x 0) + k • hopfUnit x := by
    simpa only [y] using unitary_tangent_difference mix h a diff n (y.trans j.symm)
  refine ⟨deriv δ (x 0),(spot_time_deriv diff n).2,b0,?_,all,fun k => ?_⟩
  · simpa only [pathSpeed,zero_pow (by decide : 2 ≠ 0),add_zero] using v
  obtain ⟨γ,q,z,o,_⟩ := unitary_launch hm mix spot k
  obtain ⟨l,a⟩ := all γ z (q.track.1 _) (Eventually.of_forall q.track.2).frequently
  rw [a,hopf_shift_projection,b0,zero_add] at o
  exact ⟨γ,q,z,o ▸ a⟩

end Zitter.SelfField
