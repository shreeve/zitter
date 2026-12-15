/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SlidingTrack

/-!
# The speed in the two complex coordinates

Stereographic projection rescales the spatial speed by 2/R.
Every unitary pair of linear forms has the same metric.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m s : ℝ} {x : Spacetime}
variable {a b c d u v z : ℂ} {U W : ℝ → ℂ}

theorem hopf_scale (x : Spacetime) : 1 + (hopfV x).re = 2 / lossDen x := by
  have p := lossDen_pos x
  change 1 + (2-lossDen x)/lossDen x = _
  field_simp
  ring

private theorem mk_deriv {f g : ℝ → ℝ} {a b : ℝ} (h : HasDerivAt f a s)
    (k : HasDerivAt g b s) :
    HasDerivAt (fun r => (⟨f r,g r⟩ : ℂ)) ⟨a,b⟩ s := by
  simp only [Complex.mk_eq_add_mul_I]
  exact h.ofReal_comp.add (k.ofReal_comp.mul_const Complex.I)

private theorem denominator_deriv {w : Spacetime} (h : HasDerivAt γ w s) :
    HasDerivAt (fun t => lossDen (γ t))
      (2*(γ s 1*w 1 + γ s 2*w 2 + γ s 3*w 3)) s := by
  have d := hasDerivAt_pi.mp h
  convert ((((d 1).pow 2).add ((d 2).pow 2)).add ((d 3).pow 2)).const_add 1 using 1
  · rfl
  norm_num
  ring

private theorem metric_algebra (x y z a b c R T : ℝ) (hr : 0 < R)
    (e : R = 1 + (x ^ 2 + y ^ 2 + z ^ 2)) (k : T = 2 * (x * a + y * b + z * c)) :
    ((2*a*R - 2*x*T) / R^2)^2 + ((2*b*R - 2*y*T) / R^2)^2 +
      (((-T*R - (2-R)*T) / R^2)^2 + ((2*c*R - 2*z*T) / R^2)^2) =
      (2/R)^2 * (a^2+b^2+c^2) := by
  field_simp
  linear_combination -4*T^2*e + 4*T*R*k

theorem hopf_metric (h : DifferentiableAt ℝ γ s) :
    ∃ u v : ℂ, HasDerivAt (fun r => hopfU (γ r)) u s ∧
      HasDerivAt (fun r => hopfV (γ r)) v s ∧
      ‖u‖ ^ 2 + ‖v‖ ^ 2 = (1 + (hopfV (γ s)).re) ^ 2 * pathSpeed γ s ^ 2 := by
  have p := (lossDen_pos (γ s)).ne'
  have e := denominator_deriv h.hasDerivAt
  have d := hasDerivAt_pi.mp h.hasDerivAt
  have k i := ((d i).const_mul (2:ℝ)).div e p
  refine ⟨_,_,mk_deriv (k 1) (k 2),mk_deriv ((e.const_sub 2).div e p) (k 3),?_⟩
  rw [hopf_scale,pathSpeed,radius3_sq,Fin.sum_univ_three]
  simp only [Fin.reduceSucc, Complex.sq_norm,Complex.normSq_apply,← sq]
  exact metric_algebra _ _ _ _ _ _ _ _ (lossDen_pos (γ s)) rfl rfl

theorem unitary_metric (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : DifferentiableAt ℝ γ s) :
    ∃ u v : ℂ, HasDerivAt (fun r => hopfLinear a b (γ r)) u s ∧
      HasDerivAt (fun r => hopfLinear c d (γ r)) v s ∧
      ‖u‖ ^ 2 + ‖v‖ ^ 2 = (1 + (hopfV (γ s)).re) ^ 2 * pathSpeed γ s ^ 2 := by
  obtain ⟨u,v,f,g,e⟩ := hopf_metric h
  exact ⟨_,_,(f.const_mul a).add (g.const_mul b),(f.const_mul c).add (g.const_mul d),
    (unitary_preserves_pair mix u v).trans e⟩

/-!
## The two phases along an arbitrary path of null readings

For a unitary mixing, both linear forms have constant magnitude
on this path. Their relative phase advances at precisely the
mass frequency. The sign cannot change by continuity.
-/

theorem unitary_null_values (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : NullAt (hopfMix m a b c d) x) :
    ‖hopfLinear a b x‖ ^ 2 = 1/2 ∧ ‖hopfLinear c d x‖ ^ 2 = 1/2 ∧
    (massTurn (hopfLinear c d x) m (x 0) = hopfLinear a b x ∨
      massTurn (hopfLinear c d x) m (x 0) = -hopfLinear a b x) := by
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  rw [NullAt,hopfMix_apply] at h
  have e := ((lossWave_NullAt m (hopfLinear a b x / π) (hopfLinear c d x / π) x).mp h).2
  simp only [massTurn,div_mul_eq_mul_div,← neg_div,div_left_inj₀ p] at e
  have k := (unitary_preserves_pair mix (hopfU x) (hopfV x)).trans (hopf_coordinates x)
  change ‖hopfLinear a b x‖ ^ 2 + ‖hopfLinear c d x‖ ^ 2 = 1 at k
  have y : ‖hopfLinear c d x‖ = ‖hopfLinear a b x‖ := by
    rw [← massTurn_norm _ m (x 0)]
    rcases e with w|w
    · exact congrArg norm w
    exact (congrArg norm w).trans (norm_neg _)
  rw [y] at k
  exact ⟨by linarith,by rw [y];linarith,e⟩

private theorem continuous_sign {f : ℝ → ℂ} (c : Continuous f)
    (h : ∀ s, f s = 1 ∨ f s = -1) : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ s, f s = e := by
  have k : Set.range f ⊆ {1,-1} := by
    rintro _ ⟨s,rfl⟩
    simpa using h s
  refine ⟨f 0,h 0,fun s => ?_⟩
  by_contra e
  exact (isPreconnected_range c).infinite_of_nontrivial ⟨_,⟨s,rfl⟩,_,⟨0,rfl⟩,e⟩
    ((Set.toFinite {1,-1}).subset k)

theorem unitary_track_sign (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ s,
      massTurn (hopfLinear c d (γ s)) m s = ε * hopfLinear a b (γ s) := by
  have h s := unitary_null_values mix (path.2 s).2
  have p (s) : hopfLinear a b (γ s) ≠ 0 := by
    intro e
    have w := (h s).1
    rw [e,norm_zero] at w
    norm_num at w
  let f := fun s => massTurn (hopfLinear c d (γ s)) m s / hopfLinear a b (γ s)
  have e : Continuous f := by
    have u : Continuous (fun s => hopfLinear a b (γ s)) :=
      (hopfLinear_smooth a b).continuous.comp path.1.continuous
    have v : Continuous (fun s => hopfLinear c d (γ s)) :=
      (hopfLinear_smooth c d).continuous.comp path.1.continuous
    have r : Continuous (fun s : ℝ => Complex.exp (↑(2*m*s) * Complex.I)) := by fun_prop
    exact (v.mul r).div u p
  have w (s) : f s = 1 ∨ f s = -1 := by
    have k := (h s).2.2
    rw [(path.2 s).1] at k
    simpa only [f,div_eq_iff (p s),one_mul,neg_one_mul] using k
  obtain ⟨ε,k,d⟩ := continuous_sign e w
  exact ⟨ε,k,fun s => (div_eq_iff (p s)).mp (d s)⟩

/-!
## Exact angular speeds on a null track

The two phases differ in rate by twice the mass. Their
squared rates give the full speed in the stereographic chart,
including any sliding along the fibres.
-/

theorem half_norm_phase (e : ∀ t, ‖U t‖ ^ 2 = 1 / 2) (h : HasDerivAt U u s) :
    ∃ l : ℝ, u = ↑l * Complex.I * U s := by
  have w := h.norm_sq
  simp only [e,Complex.inner,← Complex.star_def] at w
  have y : (u * star (U s)).re = 0 := by
    linarith [w.unique (hasDerivAt_const s (1 / 2:ℝ))]
  have a := Complex.re_add_im (u * star (U s))
  rw [y,Complex.ofReal_zero,zero_add] at a
  have p := complex_sq_eq (U s)
  rw [e] at p
  refine ⟨2*(u * star (U s)).im,?_⟩
  push_cast at p ⊢
  linear_combination 2*u*p - 2*U s*a

private theorem second_phase {l : ℝ} (h : HasDerivAt U (↑l * Complex.I * U s) s)
    (k : HasDerivAt W v s) (phase : ∀ t, massTurn (W t) m t = z * U t) :
    v = ↑(l-2*m) * Complex.I * W s := by
  have e (t) : W t * massTurn 1 m t = z * U t := by
    simpa only [massTurn,one_mul] using phase t
  have b := k.mul (massTurn_diff 1 m s)
  change HasDerivAt (fun t => W t * massTurn 1 m t) _ s at b
  simp only [e] at b
  have d := b.unique (h.const_mul z)
  apply mul_right_cancel₀ (show massTurn 1 m s ≠ 0 by
    rw [massTurn,one_mul]; exact Complex.exp_ne_zero _)
  rw [Complex.ofReal_sub]
  linear_combination d - (↑l * Complex.I) * e s

private theorem phase_norm {l : ℝ} (h : ‖z‖ ^ 2 = 1 / 2) :
    ‖↑l * Complex.I * z‖ ^ 2 = l^2/2 := by
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,mul_pow,h,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_one_div]

theorem unitary_track_motion (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) (s : ℝ) :
    ∃ l : ℝ,
      HasDerivAt (fun r => hopfLinear a b (γ r))
        (↑l * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun r => hopfLinear c d (γ r))
        (↑(l-2*m) * Complex.I * hopfLinear c d (γ s)) s ∧
      l^2/2 + (l-2*m)^2/2 = (1+(hopfV (γ s)).re)^2 * pathSpeed γ s ^ 2 := by
  obtain ⟨u,v,f,g,e⟩ := unitary_metric mix (path.1 s)
  obtain ⟨ε,_,w⟩ := unitary_track_sign mix path
  have p (r) := unitary_null_values mix (path.2 r).2
  obtain ⟨l,h⟩ := half_norm_phase (fun r => (p r).1) f
  rw [h] at f e
  have d := second_phase f g w
  rw [d] at g e
  rw [phase_norm (p s).1,phase_norm (p s).2.1] at e
  exact ⟨l,f,g,e⟩

/-!
## A dipole measurement from the position of a single flash

The coordinate modulus of a flash is fixed by the axial dipole,
up to which of the two fibres the observer is following. A
continuous observer keeps the same sign on the entire path.
-/

theorem unitary_inverse_v (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (x : Spacetime) :
    hopfV x = star b * hopfLinear a b x + star d * hopfLinear c d x := by
  obtain ⟨_,p,q⟩ := unitary_columns.mp mix
  have e : star b * a + star d * c = 0 := by
    simpa only [star_add,star_mul,star_star,star_zero] using congrArg star q
  unfold hopfLinear
  linear_combination -hopfU x * e - hopfV x * p

theorem unitary_second_column (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,complex_sq_eq,complex_sq_eq,Complex.ofReal_one]
  exact (unitary_columns.mp mix).2.1

private theorem chart_square {ε : ℂ} (k : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1)
    (f : ‖u‖ ^ 2 = 1 / 2) (h : ‖v‖ ^ 2 = 1 / 2)
    (e : ε = 1 ∨ ε = -1) (p : massTurn v m s = ε * u) :
    ‖star b * u + star d * v‖ ^ 2 = 1 / 2 + (massTurn (ε * (star b * d)) m s).re := by
  let z := Complex.exp (↑(2*m*s) * Complex.I)
  change v*z = _ at p
  have l := complex_sq_eq v
  rw [h] at l
  push_cast at l
  have g : 2 * u * star v = ε * z := by
    rcases e with e|e <;> subst ε
    · linear_combination -2*star v*p - 2*z*l
    linear_combination 2*star v*p + 2*z*l
  have y : 2 * (star b * u * star (star d * v)) = massTurn (ε * (star b * d)) m s := by
    rw [star_mul,star_star]
    change _ = _ * z
    linear_combination star b * d * g
  rw [Complex.sq_norm,Complex.normSq_add,← Complex.star_def,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,← y]
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
    norm_mul,norm_star,mul_pow,f,h]
  linear_combination k / 2

theorem unitary_track_chart (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ s,
      ‖hopfV (γ s)‖ ^ 2 = 1 / 2 + (massTurn (ε * (star b * d)) m s).re := by
  obtain ⟨ε,k,w⟩ := unitary_track_sign mix path
  refine ⟨ε,k,fun s => ?_⟩
  have u := unitary_null_values mix (path.2 s).2
  rw [unitary_inverse_v mix]
  exact chart_square (unitary_second_column mix) u.1 u.2.1 k (w s)

end Zitter.SelfField
