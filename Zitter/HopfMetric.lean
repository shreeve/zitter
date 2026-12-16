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

/-!
## The component along the Hopf fibre

The imaginary part of the Hermitian product measures the
component of velocity along the local unit field. The chart
contributes precisely the length scale in the metric above.
-/

private theorem vertical_algebra (x y z a b c R T : ℝ) (hr : 0 < R)
    (e : R = 1 + (x ^ 2 + y ^ 2 + z ^ 2)) (k : T = 2 * (x * a + y * b + z * c)) :
    ((2*a*R - 2*x*T)/R^2 * (-(2*y/R)) + (2*b*R - 2*y*T)/R^2 * (2*x/R)) +
      ((-T*R - (2-R)*T)/R^2 * (-(2*z/R)) + (2*c*R - 2*z*T)/R^2 * ((2-R)/R)) =
      2/R * (R⁻¹*(2*x*z-2*y)*a + R⁻¹*(2*y*z+2*x)*b + R⁻¹*(1-x^2-y^2+z^2)*c) := by
  field_simp
  rw [k,e]
  ring

theorem hopf_vertical_rate
    (d : DifferentiableAt ℝ γ s)
    (p : HasDerivAt (fun r => hopfU (γ r)) u s)
    (q : HasDerivAt (fun r => hopfV (γ r)) v s) :
    (u * star (hopfU (γ s)) + v * star (hopfV (γ s))).im =
      2 / lossDen (γ s) *
        (∑ i : Fin 3, hopfUnit (γ s) i.succ * deriv γ s i.succ) := by
  have h := (lossDen_pos (γ s)).ne'
  have e := denominator_deriv d.hasDerivAt
  have a := hasDerivAt_pi.mp d.hasDerivAt
  have k i := ((a i).const_mul (2:ℝ)).div e h
  rw [p.unique (mk_deriv (k 1) (k 2)),q.unique (mk_deriv ((e.const_sub 2).div e h) (k 3)),
    Fin.sum_univ_three]
  simp only [Complex.add_im,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    hopfU,hopfV]
  exact vertical_algebra _ _ _ _ _ _ _ _ (lossDen_pos (γ s)) rfl rfl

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

theorem unitary_null_iff (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m : ℝ) (x : Spacetime) :
    NullAt (hopfMix m a b c d) x ↔
      massTurn (hopfLinear c d x) m (x 0) = hopfLinear a b x ∨
      massTurn (hopfLinear c d x) m (x 0) = -hopfLinear a b x := by
  have p := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [NullAt,unitary_density mix,and_iff_right (lossClock_density_pos m x),
    hopfMix_apply,lossWave_null_iff]
  simp only [massTurn,div_mul_eq_mul_div,← neg_div,div_left_inj₀ p]

theorem unitary_null_values (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : NullAt (hopfMix m a b c d) x) :
    ‖hopfLinear a b x‖ ^ 2 = 1/2 ∧ ‖hopfLinear c d x‖ ^ 2 = 1/2 ∧
    (massTurn (hopfLinear c d x) m (x 0) = hopfLinear a b x ∨
      massTurn (hopfLinear c d x) m (x 0) = -hopfLinear a b x) := by
  have e := (unitary_null_iff mix m x).mp h
  have k := (unitary_preserves_pair mix (hopfU x) (hopfV x)).trans (hopf_coordinates x)
  change ‖hopfLinear a b x‖ ^ 2 + ‖hopfLinear c d x‖ ^ 2 = 1 at k
  have y : ‖hopfLinear c d x‖ = ‖hopfLinear a b x‖ := by
    rw [← massTurn_norm _ m (x 0)]
    rcases e with w|w
    · exact congrArg norm w
    exact (congrArg norm w).trans (norm_neg _)
  rw [y] at k
  exact ⟨by linarith,by rw [y];linarith,e⟩

theorem continuous_unit_sign {f : ℝ → ℂ} (c : Continuous f)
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
  obtain ⟨ε,k,d⟩ := continuous_unit_sign e w
  exact ⟨ε,k,fun s => (div_eq_iff (p s)).mp (d s)⟩

/-!
## Exact angular speeds on a null track

The two phases differ in rate by twice the mass. Their
squared rates give the full speed in the stereographic chart,
including any sliding along the fibres.
-/

theorem frequent_constant_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {w y : E} (d : HasDerivAt f w s)
    (e : ∃ᶠ t in 𝓝[≠] s, f t = y) : f s = y ∧ w = 0 := by
  have h : f s = y := by
    by_contra p
    exact e ((d.continuousAt.eventually_ne p).filter_mono nhdsWithin_le_nhds)
  refine ⟨h,?_⟩
  by_contra p
  rw [← h] at e
  exact e (d.eventually_ne p)

private theorem half_norm_frequent (h : HasDerivAt U u s)
    (e : ∃ᶠ t in 𝓝[≠] s, ‖U t‖ ^ 2 = 1 / 2) :
    ‖U s‖ ^ 2 = 1/2 ∧ ∃ l : ℝ, u = ↑l * Complex.I * U s := by
  obtain ⟨r,w⟩ := frequent_constant_deriv h.norm_sq e
  simp only [Complex.inner,← Complex.star_def] at w
  have y : (u * star (U s)).re = 0 := by linarith
  have a := Complex.re_add_im (u * star (U s))
  rw [y,Complex.ofReal_zero,zero_add] at a
  have p := complex_sq_eq (U s)
  change ‖U s‖ ^ 2 = 1/2 at r
  rw [r] at p
  refine ⟨r,2*(u * star (U s)).im,?_⟩
  push_cast at p ⊢
  linear_combination 2*u*p - 2*U s*a

theorem half_norm_phase (e : ∀ t, ‖U t‖ ^ 2 = 1 / 2) (h : HasDerivAt U u s) :
    ∃ l : ℝ, u = ↑l * Complex.I * U s :=
  (half_norm_frequent h (Eventually.of_forall e).frequently).2

private theorem second_phase {l : ℝ} (h : HasDerivAt U (↑l * Complex.I * U s) s)
    (k : HasDerivAt W v s) (phase : ∃ᶠ t in 𝓝[≠] s, massTurn (W t) m t = z * U t) :
    massTurn (W s) m s = z * U s ∧ v = ↑(l-2*m) * Complex.I * W s := by
  have b := (k.mul (massTurn_diff 1 m s)).sub (h.const_mul z)
  have e : ∃ᶠ t in 𝓝[≠] s, W t * massTurn 1 m t - z * U t = 0 :=
    phase.mono fun r p => sub_eq_zero.mpr (by simpa only [massTurn,one_mul] using p)
  obtain ⟨r,d⟩ := frequent_constant_deriv b e
  change W s * massTurn 1 m s - z * U s = 0 at r
  refine ⟨by simpa only [massTurn,one_mul] using sub_eq_zero.mp r,?_⟩
  apply mul_right_cancel₀ (show massTurn 1 m s ≠ 0 by
    rw [massTurn,one_mul]; exact Complex.exp_ne_zero _)
  rw [Complex.ofReal_sub]
  linear_combination d - (↑l * Complex.I) * r

theorem phase_norm_half {l : ℝ} (h : ‖z‖ ^ 2 = 1 / 2) :
    ‖↑l * Complex.I * z‖ ^ 2 = l^2/2 := by
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,mul_pow,h,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_one_div]

theorem unitary_spot_motion (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt (hopfMix m a b c d) (γ r)) :
    NullAt (hopfMix m a b c d) (γ s) ∧
    ∃ l : ℝ,
      HasDerivAt (fun r => hopfLinear a b (γ r))
        (↑l * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun r => hopfLinear c d (γ r))
        (↑(l-2*m) * Complex.I * hopfLinear c d (γ s)) s ∧
      l^2/2 + (l-2*m)^2/2 = (1+(hopfV (γ s)).re)^2 * pathSpeed γ s ^ 2 := by
  obtain ⟨u,v,f,g,e⟩ := unitary_metric mix h
  have p := spots.mono fun r k => unitary_null_values mix k.2
  obtain ⟨r,l,y⟩ := half_norm_frequent f (p.mono fun _ k => k.1)
  have w := (half_norm_frequent g (p.mono fun _ k => k.2.1)).1
  have k : ∃ᶠ r in 𝓝[≠] s,
      massTurn (hopfLinear c d (γ r)) m r = hopfLinear a b (γ r) ∨
      massTurn (hopfLinear c d (γ r)) m r = -hopfLinear a b (γ r) := by
    refine spots.mono fun r a => ?_
    simpa only [a.1] using (unitary_null_values mix a.2).2.2
  have time : γ s 0 = s := by
    have a := (hasDerivAt_pi.mp h.hasDerivAt 0).sub (hasDerivAt_id' s)
    exact sub_eq_zero.mp (frequent_constant_deriv a
      (spots.mono fun _ b => sub_eq_zero.mpr b.1)).1
  rw [y] at f e
  rw [unitary_null_iff mix,time]
  rcases frequently_or_distrib.mp k with b|b
  · obtain ⟨t,d⟩ := second_phase (z := 1) f g (b.mono fun _ k => k.trans (one_mul _).symm)
    rw [one_mul] at t
    rw [d] at g e
    rw [phase_norm_half r,phase_norm_half w] at e
    exact ⟨.inl t,l,f,g,e⟩
  obtain ⟨t,d⟩ := second_phase (z := -1) f g (b.mono fun _ k => k.trans (neg_one_mul _).symm)
  rw [neg_one_mul] at t
  rw [d] at g e
  rw [phase_norm_half r,phase_norm_half w] at e
  exact ⟨.inr t,l,f,g,e⟩

theorem unitary_track_motion (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) (s : ℝ) :
    ∃ l : ℝ,
      HasDerivAt (fun r => hopfLinear a b (γ r))
        (↑l * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun r => hopfLinear c d (γ r))
        (↑(l-2*m) * Complex.I * hopfLinear c d (γ s)) s ∧
      l^2/2 + (l-2*m)^2/2 = (1+(hopfV (γ s)).re)^2 * pathSpeed γ s ^ 2 := by
  exact (unitary_spot_motion mix (path.1 s) (Eventually.of_forall path.2).frequently).2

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
