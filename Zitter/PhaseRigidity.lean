/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MagneticScale
import Mathlib.Analysis.Calculus.Darboux

/-!
# Constant speed on a sphere fixes the two phase rates

The metric determines only the square of each rate relative
to the mean. To rule out a change of sign, apply Darboux's
theorem to a local choice of argument. The path needs only
a derivative, with no continuity assumption on its velocity.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m V R s t r ω : ℝ}
variable {a b c d u v z : ℂ} {U W : ℝ → ℂ}

private theorem midpoint_square {f : ℝ → ℝ} {I : Set ℝ}
    (k : (f '' I).OrdConnected) (h : ∀ t, (f t - m) ^ 2 = V)
    (p : s ∈ I) (q : t ∈ I) : f s = f t := by
  have a : (f s+f t)/2 ∈ f '' I := by
    rcases le_total (f s) (f t) with u|u
    · exact k.out ⟨s,p,rfl⟩ ⟨t,q,rfl⟩ ⟨by linarith,by linarith⟩
    exact k.out ⟨t,q,rfl⟩ ⟨s,p,rfl⟩ ⟨by linarith,by linarith⟩
  obtain ⟨r,_,e⟩ := a
  have w := h r
  rw [e] at w
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination 2*h s + 2*h t - 4*w

theorem phase_rate_constant {l : ℝ → ℝ} (p : ∀ s, U s ≠ 0)
    (d : ∀ t, HasDerivAt U (↑(l t) * Complex.I * U t) t)
    (e : ∀ t, (l t - m) ^ 2 = V) (s t : ℝ) : l s = l t := by
  suffices h : IsLocallyConstant l from h.apply_eq_of_preconnectedSpace s t
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let z := (U x)⁻¹
  have a : z * U x ∈ Complex.slitPlane := by
    rw [show z * U x = 1 from inv_mul_cancel₀ (p x)]
    exact Complex.one_mem_slitPlane
  have b := ((d x).const_mul z).continuousAt
  have k : {r | z * U r ∈ Complex.slitPlane} ∈ 𝓝 x :=
    b.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds a)
  obtain ⟨u,v,h,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp k
  have y (r) (hr : r ∈ Ioo u v) :
      HasDerivWithinAt (fun s => (z*U s).arg) (l r) (Ioo u v) r :=
    (argument_deriv (w hr) (d r)).hasDerivWithinAt
  exact ⟨_,isOpen_Ioo,h,fun _ r => midpoint_square
    (ordConnected_Ioo.image_hasDerivWithinAt y) e r h⟩

theorem unitary_constant_rates (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (shell : ∀ s, lossDen (γ s) = R) (speed : ∀ s, pathSpeed γ s = V) :
    ∃ l : ℝ, (l - m)^2 + m^2 = (2/R)^2 * V^2 ∧ ∀ s,
      HasDerivAt (fun t => hopfLinear a b (γ t))
        (↑l * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun t => hopfLinear c d (γ t))
        (↑(l-2*m) * Complex.I * hopfLinear c d (γ s)) s := by
  choose l p q w using unitary_track_motion mix path
  have h (s) : (l s-m)^2 = (2/R)^2 * V^2 - m^2 := by
    have e := w s
    rw [hopf_scale,shell,speed] at e
    linear_combination e
  have nz (s) : hopfLinear a b (γ s) ≠ 0 := by
    intro a
    have k := (unitary_null_values mix (path.2 s).2).1
    norm_num [a] at k
  refine ⟨l 0,by linarith [h 0],fun s => ?_⟩
  rw [phase_rate_constant nz p h 0 s]
  exact ⟨p s,q s⟩

/-!
## Two rotating terms with constant real sum

If the rates have distinct absolute values, both summands
are constant. For opposite nonzero rates, the sum can instead
be purely imaginary. These are the two possible geometries
of a constant speed track at fixed distance from the origin.
-/

theorem helixPhase_deriv (ω t : ℝ) :
    HasDerivAt (helixPhase ω) (↑ω * Complex.I * helixPhase ω t) t := by
  have d := massTurn_diff 1 (ω/2) t
  have e : massTurn 1 (ω/2) = helixPhase ω := by
    funext s
    rw [massTurn,one_mul,mul_div_cancel₀ _ two_ne_zero,helixPhase]
  rw [e,mul_div_cancel₀ _ two_ne_zero] at d
  exact d

theorem phase_evolve (d : ∀ t, HasDerivAt U (↑ω * Complex.I * U t) t) (s t : ℝ) :
    U (s+t) = U s * helixPhase ω t := by
  have a (t) : HasDerivAt (fun t => U (s+t)*helixPhase (-ω) t) 0 t := by
    convert ((d (s+t)).comp_const_add s t).mul (helixPhase_deriv (-ω) t) using 1
    push_cast
    ring
  have e := is_const_of_deriv_eq_zero (f := fun t => U (s+t)*helixPhase (-ω) t)
    (fun r => (a r).differentiableAt) (fun r => (a r).deriv) t 0
  rw [add_zero,helixPhase_zero,mul_one,helixPhase_neg,← div_eq_mul_inv] at e
  exact (div_eq_iff (helixPhase_ne _ _)).mp e

theorem phase_projection (d : ∀ t, HasDerivAt U (↑ω * Complex.I * U t) t) (s : ℝ) :
    HasDerivAt (fun t => (U t).re) (-ω * (U s).im) s ∧
    HasDerivAt (fun t => (U t).im) (ω * (U s).re) s := by
  have a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (d s)
  have b := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (d s)
  constructor
  · convert a using 1
    · rfl
    change _ = (↑ω * Complex.I * U s).re
    simp [Complex.mul_re,Complex.mul_im]
  convert b using 1
  · rfl
  change _ = (↑ω * Complex.I * U s).im
  simp [Complex.mul_re,Complex.mul_im]

private theorem fixed_phase (d : ∀ t, HasDerivAt U (↑ω * Complex.I * U t) t)
    (k : ∀ s, (U s).re = (U 0).re) :
    (∀ s, U s = U 0) ∧ (ω ≠ 0 → U 0 = 0) := by
  by_cases p : ω = 0
  · exact ⟨fun s => by simpa [helixPhase,p] using phase_evolve d 0 s,fun h => (h p).elim⟩
  have b (s) : (U s).im = 0 := by
    have w := (phase_projection d s).1
    simp only [k] at w
    exact (mul_eq_zero.mp (w.unique (hasDerivAt_const s _))).resolve_left (neg_ne_zero.mpr p)
  have a := (phase_projection d 0).2
  simp only [b] at a
  have c := (mul_eq_zero.mp (a.unique (hasDerivAt_const 0 _))).resolve_left p
  exact ⟨fun s => Complex.ext (k s) ((b s).trans (b 0).symm),fun _ => Complex.ext c (b 0)⟩

theorem phase_second (d : ∀ t, HasDerivAt U (↑ω * Complex.I * U t) t)
    (h : ∀ t, HasDerivAt W (↑r * Complex.I * W t) t)
    (fixed : ∀ t, (U t).re + (W t).re = V) (s : ℝ) :
    ω^2*(U s).re + r^2*(W s).re = 0 := by
  have k (s) : -ω*(U s).im + -r*(W s).im = 0 := by
    have e := (phase_projection d s).1.add (phase_projection h s).1
    change HasDerivAt (fun t => (U t).re + (W t).re) _ s at e
    simp only [fixed] at e
    exact e.unique (hasDerivAt_const s V)
  have e := ((phase_projection d s).2.const_mul (-ω)).add ((phase_projection h s).2.const_mul (-r))
  change HasDerivAt (fun t => -ω*(U t).im + -r*(W t).im) _ s at e
  simp only [k] at e
  linear_combination -(e.unique (hasDerivAt_const s 0))

theorem phase_split (d : ∀ t, HasDerivAt U (↑ω * Complex.I * U t) t)
    (h : ∀ t, HasDerivAt W (↑r * Complex.I * W t) t)
    (fixed : ∀ t, (U t).re + (W t).re = V) (ne : ω ≠ r) :
    (U 0 * W 0 = 0 ∧ ∀ t, U t + W t = U 0 + W 0) ∨ (ω = -r ∧ V = 0) := by
  have e := phase_second d h fixed
  by_cases p : ω = -r
  · have a : r ≠ 0 := by intro y;apply ne;rw [p,y,neg_zero]
    right
    refine ⟨p,?_⟩
    have b := e 0
    rw [p,neg_sq,← mul_add,fixed] at b
    exact (mul_eq_zero.mp b).resolve_left (pow_ne_zero _ a)
  have y : ω^2-r^2 ≠ 0 := sub_ne_zero.mpr fun w => (sq_eq_sq_iff_eq_or_eq_neg.mp w).elim ne p
  have k (t) : (U t).re = (U 0).re := by
    apply mul_left_cancel₀ y
    linear_combination e t-e 0-r^2*(fixed t-fixed 0)
  have a := fixed_phase d k
  have b := fixed_phase h (fun t => by linarith [fixed t,fixed 0,k t])
  left
  refine ⟨?_,fun t => by rw [a.1 t,b.1 t]⟩
  by_cases eq : ω = 0
  · rw [b.2 (eq ▸ Ne.symm ne),mul_zero]
  rw [a.2 eq,zero_mul]

end Zitter.SelfField
