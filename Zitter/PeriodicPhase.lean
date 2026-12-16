/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TrackEnergy

/-!
# A periodic phase with a prescribed initial angular rate

A small sinusoidal phase excursion need not have small slope
at launch. A second sine keeps the phase in a chosen arc for
the whole period, even for large initial rates. This will keep a
pair of complex coordinates away from the missing chart point.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ δ : ℝ → Spacetime} {m s t l k : ℝ} {x : Spacetime}
variable {a b c d u v z ε : ℂ} {U W : ℝ → ℂ}

private theorem bounded_periodic_phase (hm : m ≠ 0) (s l : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f univ ∧ Function.Periodic f (π / m) ∧
      f s = 0 ∧ HasDerivAt f l s ∧ ∀ t, |f t| < e := by
  let w := l / (m * e)
  let f := fun r => e / 2 * sin (w * sin (2 * m * (r - s)))
  refine ⟨f,fun r _ => ?_,fun r => ?_,by simp [f],?_,fun r => ?_⟩
  · have a : AnalyticAt ℝ (fun t => 2 * m * (t - s)) r :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    exact analyticAt_const.mul (analyticAt_sin.comp
      (analyticAt_const.mul (analyticAt_sin.comp a)))
  · have a : 2 * m * (r + π / m - s) = 2 * m * (r - s) + 2 * π := by field_simp; ring
    simp only [f,a,sin_add_two_pi]
  · have k := ((((((hasDerivAt_id' s).sub_const s).const_mul (2 * m)).sin).const_mul w).sin
      |>.const_mul (e / 2))
    convert k using 1
    simp only [w,sub_self,mul_zero,sin_zero,cos_zero,one_mul,mul_one]
    field_simp
  unfold f
  rw [abs_mul,abs_of_pos (by positivity : 0 < e / 2)]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans_lt (by linarith)

theorem phase_avoiding_point (hm : m ≠ 0) (s l : ℝ) (h : u ≠ z) :
    ∃ U : ℝ → ℂ, AnalyticOnNhd ℝ U univ ∧ Function.Periodic U (π / m) ∧
      U s = u ∧ HasDerivAt U (↑l * Complex.I * u) s ∧
      ∀ t, ‖U t‖ = ‖u‖ ∧ U t ≠ z := by
  have k : ContinuousAt (fun r => helixPhase 1 r * u) 0 :=
    (helixPhase_deriv 1 0).continuousAt.mul continuousAt_const
  obtain ⟨e,he,p⟩ := Metric.eventually_nhds_iff.mp
    (k.eventually_ne (show helixPhase 1 0 * u ≠ z by rw [helixPhase_zero,one_mul]; exact h))
  obtain ⟨f,a,b,c,d,r⟩ := bounded_periodic_phase hm s l he
  refine ⟨fun t => helixPhase 1 (f t) * u,fun t ht =>
    (((helixPhase_analytic 1) _ (mem_univ _)).comp (a t ht)).mul analyticAt_const,
    fun t => by dsimp only; rw [b t],by dsimp only; rw [c,helixPhase_zero,one_mul],?_,fun t => ?_⟩
  · have g := ((helixPhase_deriv 1 (f s)).scomp s d).mul_const u
    simp only [c,helixPhase_zero,Complex.ofReal_one,Complex.real_smul,one_mul,mul_one] at g
    exact g
  exact ⟨by rw [norm_mul,helixPhase_norm,one_mul],p (by rw [Real.dist_eq,sub_zero]; exact r t)⟩

private theorem twist_phase (e : ε = 1 ∨ ε = -1) (a : AnalyticOnNhd ℝ U univ)
    (p : Function.Periodic U (π / m))
    (f : HasDerivAt U (↑l * Complex.I * U s) s)
    (q : Function.Periodic (helixPhase k) (π / m)) :
    let W := fun t => ε * U t * helixPhase k t
    AnalyticOnNhd ℝ W univ ∧ Function.Periodic W (π / m) ∧
    HasDerivAt W (↑(l + k) * Complex.I * W s) s ∧ ∀ t, ‖W t‖ = ‖U t‖ := by
  intro W
  refine ⟨fun t ht => (analyticAt_const.mul (a t ht)).mul (helixPhase_analytic _ _ ht),
    fun t => by unfold W; rw [p t,q t],?_,fun t => ?_⟩
  · convert (f.const_mul ε).mul (helixPhase_deriv k s) using 1
    rw [Complex.ofReal_add]
    unfold W
    ring
  rcases e with rfl|rfl <;> simp [W,helixPhase_norm]

theorem phase_pair_avoiding_pole (hm : m ≠ 0) (l : ℝ)
    (e : ε = 1 ∨ ε = -1) (lock : v * helixPhase (2 * m) s = ε * u)
    (pole : u ≠ -b ∨ v ≠ -d) :
    ∃ U W : ℝ → ℂ, AnalyticOnNhd ℝ U univ ∧ AnalyticOnNhd ℝ W univ ∧
      Function.Periodic U (π / m) ∧ Function.Periodic W (π / m) ∧
      U s = u ∧ W s = v ∧ HasDerivAt U (↑l * Complex.I * u) s ∧
      HasDerivAt W (↑(l - 2 * m) * Complex.I * v) s ∧
      ∀ t, ‖U t‖ = ‖u‖ ∧ ‖W t‖ = ‖v‖ ∧
        W t * helixPhase (2 * m) t = ε * U t ∧ (U t ≠ -b ∨ W t ≠ -d) := by
  have p : Function.Periodic (helixPhase (2 * m)) (π / m) := by
    rw [show π / m = 2 * π / (2 * m) by field_simp]
    exact helixPhase_period (mul_ne_zero two_ne_zero hm)
  have hv : ‖v‖ = ‖u‖ := by
    have k := congrArg norm lock
    rcases e with rfl|rfl <;> simpa [norm_mul,helixPhase_norm] using k
  have inv (z : ℂ) : ε * (ε * z) = z := by rcases e with rfl|rfl <;> simp
  rcases pole with h|h
  · obtain ⟨U,a,j,r,f,n⟩ := phase_avoiding_point hm s l h
    have q : Function.Periodic (helixPhase (-(2 * m))) (π / m) := by
      intro t
      rw [helixPhase_neg,helixPhase_neg,p t]
    obtain ⟨y,w,g,o⟩ := twist_phase e a j (r.symm ▸ f : HasDerivAt U (↑l * Complex.I * U s) s) q
    let W := fun t => ε * U t * helixPhase (-(2 * m)) t
    have k t : W t * helixPhase (2 * m) t = ε * U t := by
      unfold W
      rw [helixPhase_neg,mul_assoc,inv_mul_cancel₀ (helixPhase_ne _ _),mul_one]
    have t0 : W s = v := mul_right_cancel₀ (helixPhase_ne _ _) (by rw [k,r,lock])
    refine ⟨U,W,a,y,j,w,r,t0,f,?_,fun t =>
      ⟨(n t).1, (o t).trans ((n t).1.trans hv.symm),k t,.inl (n t).2⟩⟩
    rw [← t0,sub_eq_add_neg]
    exact g
  obtain ⟨W,a,j,r,f,n⟩ := phase_avoiding_point hm s (l - 2 * m) h
  obtain ⟨y,w,g,o⟩ := twist_phase e a j
    (r.symm ▸ f : HasDerivAt W (↑(l - 2 * m) * Complex.I * W s) s) p
  let U := fun t => ε * W t * helixPhase (2 * m) t
  have k t : U t = ε * (W t * helixPhase (2 * m) t) := mul_assoc _ _ _
  have t0 : U s = u := by rw [k,r,lock,inv]
  refine ⟨U,W,y,a,w,j,t0,r,?_,f,fun t =>
    ⟨(o t).trans ((n t).1.trans hv), (n t).1, by rw [k,inv],.inr (n t).2⟩⟩
  rw [sub_add_cancel] at g
  rw [← t0]
  exact g

end Zitter.SelfField
