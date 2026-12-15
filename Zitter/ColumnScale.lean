/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.InnerCircle

/-!
# Rescaling the column at fixed external potential

For this linear equation the total charge can be normalized at
one instant without changing any null event or signed speed.
This multiplication does not scale the potential and is not
a symmetry of the sourced Maxwell system.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime
variable {ψ : Spinor} {a : Pot} {q m P t g : ℝ} {x : Spacetime} {γ : ℝ → Spacetime}

theorem smul_column_dirac {ħ : ℝ} (eq : DiracMatrixA m ħ q a ψ) (k : ℝ) :
    DiracMatrixA m ħ q a (fun x => k • ψ x) := by
  intro x
  obtain ⟨D,hd,e⟩ := eq x
  refine ⟨fun i => k • D i,fun i => (hd i).const_smul k,?_⟩
  have p (i : Fin 4) : a x i • (γhat i).mulVec (k • ψ x) =
      k • a x i • (γhat i).mulVec (ψ x) := by
    rw [Matrix.mulVec_smul,smul_comm]
  simp only [p]
  simp only [Matrix.mulVec_smul,← Finset.smul_sum]
  rw [smul_comm ħ,smul_comm Complex.I,smul_comm q,← smul_sub,e,smul_comm m]

theorem smul_column_action (hψ : Differentiable ℝ ψ) (k q : ℝ) (a : Pot) (x : Spacetime) :
    spatialAction q a (fun w => k • ψ w) x = k • spatialAction q a ψ x := by
  have e (i : Fin 4) : firstD (fun w => k • ψ w) i x = k • firstD ψ i x := by
    simpa only [one_smul,mul_one] using dilate_firstD hψ k 1 x i
  have p (i : Fin 4) : kineticColumn q a (fun w => k • ψ w) i x =
      k • kineticColumn q a ψ i x := by
    simp only [kineticColumn,e,smul_sub]
    rw [smul_comm Complex.I k,smul_comm k (q * η i * a x i)]
  simp only [spatialAction,p,Matrix.mulVec_smul,← Finset.smul_sum,smul_neg]

theorem smul_column_charge (k : ℝ) (ψ : Spinor) (t : ℝ) :
    chargeAt (fun w => k • ψ w) t = k^2 * chargeAt ψ t := by
  simp only [chargeAt,current_smul,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem smul_column_dipole (k : ℝ) (ψ : Spinor) (t : ℝ) :
    (∫ y, dipoleDensity (fun w => k • ψ w) t y) = k^2 * (∫ y, dipoleDensity ψ t y) := by
  rw [← integral_const_mul]
  congr 1
  funext y
  simp only [dipoleDensity,current_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem NullAt_smul {k : ℝ} (hk : k ≠ 0) :
    NullAt (fun w => k • ψ w) x ↔ NullAt ψ x := by
  have p := sq_pos_of_ne_zero hk
  rw [NullAt,NullAt,current_smul,Pi.smul_apply,smul_eq_mul,
    mul_pos_iff_of_pos_left p,QuadraticMap.map_smul,smul_eq_mul,mul_eq_zero]
  simp [hk]

theorem chargeAt_pos (charge : chargeAt ψ t ≠ 0) : 0 < chargeAt ψ t :=
  lt_of_le_of_ne (integral_nonneg fun _ => density_nonneg _) charge.symm

/-!
## A normalized representative and the exclusion of strength three

A single constant-density shell on one time slice suffices.
The strength-three profile has a common phase condition everywhere
in space. A quarter turn already rules out a persistent flash.
-/

theorem round_rescale
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) :
    ∃ (φ : Spinor) (p : ℝ), DiracMatrixA m 1 q (hopfPotential q g) φ ∧ ContDiff ℝ 2 φ ∧
      (∀ x, spatialAction q (hopfPotential q g) φ x = 0) ∧ chargeAt φ t = 1 ∧
      (∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (φ w) 0 = p) ∧
      (∀ x, NullAt φ x ↔ NullAt ψ x) ∧ (∀ x, hopfSpeed (φ x) x = hopfSpeed (ψ x) x) ∧
      (∀ s, (∫ y, dipoleDensity φ s y) = (∫ y, dipoleDensity ψ s y) / chargeAt ψ t) := by
  have c := chargeAt_pos charge
  let k := (√(chargeAt ψ t))⁻¹
  have p : k ≠ 0 := by unfold k; positivity
  have b : k^2 = (chargeAt ψ t)⁻¹ := by unfold k;rw [inv_pow,sq_sqrt c.le]
  refine ⟨_,k^2*P,smul_column_dirac eq k,hψ.const_smul k,fun x => ?_,?_,
    fun x u v => ?_,fun _ => NullAt_smul p,fun _ => hopfSpeed_smul p _ _,fun s => ?_⟩
  · rw [smul_column_action (hψ.differentiable (by decide)),zero,smul_zero]
  · rw [smul_column_charge,b,inv_mul_cancel₀ charge]
  · rw [current_smul,Pi.smul_apply,smul_eq_mul,shell x u v]
  rw [smul_column_dipole,b,div_eq_inv_mul]

theorem lossWave_isolated {s : ℝ} (hm : m ≠ 0) (a b : ℂ) (γ : ℝ → Spacetime) :
    ¬∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt (lossWave m a b) (γ r) := by
  intro p
  have e : ∃ᶠ r in 𝓝[≠] s, a ≠ 0 ∧ (massTurn b m r = a ∨ massTurn b m r = -a) :=
    p.mono fun r y => by simpa only [lossWave_NullAt,y.1] using y.2
  have k := e.exists.choose_spec.1
  have h (z : ℂ) (w : ∃ᶠ r in 𝓝[≠] s, massTurn b m r = z) : z = 0 := by
    obtain ⟨u,d⟩ := frequent_constant_deriv (massTurn_diff b m s) w
    rw [u] at d
    exact (mul_eq_zero.mp d).resolve_left
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hm)) Complex.I_ne_zero)
  rcases frequently_or_distrib.mp (e.mono fun _ y => y.2) with r|r
  · exact k (h _ r)
  exact neg_ne_zero.mpr k (h _ r)

theorem lossWave_no_track (hm : m ≠ 0) (a b : ℂ) (γ : ℝ → Spacetime) :
    ¬NullTrack (lossWave m a b) γ :=
  fun p => lossWave_isolated (s := 0) hm a b γ (Eventually.of_forall p.2).frequently

theorem three_null_events (hg : |g| = 3)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) :
    ∃ a b : ℂ, ∀ x, NullAt (lossWave m a b) x ↔ NullAt ψ x := by
  have hq := (hopf_amplitude hψ (fun _ => zero _) charge).1
  rcases le_total 0 g with p|p
  · rw [abs_of_nonneg p] at hg
    rw [hg] at eq zero
    obtain ⟨a,b,rfl⟩ := hopf_three_shape hq eq hψ zero charge
    exact ⟨a,b,fun _ => Iff.rfl⟩
  rw [abs_of_nonpos p] at hg
  obtain ⟨e,z⟩ := hopf_flip_full eq hψ zero
  rw [hg] at e z
  obtain ⟨a,b,u⟩ := hopf_three_shape (neg_ne_zero.mpr hq) e (flip_smooth hψ) z
    ((flip_charge ψ t).trans_ne charge)
  exact ⟨a,b,fun x => by rw [← u, NullAt_flip]⟩

theorem spots_not_three {s : ℝ} (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) : |g| ≠ 3 := by
  intro h
  obtain ⟨a,b,l⟩ := three_null_events h eq hψ zero charge
  exact lossWave_isolated hm a b γ (spots.mono fun _ k => ⟨k.1,(l _).mpr k.2⟩)

theorem track_not_three (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : NullTrack ψ γ) : |g| ≠ 3 :=
  spots_not_three hm eq hψ zero charge (s := 0) (Eventually.of_forall path.2).frequently

theorem round_shell_strength
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
(shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) :
    q ≠ 0 ∧ (|g| = 3 ∨ |g| = 5) := by
  have w (y) := zero (slice t y)
  obtain ⟨hq,k,b⟩ := hopf_amplitude hψ w charge
  have hg : g ≠ 0 := abs_pos.mp (by rw [b]; positivity)
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  have r := (radial_shell_iff hq hg hψ w i).mpr ⟨P,shell⟩
  exact ⟨hq,(hopf_round_amplitude hψ w charge r).2⟩

theorem round_track_strength (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ) :
    q ≠ 0 ∧ |g| = 5 := by
  obtain ⟨hq,e⟩ := round_shell_strength hψ zero charge shell
  exact ⟨hq,e.resolve_left (track_not_three hm eq hψ zero charge path)⟩

end Zitter.SelfField
