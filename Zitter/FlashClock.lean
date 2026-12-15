/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfMetric

/-!
# Inferring an instantaneous velocity field from a single flash

At strength five with the normalized round profile, a measurement
of direction at one lightlike event determines the signed speed
at every other point of space on that time slice. Without the
direction, it determines the speeds up to simultaneous reversal.
The error away from a flash is an exact Euclidean distance.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
open scoped RealInnerProductSpace
variable {ψ : Spinor} {m q g P t : ℝ} {x : Spacetime} {γ : ℝ → Spacetime}

theorem round_velocity_point (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) (x : Spacetime) :
    hopfSpeed (ψ x) x = ⟪speedTriple ψ (x 0),hopfBloch x⟫ := by
  have h := (round_readings hg eq hψ zero charge shell (x 0) 0).2.2.2 (fun i => x i.succ)
  rwa [slice_space] at h

theorem round_triple_unit (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) (r : ℝ) :
    ‖speedTriple ψ r‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,speedTriple_inner,
    (round_readings hg eq hψ zero charge shell r r).1,sub_self,mul_zero,cos_zero]

theorem round_flash_distance (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (x : Spacetime) (σ : ℝ) :
    ‖speedTriple ψ (x 0) - σ • hopfBloch x‖ ^ 2 =
      1 + σ^2 - 2*σ*hopfSpeed (ψ x) x := by
  rw [norm_sub_sq_real,round_triple_unit hg eq hψ zero charge shell,norm_smul,mul_pow,
    hopfBloch_unit,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
    round_velocity_point hg eq hψ zero charge shell]
  ring

theorem round_flash_vector (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (spot : NullAt ψ x) :
    hopfSpeed (ψ x) x ^ 2 = 1 ∧
      speedTriple ψ (x 0) = hopfSpeed (ψ x) x • hopfBloch x := by
  have h := (hopf_point_light eq hψ zero (charge.trans_ne one_ne_zero) spot.1).mp spot
  refine ⟨h,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  rw [round_flash_distance hg eq hψ zero charge shell]
  linear_combination -h

theorem round_flash_map (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (spot : NullAt ψ x) (w : Spacetime) (time : w 0 = x 0) :
    hopfSpeed (ψ w) w = hopfSpeed (ψ x) x * ⟪hopfBloch x,hopfBloch w⟫ := by
  rw [round_velocity_point hg eq hψ zero charge shell w,time,
    (round_flash_vector hg eq hψ zero charge shell spot).2,real_inner_smul_left]

theorem round_flash_dipole (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (spot : NullAt ψ x) :
    3 * (∫ y, dipoleDensity ψ (x 0) y) =
      hopfSpeed (ψ x) x * (2 * ‖hopfV x‖ ^ 2 - 1) := by
  rw [(round_readings hg eq hψ zero charge shell (x 0) 0).2.1]
  change speedTriple ψ (x 0) 0 = _
  rw [(round_flash_vector hg eq hψ zero charge shell spot).2]
  change hopfSpeed (ψ x) x * (‖hopfV x‖^2-‖hopfU x‖^2) = _
  linear_combination -hopfSpeed (ψ x) x * hopf_coordinates x

/-!
## The clock in two independently chosen flashes

At the two times the points need not be on the same moving
fibre. The unsigned projection of the corresponding unit vectors
is the absolute cosine of the intervening mass phase. A short
calibrated gap removes the folding ambiguity.
-/

theorem round_flash_correlation (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (hx : NullAt ψ x) {w : Spacetime} (hw : NullAt ψ w) :
    |⟪hopfBloch x,hopfBloch w⟫| = |cos (2*m*(x 0-w 0))| := by
  obtain ⟨a,b⟩ := round_flash_vector hg eq hψ zero charge shell hx
  obtain ⟨c,d⟩ := round_flash_vector hg eq hψ zero charge shell hw
  have unit {u : ℝ} (p : u ^ 2 = 1) : |u| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,p,one_pow]
  rw [← (round_readings hg eq hψ zero charge shell (x 0) (w 0)).1,
    ← speedTriple_inner,b,d,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
    unit a,unit c,one_mul,one_mul]

theorem two_flash_mass (hm : 0 ≤ m) (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (hx : NullAt ψ x) {w : Spacetime} (hw : NullAt ψ w)
    (gap : w 0 < x 0) (short : 2 * m * (x 0 - w 0) ≤ π / 2) :
    m = arccos |⟪hopfBloch x,hopfBloch w⟫| / (2 * (x 0 - w 0)) := by
  have p := sub_pos.mpr gap
  have k : 0 ≤ 2*m*(x 0-w 0) := by positivity
  have h := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],short⟩
  rw [round_flash_correlation hg eq hψ zero charge shell hx hw,abs_of_nonneg h,
    arccos_cos k (by linarith [pi_pos])]
  field_simp

theorem flash_first_orthogonal (hm : 0 < m) (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (events : ∀ s, γ s 0 = s ∧ NullAt ψ (γ s)) (r : ℝ) :
    IsLeast {s : ℝ | 0 < s ∧ ⟪hopfBloch (γ (r+s)),hopfBloch (γ r)⟫ = 0}
      (π/(4*m)) := by
  have h (s) : ⟪hopfBloch (γ (r+s)),hopfBloch (γ r)⟫ = 0 ↔ cos (2*m*((r+s)-r)) = 0 := by
    have k := round_flash_correlation hg eq hψ zero charge shell
      (events (r+s)).2 (events r).2
    rw [(events (r+s)).1,(events r).1] at k
    rw [← abs_eq_zero,k,abs_eq_zero]
  simp only [h]
  exact correlation_first_zero (C := fun u v => cos (2*m*(u-v))) hm (fun _ _ => rfl) r

end Zitter.SelfField
