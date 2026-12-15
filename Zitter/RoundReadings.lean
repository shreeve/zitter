/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundShape

/-!
# The three-probe law without a mixing ansatz

Either orientation gives the same temporal correlation. The flip
negates both the local readings and the dipole. Uniform density
is required only on R = 2 at one instant of unit total charge.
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

open scoped RealInnerProductSpace

theorem hopfSpeed_flip (v : Col) (x : Spacetime) :
    hopfSpeed (sectorFlip v) x = -hopfSpeed v x := by
  simp only [hopfSpeed, flip_density, flip_flow, mul_neg, Finset.sum_neg_distrib, neg_div]

theorem threeCorrelation_flip (ψ : Spinor) (s r : ℝ) :
    threeCorrelation (fun x => sectorFlip (ψ x)) s r = threeCorrelation ψ s r := by
  simp only [threeCorrelation, hopfSpeed_flip, neg_mul_neg]

theorem flip_dipole_integral (ψ : Spinor) (s : ℝ) :
    (∫ y, dipoleDensity (fun x => sectorFlip (ψ x)) s y) = -(∫ y, dipoleDensity ψ s y) := by
  have a (u : Col) : waveCurrent (sectorFlip u) 2 = -waveCurrent u 2 := flip_flow u 1
  have b (u : Col) : waveCurrent (sectorFlip u) 1 = -waveCurrent u 1 := flip_flow u 0
  rw [← integral_neg]
  congr 1
  funext y
  rw [dipoleDensity, dipoleDensity, a, b]
  ring

private theorem positive_round_readings
    (eq : DiracMatrixA m 1 q (hopfPotential q 5) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q 5) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) (s r : ℝ) :
    threeCorrelation ψ s r = cos (2 * m * (s - r)) ∧
    3 * (∫ y, dipoleDensity ψ s y) = hopfSpeed (ψ (slice s 0)) (slice s 0) ∧
    |∫ y, dipoleDensity ψ s y| ≤ 1/3 ∧
    ∀ y : Space, hopfSpeed (ψ (slice s y)) (slice s y) =
      ⟪speedTriple ψ s, hopfBloch (slice s y)⟫ := by
  obtain ⟨a,b,c,d,h,rfl⟩ := hopf_five_round eq hψ zero charge shell
  exact ⟨unitary_correlation h m s r, unitary_dipole h m s,
    unitary_dipole_bound h m s, fun _ => unitary_velocity_field h m _⟩

theorem round_readings (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) (s r : ℝ) :
    threeCorrelation ψ s r = cos (2 * m * (s - r)) ∧
    3 * (∫ y, dipoleDensity ψ s y) = hopfSpeed (ψ (slice s 0)) (slice s 0) ∧
    |∫ y, dipoleDensity ψ s y| ≤ 1/3 ∧
    ∀ y : Space, hopfSpeed (ψ (slice s y)) (slice s y) =
      ⟪speedTriple ψ s, hopfBloch (slice s y)⟫ := by
  rcases le_total 0 g with a|a
  · rw [abs_of_nonneg a] at hg
    rw [hg] at eq zero
    exact positive_round_readings eq hψ zero charge shell s r
  rw [abs_of_nonpos a] at hg
  obtain ⟨e,z⟩ := hopf_flip_full eq hψ zero
  rw [hg] at e z
  have b : speedTriple (fun w => sectorFlip (ψ w)) s = -speedTriple ψ s := by
    ext i
    fin_cases i <;> simp [speedTriple, hopfSpeed_flip]
  obtain ⟨c,d,f,w⟩ := positive_round_readings e (flip_smooth hψ) z
    ((flip_charge ψ t).trans charge) (P := P)
    (fun x hx a => (flip_density _).trans (shell x hx a)) s r
  rw [threeCorrelation_flip] at c
  rw [flip_dipole_integral, mul_neg, hopfSpeed_flip, neg_inj] at d
  rw [flip_dipole_integral, abs_neg] at f
  refine ⟨c,d,f,fun y => ?_⟩
  simpa only [hopfSpeed_flip, b, inner_neg_left, neg_inj] using w y

end Zitter.SelfField
