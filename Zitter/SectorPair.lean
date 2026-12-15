/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LocalSquareRoot
import Zitter.SectorRates
import Zitter.WeightedSpin
import Zitter.ClockField

/-!
# A local relation between orthogonal sectors

Exchange the upper and lower pairs and apply the antilinear
map J(v₁,v₂) = (conj v₂, −conj v₁) to each. Orthogonality makes
Jv a multiple of the upper column u wherever u is nonzero.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
private abbrev plus := CorrelationCircle.P
private abbrev minus : M := 1 - CorrelationCircle.P

/-- Identify the component weight of the magnetic moment estimates
with the squared norm of the upper rest projection. -/
theorem upper_projection (u : Col) : upperWeight u = waveCurrent (plus.mulVec u) 0 := by
  linarith only [(component_weights u).1, (beta_weights u).1]

theorem upper_nonnegative (u : Col) : 0 ≤ upperWeight u := by
  rw [upper_projection]
  exact density_nonneg _

/-- Squared norm of the lower rest projection. -/
def lowerWeight (u : Col) : ℝ := waveCurrent (minus.mulVec u) 0

/-- Exchange sectors and conjugate each with the alternating tensor. -/
def sectorFlip (u : Col) : Col := ![star (u 3), -star (u 2), star (u 1), -star (u 0)]

theorem sectorFlip_examples :
    sectorFlip ![1,0,0,0] = ![0,0,0,-1] ∧
    upperWeight ![1,0,0,0] = 1 ∧ lowerWeight ![1,0,0,0] = 0 ∧
    upperWeight ![0,0,1,0] = 0 ∧ lowerWeight ![0,0,1,0] = 1 ∧
    upperWeight ![1,0,0,1] = 1 ∧ lowerWeight ![1,0,0,1] = 1 := by
  norm_num [sectorFlip, upper_projection, lowerWeight, fun u => (beta_sector_entries u).1,
    fun u => (beta_sector_entries u).2, waveCurrent, dotProduct, Fin.sum_univ_four]

theorem sectorFlip_twice (u : Col) : sectorFlip (sectorFlip u) = -u := by
  funext i
  fin_cases i <;> simp [sectorFlip]

theorem sectorFlip_smul (u : Col) (w : ℂ) : sectorFlip (w • u) = star w • sectorFlip u := by
  funext i
  fin_cases i <;> simp [sectorFlip]

theorem sectorFlip_minus (u : Col) :
    sectorFlip (plus.mulVec u) = minus.mulVec (sectorFlip u) := by
  rw [(beta_sector_entries _).1, (beta_sector_entries _).2]
  simp [sectorFlip]

theorem sectorFlip_weight (u : Col) :
    upperWeight (sectorFlip u) = lowerWeight u := by
  rw [upper_projection, lowerWeight, (beta_sector_entries _).1, (beta_sector_entries _).2]
  simp [sectorFlip, waveCurrent, dotProduct, Fin.sum_univ_four, Complex.mul_re]
  ring

theorem sector_weights (u : Col) :
    upperWeight u + lowerWeight u = waveCurrent u 0 ∧
    upperWeight u - lowerWeight u = scalarDensity u := by
  rw [upper_projection, lowerWeight, (beta_weights u).1, (beta_weights u).2]
  constructor <;> ring

theorem density_complex_scale (w : ℂ) (u : Col) :
    waveCurrent (w • u) 0 = Complex.normSq w * waveCurrent u 0 := by
  rw [← columnPair_self, columnPair, StarModule.star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, smul_eq_mul,
    Complex.re_ofReal_mul]
  rfl

private theorem upper_complex (u : Col) :
    (↑(upperWeight u) : ℂ) = star (u 0) * u 0 + star (u 1) * u 1 := by
  rw [upper_projection, (beta_sector_entries _).1]
  simp [waveCurrent, dotProduct, Fin.sum_univ_four, ← Complex.normSq_eq_conj_mul_self]

/-- The conjugated determinant is the numerator of the proportionality
factor when the upper column is nonzero. The identity includes nodes. -/
theorem sector_link (u : Col) (h : sectorOverlap u = 0) :
    star (u 0 * u 3 - u 1 * u 2) • plus.mulVec u =
      (↑(upperWeight u) : ℂ) • plus.mulVec (sectorFlip u) := by
  have e := congrArg star h
  simp only [sectorOverlap, star_add, star_mul, star_star, star_zero] at e
  rw [upper_complex, (beta_sector_entries _).1, (beta_sector_entries _).1]
  funext i
  simp only [Complex.star_def] at e
  fin_cases i <;> simp [sectorFlip]
  · linear_combination -starRingEnd ℂ (u 1) * e
  · linear_combination starRingEnd ℂ (u 0) * e

/-- Orthogonal sectors with the rate balance determine the exact
ratio of coefficients in the two spatial Dirac equations. -/
theorem sector_ratio {u : Col} {f : ℂ}
    (nz : upperWeight u ≠ 0)
    (link : plus.mulVec (sectorFlip u) = f • plus.mulVec u)
    (bal : c * scalarDensity u = (m - d) * waveCurrent u 0) :
    c + d - m = (c + m - d) * Complex.normSq f ∧
      minus.mulVec u = -(star f) • minus.mulVec (sectorFlip u) := by
  have e := sectorFlip_weight u
  rw [upper_projection] at e
  rw [link, density_complex_scale] at e
  rw [← upper_projection] at e
  obtain ⟨l,r⟩ := sector_weights u
  rw [← l, ← r, ← e] at bal
  have v := congrArg sectorFlip link
  rw [sectorFlip_minus, sectorFlip_twice, Matrix.mulVec_neg, sectorFlip_smul,
    sectorFlip_minus] at v
  refine ⟨mul_right_cancel₀ nz ?_, ?_⟩
  · linear_combination bal
  rw [neg_smul, ← v, neg_neg]

theorem upper_smooth (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (fun z => upperWeight (ψ z)) := by
  simp only [upper_projection]
  exact (smooth_current_order 2 0).comp (mulVec_smooth plus hψ)

theorem lower_smooth (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (fun z => lowerWeight (ψ z)) :=
  (smooth_current_order 2 0).comp (mulVec_smooth minus hψ)

theorem flip_smooth (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (fun z => sectorFlip (ψ z)) := by
  have h (i : Fin 4) : ContDiff ℝ 2 (fun z => star (ψ z i)) :=
    Complex.conjCLE.contDiff.comp (contDiff_pi.mp hψ i)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h 3
  · exact (h 2).neg
  · exact h 1
  · exact (h 0).neg

private theorem multiple_of_orthogonal {u : Col} (hp : upperWeight u ≠ 0)
    (hz : sectorOverlap u = 0) :
    plus.mulVec (sectorFlip u) =
      (star (u 0 * u 3 - u 1 * u 2) * (↑(upperWeight u) : ℂ)⁻¹) • plus.mulVec u := by
  have h := congrArg (fun v : Col => (↑(upperWeight u) : ℂ)⁻¹ • v) (sector_link u hz)
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp), one_smul,
    mul_comm] at h
  exact h.symm

/-- Both sectors present and orthogonal on a patch admit a
smooth local square root of their proportionality factor. The
square of the rotated density is the product of sector weights. -/
theorem local_sector_root (hψ : ContDiff ℝ 2 ψ)
    (hp : upperWeight (ψ x) ≠ 0) (hn : lowerWeight (ψ x) ≠ 0)
    (hz : ∀ᶠ z in 𝓝 x, sectorOverlap (ψ z) = 0) :
    ∃ f : Spacetime → ℂ, ContDiff ℝ 2 f ∧ ∀ᶠ z in 𝓝 x,
      f z ≠ 0 ∧ upperWeight (ψ z) ≠ 0 ∧
      plus.mulVec (sectorFlip (ψ z)) = f z ^ 2 • plus.mulVec (ψ z) ∧
      waveCurrent (f z • plus.mulVec (ψ z)) 0 ^ 2 = upperWeight (ψ z) * lowerWeight (ψ z) := by
  let w (z) := star (ψ z 0 * ψ z 3 - ψ z 1 * ψ z 2)
  let n (z) : ℂ := upperWeight (ψ z)
  let g (z) := w z * (n z)⁻¹
  have c := contDiff_pi.mp hψ
  have hw : ContDiff ℝ 2 w := Complex.conjCLE.contDiff.comp
    (((c 0).mul (c 3)).sub ((c 1).mul (c 2)))
  have cn : ContDiff ℝ 2 n := Complex.ofRealCLM.contDiff.comp (upper_smooth hψ)
  have hg : ContDiffAt ℝ 2 g x :=
    hw.contDiffAt.mul (cn.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hp))
  have e (z) (u : upperWeight (ψ z) ≠ 0) (v : sectorOverlap (ψ z) = 0) :
      plus.mulVec (sectorFlip (ψ z)) = g z • plus.mulVec (ψ z) := multiple_of_orthogonal u v
  have nz : g x ≠ 0 := by
    intro no
    apply hn
    rw [← sectorFlip_weight, upper_projection, e x hp hz.self_of_nhds, no, zero_smul]
    simp [waveCurrent]
  obtain ⟨f,hf,h⟩ := local_square_root hg nz
  refine ⟨f, hf, ?_⟩
  filter_upwards [hz, h, (upper_smooth hψ).continuous.continuousAt.eventually_ne hp]
    with z ez sqz uz
  have wv := e z uz ez
  rw [← sqz.2] at wv
  refine ⟨sqz.1, uz, wv, ?_⟩
  rw [← sectorFlip_weight, upper_projection, upper_projection, wv, density_complex_scale,
    density_complex_scale, map_pow]
  ring

end Zitter.SelfField
