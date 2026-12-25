/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPBinding
import Zitter.BoundHydrogen

/-!
# Hydrogen excludes the whole subcritical family of static fits
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M B δ νobs : ℝ}

/-- The NIST Handbook entries for the H I continuum and 2p(1/2) level,
converted from inverse centimeters to MHz using c. This is a tabulated
input, not a result of the electron model. -/
theorem hydrogen_binding_data :
    (109678.7717 - 82258.9191 : ℝ) * 29979.2458 ∈ Ioo 822026500 822026501 ∧
    (27420 : ℝ) * 29979.2458 < 822031000 ∧
    (10969.13 - 3 * 0.10 : ℝ) = 10968.83 := by
  norm_num [mem_Ioo]

/-- Even replacing the electron mass by the electron-proton reduced mass
keeps the frequency scale above the lower threshold. Here x = mp/me. -/
theorem hydrogen_reduced_input {x : ℝ} (hm : 123558996000000 ≤ M) (h : 1836 ≤ x) :
    123491000000000 ≤ M * x / (x + 1) := by
  have xp : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm xp.le,h]

/-- If a static fit met both broad hydrogen data bounds, its fitted rest
energy in MHz would be too small even for the reduced-mass convention. -/
theorem hydrogen_mass_limit (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hm : 0 < M)
    (a : M * (1 - channelEnergy μ 1) ≤ 822031000)
    (b : 10968.83 ≤ M * spinOrbitGap μ 1) :
    M < 123211000000000 := by
  obtain ⟨p,_,l⟩ := p_binding hz hu hm
  by_contra! w
  have j := mul_le_mul (sub_le_sub w a) b (by norm_num) (by linarith only [w,a])
  linarith only [j,l,pow_le_pow_left₀ p.le a 2]

/-- Any subcritical charge, any positive spherical profile, no value for
alpha. The statement is conditional on a bound on the *model* binding.
If binding and splitting both fit, the conclusion is impossible. -/
theorem hydrogen_no_fit (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 123491000000000 ≤ M) (a : M * (1 - channelEnergy μ 1) ≤ 822031000) :
    M * spinOrbitGap μ 1 < 10943.947 ∧
    (123558996000000 ≤ M → M * spinOrbitGap μ 1 < 10937.925) ∧
    (10968.83 ≤ νobs → 24.883 < νobs - M * spinOrbitGap μ 1) ∧
    (123558996000000 ≤ M → 10968.83 ≤ νobs → 30.905 < νobs - M * spinOrbitGap μ 1) := by
  obtain ⟨p,q,l⟩ := p_binding hz hu (by linarith only [hm] : 0 < M)
  have j := pow_le_pow_left₀ p.le a 2
  have v : M * spinOrbitGap μ 1 < 10943.947 := by
    linarith only [j,l,mul_le_mul_of_nonneg_right (sub_le_sub hm a) q.le]
  have w (i : 123558996000000 ≤ M) : M * spinOrbitGap μ 1 < 10937.925 := by
    linarith only [j,l,mul_le_mul_of_nonneg_right (sub_le_sub i a) q.le]
  exact ⟨v,w,fun i => by linarith only [i,v],fun i t => by linarith only [w i,t]⟩

/-- Equivalently, even after fitting the charge freely, at least one of
the two model discrepancies must be large. Both can be nonzero. -/
theorem hydrogen_dilemma (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 123491000000000 ≤ M) (a : B ≤ 822026501) (b : 10968.83 ≤ νobs) :
    4499 < M * (1 - channelEnergy μ 1) - B ∨
    24.883 < νobs - M * spinOrbitGap μ 1 := by
  rcases le_or_gt (M * (1 - channelEnergy μ 1)) 822031000 with h|h
  · exact Or.inr ((hydrogen_no_fit hz hu hm h).2.2.1 b)
  exact Or.inl (by linarith only [a,h])

end Zitter.BoundElectron
