/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MeanSpeed

/-!
# The stationary Maxwell–Dirac balance

Units ħ = c = 1, time dependence exp(−iωt), potentials zero at spatial infinity.
Use the real part of the L² inner product of commuting Dirac columns. Write
b = βψ, t = (α·p)ψ, v = Vψ for the static electric minus current potential.
The hypotheses below are *necessary data*, not a definition of a PDE solution.
The paper gives their derivation for an isolated unit-normalized stationary profile.
-/

noncomputable section
namespace Zitter.SelfField
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Along ψλ(x) = λ^(3/2) ψ(λx), the derivative and Coulomb terms both
scale linearly. U is the complete interaction expectation, counted once per pair
in the energy. S is the integral of the scalar Dirac density. -/
def compressedEnergy (m S K U r : ℝ) : ℝ := m*S + r*K + r*U/2

theorem compression_iff (m S K U : ℝ) :
    HasDerivAt (compressedEnergy m S K U) 0 1 ↔ K = -U/2 := by
  have h : HasDerivAt (compressedEnergy m S K U) (K + U/2) 1 := by
    have l := hasDerivAt_id' (1 : ℝ)
    simpa [compressedEnergy] using!
      (((l.mul_const K).const_add (m*S)).add ((l.mul_const U).div_const 2))
  constructor
  · intro h0
    linarith [h0.unique h]
  · intro e
    rwa [show K + U/2 = 0 by linarith] at h

/-- Necessary stationary balance. The kinetic vector cannot vanish for a
normalized square-integrable profile on ℝ³. Positivity and the norm bound on v
are the two Coulomb estimates used for the sign. No spectral gap is assumed. -/
structure Balance (ψ b t v : H) (m g ω : ℝ) : Prop where
  unit : ‖ψ‖ = 1
  beta : ‖b‖ = 1
  kinetic : 0 < ‖t‖
  anti : ⟪t, b⟫ = 0
  equation : t + m • b + v = ω • ψ
  critical : HasDerivAt (compressedEnergy m ⟪ψ, b⟫ ⟪ψ, t⟫ ⟪ψ, v⟫) 0 1
  interaction : 0 ≤ ⟪ψ, v⟫
  potential : ‖v‖ ≤ 2 * g * ‖t‖

variable {ψ b t v : H} {m g ω : ℝ}

theorem Balance.virial (d : Balance ψ b t v m g ω) : ⟪ψ, t⟫ = -⟪ψ, v⟫ / 2 :=
  (compression_iff ..).mp d.critical

/-- The frequency contains twice the interaction contribution to the
energy. At a stationary scale the reduced total energy equals mS. -/
theorem Balance.frequency (d : Balance ψ b t v m g ω) :
    ω = m * ⟪ψ, b⟫ + ⟪ψ, v⟫ / 2 ∧
    compressedEnergy m ⟪ψ, b⟫ ⟪ψ, t⟫ ⟪ψ, v⟫ 1 = m * ⟪ψ, b⟫ := by
  have e := congrArg (fun x => ⟪ψ, x⟫) d.equation
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, d.unit] at e
  unfold compressedEnergy
  constructor <;> linarith [d.virial]

/-- Test the equation on the kinetic vector. The mass drops out by
anticommutation. This estimate does not require a sign for m or ω. -/
theorem Balance.kinetic_test (d : Balance ψ b t v m g ω) :
    (1 - 2*g) * ‖t‖^2 ≤ -ω * ⟪ψ, v⟫ / 2 := by
  have e := congrArg (fun x => ⟪t, x⟫) d.equation
  simp only [inner_add_right, real_inner_smul_right, d.anti, real_inner_self_eq_norm_sq,
    real_inner_comm ψ t, d.virial] at e
  have l := (abs_le.mp (abs_real_inner_le_norm t v)).1
  linarith [mul_le_mul_of_nonneg_left d.potential (norm_nonneg t)]

/-- For weak self-coupling the frequency in exp(−iωt) is negative. The
self-interaction is strictly positive even though the input only requires ≥ 0. -/
theorem Balance.sign (d : Balance ψ b t v m g ω) (hg : g < 1 / 2) :
    ω < 0 ∧ 0 < ⟪ψ, v⟫ := by
  have hp := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-2*g) (sq_pos_of_pos d.kinetic))
    d.kinetic_test
  have hu : 0 < ⟪ψ, v⟫ := by
    rcases d.interaction.eq_or_lt with h | h
    · rw [← h, mul_zero] at hp
      linarith
    · exact h
  exact ⟨neg_pos.mp (pos_of_mul_pos_left (by linarith : 0 < -ω * ⟪ψ, v⟫) hu.le), hu⟩

/-- In particular a stationary state of this type cannot be generated from
zero bare mass by weak electromagnetic self-coupling. -/
theorem no_massless_balance (hg : g < 1 / 2) : ¬ Balance ψ b t v 0 g ω := by
  intro d
  obtain ⟨hw, hu⟩ := d.sign hg
  linarith [d.frequency.1]

/-- Both the frequency and the reduced energy are strictly negative and
the frequency is strictly above −m. The lower bound uses normalization. -/
theorem Balance.window (d : Balance ψ b t v m g ω) (hm : 0 < m) (hg : g < 1 / 2) :
    -m ≤ m * ⟪ψ, b⟫ ∧ m * ⟪ψ, b⟫ < ω ∧ ω < 0 := by
  have s := (abs_le.mp (abs_real_inner_le_norm ψ b)).1
  rw [d.unit, d.beta] at s
  obtain ⟨hw, hu⟩ := d.sign hg
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left s hm.le], by linarith [d.frequency.1], hw⟩

/-- In three dimensions the normalized pair estimate is 2 U² ≤ g² P²,
where U = ⟪ψ,v⟫ and P = ‖t‖. Combining it with the kinetic test gives
a shape-independent upper bound on the rms momentum. -/
theorem Balance.momentum_sq (d : Balance ψ b t v m g ω) (hm : 0 < m) (hg : g < 1 / 2)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2) :
    8 * (1 - 2*g)^2 * ‖t‖^2 < g^2 * m^2 := by
  obtain ⟨lo, hi, _⟩ := d.window hm hg
  have hu := (d.sign hg).2
  have test : 2 * (1 - 2*g) * ‖t‖^2 < m * ⟪ψ, v⟫ := by
    linarith [d.kinetic_test, mul_lt_mul_of_pos_right (lo.trans_lt hi) hu]
  have hsq := pow_lt_pow_left₀ test
    (mul_nonneg (by linarith : 0 ≤ 2 * (1 - 2*g)) (sq_nonneg _)) (by decide : (2:ℕ) ≠ 0)
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos d.kinetic)).mp
  linarith [mul_le_mul_of_nonneg_left pair (sq_nonneg m)]

/-- A two-dimensional algebraic check on the simultaneous hypotheses, including
the stronger pair estimate. This witness tests the Hilbert-space reduction only.
It makes no assertion of a field solution. -/
theorem balance_example {s c g : ℝ} (hs : 0 < s) (hc : c ^ 2 + s ^ 2 = 1) (hg : 4 * s ≤ g)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫ = 0) :
    let b := (-c) • x + s • y
    let t := (-(s^2)) • x + (-(c*s)) • y
    let v := (2*s^2) • x
    Balance x b t v c g (s^2-c^2) ∧ 2 * ⟪x, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2 := by
  intro b t v
  have hyx : ⟪y, x⟫ = 0 := (real_inner_comm x y).trans hxy
  have norm (a d : ℝ) : ‖a • x + d • y‖ ^ 2 = a^2 + d^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hxy,
      norm_smul, norm_smul, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs]
    simp
  have hb : ‖b‖ = 1 := by
    have e : ‖b‖ ^ 2 = 1 := by rw [norm, neg_sq, hc]
    nlinarith [norm_nonneg b]
  have ht : ‖t‖ = s := by
    have e : ‖t‖ ^ 2 = s^2 := by
      rw [norm]
      linear_combination s^2 * hc
    nlinarith [norm_nonneg t]
  have hv : ⟪x, v⟫ = 2*s^2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  constructor
  · refine ⟨hx, hb, ht.symm ▸ hs, ?_, ?_, ?_, by rw [hv]; positivity, ?_⟩
    · simp only [t, b, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hx, hy, hxy, hyx]
      ring
    · unfold t b v
      module
    · rw [compression_iff, hv]
      simp only [t, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hxy, hx]
      ring
    · rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hx]
      nlinarith
  · rw [ht, hv]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
      (sq_nonneg s), sq_nonneg (s^2)]

/-- At every electron-range coupling the abstract balance, pair and
screening bounds have a simultaneous witness of strictly positive mass.
This is a consistency test on the vector inequalities only. -/
theorem balance_witness {g : ℝ} (h : 0 < g) (hg : g ≤ 1 / 137) :
    ∃ (x b t v : EuclideanSpace ℝ (Fin 2)) (m ω : ℝ), 0 < m ∧
      Balance x b t v m g ω ∧ 2 * ⟪x, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2 ∧
      2 * ‖v‖ ^ 4 ≤ g ^ 4 * ‖t‖ ^ 4 := by
  let s := g / 4
  let c := Real.sqrt (1 - s^2)
  have hs : 0 < s := by unfold s; positivity
  have hp : 0 < 1 - s^2 := by unfold s; nlinarith
  have hc : c^2 + s^2 = 1 := by rw [Real.sq_sqrt hp.le]; ring
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hxy : ⟪x, y⟫ = 0 := by
    simp [x, y, EuclideanSpace.inner_single_left]
  obtain ⟨d, p⟩ := balance_example hs hc (show 4*s ≤ g by unfold s; linarith) x y hx hy hxy
  refine ⟨_, _, _, _, _, _, Real.sqrt_pos.mpr hp, d, p, ?_⟩
  have e : ⟪x, (2*s^2) • x⟫ = ‖(2*s^2) • x‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity), hx]
    ring
  rw [e] at p
  linarith [pow_le_pow_left₀ (by positivity) p 2, pow_nonneg (norm_nonneg ((2*s^2) • x)) 4]

/-- At zero coupling the potential norm forces v = 0, incompatible with
the strictly positive interaction of any weakly coupled balance. -/
theorem no_free_balance : ¬ Balance ψ b t v m 0 ω := by
  intro d
  have h := d.potential
  simp only [mul_zero, zero_mul] at h
  have e := (d.sign (by norm_num)).2
  have hz := norm_eq_zero.mp (le_antisymm h (norm_nonneg v))
  simp [hz] at e

/-- The component of βψ orthogonal to ψ is controlled by the kinetic vector
and the self-field. This estimate does not use the virial identity. -/
theorem Balance.scalar_defect (d : Balance ψ b t v m g ω) :
    m^2 * (1 - ⟪ψ, b⟫^2) ≤ (1 + 2*g)^2 * ‖t‖^2 := by
  have e : ω • ψ - m • b = t + v := by rw [← d.equation]; abel
  have h : ‖ω • ψ - m • b‖ ≤ (1 + 2*g) * ‖t‖ := by
    rw [e]
    linarith [norm_add_le t v, d.potential]
  have r := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, d.unit, d.beta, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, mul_pow] at r
  linarith [sq_nonneg (ω - m*⟪ψ, b⟫)]

/-- Concrete estimates for a coupling between 0 and 1/137. The number
145800 is exactly 8(137−2)². The scalar estimate controls the mean squared
current speed by the Fierz identity. -/
theorem Balance.electron_bounds (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2) :
    145800 * ‖t‖ ^ 2 < m ^ 2 ∧ 1 - ⟪ψ, b⟫ ^ 2 < 1 / 140000 ∧
    -m < ω ∧ ω < -(69999 / 70000) * m := by
  have small : g < 1/2 := by linarith
  have p0 := d.momentum_sq hm small pair
  have p : 145800 * ‖t‖^2 < m^2 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 135/137)
      (by linarith : (135:ℝ)/137 ≤ 1 - 2*g) 2
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖t‖),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hg 2) (sq_nonneg m)]
  have s : 1 - ⟪ψ, b⟫^2 < 1/140000 := by
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hm)).mp
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 2*g)
      (by linarith : 1 + 2*g ≤ (139:ℝ)/137) 2
    linarith [sq_nonneg ‖t‖, d.scalar_defect, mul_le_mul_of_nonneg_right h (sq_nonneg ‖t‖)]
  obtain ⟨l, h, hw⟩ := d.window hm small
  have b0 : ⟪ψ, b⟫ < 0 := neg_of_mul_neg_right (h.trans hw) hm.le
  have b1 : -1 ≤ ⟪ψ, b⟫ := (mul_le_mul_iff_right₀ hm).mp (by linarith)
  have b2 : 1 + ⟪ψ, b⟫ < 1/140000 := by nlinarith
  have u : ⟪ψ, v⟫ < m/70000 := by
    have gu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hg 2) (sq_nonneg ‖t‖)
    have usq : ⟪ψ, v⟫^2 < (m/70000)^2 := by linarith [sq_nonneg ‖t‖]
    nlinarith [d.interaction]
  exact ⟨p, s, l.trans_lt h, by linarith [d.frequency.1, mul_lt_mul_of_pos_left b2 hm]⟩

end Zitter.SelfField
