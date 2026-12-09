/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Coupling

/-!
# Bilinear observables: the Fierz identity, singular spinors, the Takabayasi angle

Every spinor is `ψ = Σ cₖ eₖ` over the eight even basis elements (`exists_spinorOf`). In these
coordinates the bilinears are explicit (`spinorOf_mulRev`, `spinorOf_current`, `spinorOf_spin`),
and the Fierz identities follow:

* `fierz` — with `ψψ̃ = α + Iβ'`, current `J = ψγ₀ψ̃` and spin `s = ψγ₃ψ̃`:
  `J² = α² + β'²`, `s² = −(α² + β'²)`, `J·s = 0`.
* `current_future` — `J⁰ = Σ cₖ² = Ψ†Ψ ≥ 0`, with equality only for `ψ = 0`.
* `current_dichotomy` — a nonzero spinor has a future-pointing current, timelike when `ψψ̃ ≠ 0`
  and **lightlike** when `ψψ̃ = 0`.
* `singular_spin_parallel`, `singular_no_canonical` — for a singular spinor (`ψψ̃ = 0`) the spin
  vector is a multiple of the lightlike current, and there is no canonical form.
* `planeWave_takabayasi`, `planeWave_takabayasi_angle` — for a massive plane-wave solution the
  Takabayasi angle is `β = 0` for positive energy and `β = π` for negative energy; both occur
  (`restAmplitude_beta`, `negativeEnergy_amplitude`), and an amplitude with `β = π/2` is no
  plane-wave solution at all (`halfPi_not_planeWave`).
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## Coordinates -/

/-- The spinor with coordinates `c` in the basis `spinorElt`. -/
def spinorOf (c : Fin 8 → ℝ) : STA := ∑ k, c k • spinorElt k

theorem exists_spinorOf {ψ : STA} (hψ : ψ ∈ even Q) : ∃ c, ψ = spinorOf c := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_spinors_of_mem_even hψ)
  exact ⟨c, hc.symm⟩

/-- The scalar part `α` of `ψψ̃`. -/
def bilinA (c : Fin 8 → ℝ) : ℝ :=
  c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 - c 4 ^ 2 - c 5 ^ 2 - c 6 ^ 2 - c 7 ^ 2

/-- The pseudoscalar part `β'` of `ψψ̃`. -/
def bilinB (c : Fin 8 → ℝ) : ℝ := 2 * (-(c 0 * c 5) + c 1 * c 4 + c 2 * c 7 - c 3 * c 6)

/-- The Dirac current `ψγ₀ψ̃`. -/
def currentOf (c : Fin 8 → ℝ) : Spacetime :=
  ![c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 + c 6 ^ 2 + c 7 ^ 2,
    -2 * (c 0 * c 7 + c 1 * c 6 + c 2 * c 5 + c 3 * c 4),
    2 * (-(c 0 * c 6) + c 1 * c 7 - c 2 * c 4 + c 3 * c 5),
    2 * (-(c 0 * c 4) - c 1 * c 5 + c 2 * c 6 + c 3 * c 7)]

/-- The spin vector `ψγ₃ψ̃`. -/
def spinOf (c : Fin 8 → ℝ) : Spacetime :=
  ![-2 * (c 0 * c 4 + c 1 * c 5 + c 2 * c 6 + c 3 * c 7),
    2 * (c 0 * c 3 + c 1 * c 2 + c 4 * c 7 + c 5 * c 6),
    2 * (c 0 * c 2 - c 1 * c 3 + c 4 * c 6 - c 5 * c 7),
    c 0 ^ 2 + c 1 ^ 2 - c 2 ^ 2 - c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 - c 6 ^ 2 - c 7 ^ 2]

theorem spinorOf_mulRev (c : Fin 8 → ℝ) :
    spinorOf c * reverse (spinorOf c) = bilinA c • (1 : STA) + bilinB c • I := by
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_smul, reverse.map_one, reverse.map_mul, reverse_γ, bilinA, bilinB,
    I]
  sta_norm
  match_scalars <;> ring

theorem spinorOf_current (c : Fin 8 → ℝ) :
    spinorOf c * γ 0 * reverse (spinorOf c) = vec (currentOf c) := by
  rw [vec_eq]
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, currentOf, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, reverse.map_one, reverse.map_mul,
    reverse_γ]
  sta_norm
  match_scalars <;> ring

theorem spinorOf_spin (c : Fin 8 → ℝ) :
    spinorOf c * γ 3 * reverse (spinorOf c) = vec (spinOf c) := by
  rw [vec_eq]
  simp only [spinorOf, Fin.sum_univ_eight, spinorElt, spinOf, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, reverse.map_one, reverse.map_mul,
    reverse_γ]
  sta_norm
  match_scalars <;> ring

/-! ## `1` and `I` are independent -/

theorem fromSTA_I : fromSTA I = ![0, 0, -Complex.I, 0] := by
  have h5 : fromSTA (spinorElt 5) = ![0, 0, Complex.I, 0] := fromSTA_spinorElt.2.2.2.2.2.1
  have : I = -spinorElt 5 := by
    simp only [I, spinorElt]
    simp only [Fin.isValue, Matrix.cons_val]
    sta_norm
  rw [this, map_neg, h5]; funext k; fin_cases k <;> simp

theorem scalar_pseudo_inj {a b a' b' : ℝ} (h : a • (1 : STA) + b • I = a' • 1 + b' • I) :
    a = a' ∧ b = b' := by
  have hf := congrArg fromSTA h
  have h0 : fromSTA (1 : STA) = ![1, 0, 0, 0] := fromSTA_spinorElt.1
  simp only [map_add, map_smul, h0, fromSTA_I] at hf
  have hc := congrArg (fun v => (v 0).re) hf
  have hs := congrArg (fun v => (v 2).im) hf
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.smul_cons, Complex.real_smul, mul_one,
      smul_zero, Matrix.smul_empty, smul_neg, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero,
      add_zero, Complex.ofReal_re, Matrix.cons_val, zero_add, Complex.neg_im, Complex.mul_im,
      Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, neg_inj] at hc hs
  exact ⟨hc, hs⟩

/-! ## The Fierz identities and the current -/

/-- **Fierz identities.** `J² = α² + β'²`, `s² = −(α² + β'²)`, `J·s = 0`. -/
theorem fierz {ψ : STA} (hψ : ψ ∈ even Q) :
    ∃ a b : ℝ, ∃ j s : Spacetime, ψ * reverse ψ = a • (1 : STA) + b • I ∧
      ψ * γ 0 * reverse ψ = vec j ∧ ψ * γ 3 * reverse ψ = vec s ∧
      Q j = a ^ 2 + b ^ 2 ∧ Q s = -(a ^ 2 + b ^ 2) ∧ mdot j s = 0 := by
  obtain ⟨c, rfl⟩ := exists_spinorOf hψ
  refine ⟨bilinA c, bilinB c, currentOf c, spinOf c, spinorOf_mulRev c, spinorOf_current c,
    spinorOf_spin c, ?_, ?_, ?_⟩
  · simp only [Q_apply, currentOf, bilinA, bilinB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · simp only [Q_apply, spinOf, bilinA, bilinB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · simp only [mdot, currentOf, spinOf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- **The current is future-pointing**: `J⁰ = Σ cₖ² = Ψ†Ψ`, positive unless `ψ = 0`. -/
theorem current_future {ψ : STA} (hψ : ψ ∈ even Q) :
    ∃ j : Spacetime, ψ * γ 0 * reverse ψ = vec j ∧ 0 ≤ j 0 ∧ (ψ ≠ 0 → 0 < j 0) := by
  obtain ⟨c, rfl⟩ := exists_spinorOf hψ
  refine ⟨currentOf c, spinorOf_current c, ?_, fun hne => ?_⟩
  · simp only [currentOf, Matrix.cons_val_zero]; positivity
  · simp only [currentOf, Matrix.cons_val_zero]
    by_contra hle
    have hc : ∀ k, c k = 0 := by
      intro k
      fin_cases k <;> simp <;>
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3),
          sq_nonneg (c 4), sq_nonneg (c 5), sq_nonneg (c 6), sq_nonneg (c 7)]
    exact hne (by simp [spinorOf, hc])

/-- **The current of a nonzero spinor** is future-pointing; it is timelike when `ψψ̃ ≠ 0` and
lightlike when `ψψ̃ = 0`. -/
theorem current_dichotomy {ψ : STA} (hψ : ψ ∈ even Q) (hne : ψ ≠ 0) :
    ∃ j : Spacetime, ψ * γ 0 * reverse ψ = vec j ∧ 0 < j 0 ∧
      (ψ * reverse ψ ≠ 0 → 0 < Q j) ∧ (ψ * reverse ψ = 0 → Q j = 0) := by
  obtain ⟨a, b, j, s, hab, hj, -, hQ, -, -⟩ := fierz hψ
  obtain ⟨j', hj', -, hpos⟩ := current_future hψ
  have hjj : j' = j := vec_injective (hj'.symm.trans hj)
  subst hjj
  refine ⟨j', hj', hpos hne, fun h0 => ?_, fun h0 => ?_⟩
  · rw [hQ]
    by_contra hle
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact h0 (by rw [hab, ha, hb, zero_smul, zero_smul, add_zero])
  · rw [h0] at hab
    obtain ⟨ha, hb⟩ := scalar_pseudo_inj (a := a) (b := b) (a' := 0) (b' := 0)
      (by rw [zero_smul, zero_smul, add_zero]; exact hab.symm)
    rw [hQ, ha, hb]; ring

/-! ## Singular spinors -/

/-- A singular spinor (`ψψ̃ = 0`) has no canonical form. -/
theorem singular_no_canonical {ψ : STA} (h0 : ψ * reverse ψ = 0) :
    ¬ ∃ ρ β : ℝ, ∃ R : STA, 0 < ρ ∧ R * reverse R = 1 ∧ ψ = Real.sqrt ρ • (expI (β / 2) * R) := by
  rintro ⟨ρ, β, R, hρ, hR, rfl⟩
  rw [canonical_mul_reverse hρ.le hR] at h0
  exact smul_ne_zero hρ.ne' (expI_ne_zero β) h0

/-- For a nonzero singular spinor the spin vector `ψγ₃ψ̃` is a multiple of the lightlike current:
the spin lies along the direction of motion, as for a massless particle. -/
theorem singular_spin_parallel {ψ : STA} (hψ : ψ ∈ even Q) (hne : ψ ≠ 0)
    (h0 : ψ * reverse ψ = 0) :
    ∃ j : Spacetime, ∃ k : ℝ, ψ * γ 0 * reverse ψ = vec j ∧ Q j = 0 ∧ 0 < j 0 ∧
      ψ * γ 3 * reverse ψ = k • vec j := by
  obtain ⟨a, b, j, s, hab, hj, hs, hQj, hQs, hjs⟩ := fierz hψ
  obtain ⟨j', hj', hpos, -, hnull⟩ := current_dichotomy hψ hne
  have hjj : j' = j := vec_injective (hj'.symm.trans hj)
  subst hjj
  rw [h0] at hab
  obtain ⟨ha, hb⟩ := scalar_pseudo_inj (a := a) (b := b) (a' := 0) (b' := 0)
    (by rw [zero_smul, zero_smul, add_zero]; exact hab.symm)
  rw [ha, hb] at hQs
  have hj0 := hpos
  have hQj' := hnull h0
  refine ⟨j', s 0 / j' 0, hj', hQj', hpos, ?_⟩
  rw [hs, ← map_smul]
  congr 1
  simp only [Q_apply, mdot] at hQj' hQs hjs
  have hsum : (s 1 * j' 0 - s 0 * j' 1) ^ 2 + (s 2 * j' 0 - s 0 * j' 2) ^ 2 +
      (s 3 * j' 0 - s 0 * j' 3) ^ 2 = 0 := by
    linear_combination (-(s 0 ^ 2)) * hQj' - (j' 0 ^ 2) * hQs + 2 * (j' 0 * s 0) * hjs
  have e1 := sq_nonneg (s 1 * j' 0 - s 0 * j' 1)
  have e2 := sq_nonneg (s 2 * j' 0 - s 0 * j' 2)
  have e3 := sq_nonneg (s 3 * j' 0 - s 0 * j' 3)
  have h1 : s 1 * j' 0 - s 0 * j' 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have h2 : s 2 * j' 0 - s 0 * j' 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have h3 : s 3 * j' 0 - s 0 * j' 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  funext μ
  fin_cases μ <;> simp <;> field_simp
  · linarith
  · linarith
  · linarith

/-! ## The Takabayasi angle of plane waves -/

/-- **Plane waves have `β ∈ {0, π}`.** If `p ψ₀ = m ψ₀ γ₀` with `m > 0` and `ψ₀ ≠ 0`, then
`ψ₀ψ̃₀ = a` is a nonzero scalar (no pseudoscalar part), positive exactly for positive energy. -/
theorem planeWave_takabayasi {m : ℝ} (hm : 0 < m) {ψ₀ : STA} (hψ : ψ₀ ∈ even Q) (hne : ψ₀ ≠ 0)
    {p : Spacetime} (h : vec p * ψ₀ = m • (ψ₀ * γ 0)) :
    ∃ a : ℝ, ψ₀ * reverse ψ₀ = a • (1 : STA) ∧ a ≠ 0 ∧ (0 < a ↔ 0 < p 0) ∧ (a < 0 ↔ p 0 < 0) := by
  obtain ⟨a, b, hab⟩ := mul_reverse_eq hψ
  obtain ⟨j, hj, -, hpos⟩ := current_future hψ
  have hj0 := hpos hne
  have hpΩ : vec p * (ψ₀ * reverse ψ₀) = m • vec j := by
    rw [← mul_assoc, h, smul_mul_assoc, hj]
  have hΩp : ψ₀ * reverse ψ₀ * vec p = m • vec j := by
    have := congrArg reverse hpΩ
    rwa [reverse.map_mul, reverse.map_mul, reverse_reverse, reverse_ι, map_smul, reverse_ι] at this
  have hcomm : (2 * b) • (I * vec p) = 0 := by
    have := hΩp.trans hpΩ.symm
    rw [hab] at this
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, vec_mul_I,
      smul_neg] at this
    rw [mul_smul, two_smul]
    linear_combination (norm := module) this
  have hb : b = 0 := by
    rcases smul_eq_zero.mp hcomm with h2 | hIp
    · linarith
    · exfalso
      have hp : vec p = 0 := by
        have := congrArg (I * ·) hIp
        simp only [mul_zero, ← mul_assoc, I_mul_I, neg_one_mul, neg_eq_zero] at this
        exact this
      rw [hp, zero_mul] at h
      have h' : ψ₀ * γ 0 = 0 := (smul_eq_zero.mp h.symm).resolve_left hm.ne'
      exact hne (by rw [← mul_one ψ₀, ← γ0_mul_γ0, ← mul_assoc, h', zero_mul])
  rw [hb, zero_smul, add_zero] at hab
  rw [hab, mul_smul_comm, mul_one] at hpΩ
  have hap : a • p = m • j := vec_injective (by rw [map_smul, map_smul, hpΩ])
  have h0 : a * p 0 = m * j 0 := by simpa using congrFun hap 0
  have hprod : 0 < a * p 0 := by rw [h0]; positivity
  refine ⟨a, hab, fun ha => by simp [ha] at hprod, ⟨fun ha => pos_of_mul_pos_right hprod ha.le,
    fun hp => pos_of_mul_pos_left hprod hp.le⟩, ⟨fun ha => ?_, fun hp => ?_⟩⟩
  · by_contra hp; have := not_lt.mp hp; nlinarith
  · by_contra ha; have := not_lt.mp ha; nlinarith

/-- **The Takabayasi angle.** For a massive plane-wave amplitude in canonical form
`ψ₀ = (ρe^{Iβ})^{1/2} R`: `sin β = 0`, and `cos β = 1` (`β = 0`) for positive energy,
`cos β = −1` (`β = π`) for negative energy. -/
theorem planeWave_takabayasi_angle {m : ℝ} (hm : 0 < m) {p : Spacetime} {ρ β : ℝ} {R : STA}
    (hρ : 0 < ρ) (hRe : R ∈ even Q) (hR : R * reverse R = 1)
    (h : vec p * (Real.sqrt ρ • (expI (β / 2) * R)) =
      m • (Real.sqrt ρ • (expI (β / 2) * R) * γ 0)) :
    Real.sin β = 0 ∧ (Real.cos β = 1 ↔ 0 < p 0) ∧ (Real.cos β = -1 ↔ p 0 < 0) := by
  have hψ : Real.sqrt ρ • (expI (β / 2) * R) ∈ even Q :=
    Subalgebra.smul_mem _ (mul_mem (expI_mem_even _) hRe) _
  have hne : Real.sqrt ρ • (expI (β / 2) * R) ≠ 0 := by
    intro h0
    have := canonical_mul_reverse (β := β) hρ.le hR
    rw [h0, zero_mul] at this
    exact smul_ne_zero hρ.ne' (expI_ne_zero β) this.symm
  obtain ⟨a, ha, -, hpos, hneg⟩ := planeWave_takabayasi hm hψ hne h
  rw [canonical_mul_reverse hρ.le hR, expI] at ha
  obtain ⟨hc, hs⟩ := scalar_pseudo_inj (a := ρ * Real.cos β) (b := ρ * Real.sin β) (a' := a)
    (b' := 0) (by rw [← smul_smul, ← smul_smul, ← smul_add, ha, zero_smul, add_zero])
  have hsin : Real.sin β = 0 := (mul_eq_zero.mp hs).resolve_left hρ.ne'
  have hcos : Real.cos β = 1 ∨ Real.cos β = -1 := by
    have h2 := Real.sin_sq_add_cos_sq β
    rw [hsin] at h2
    have : (Real.cos β - 1) * (Real.cos β + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  refine ⟨hsin, ⟨fun h1 => hpos.mp (by rw [← hc, h1]; linarith), fun hp => ?_⟩,
    ⟨fun h1 => hneg.mp (by rw [← hc, h1]; linarith), fun hp => ?_⟩⟩
  · rcases hcos with h1 | h1
    · exact h1
    · have := hpos.mpr hp; rw [← hc, h1] at this; linarith
  · rcases hcos with h1 | h1
    · have := hneg.mpr hp; rw [← hc, h1] at this; linarith
    · exact h1

/-- Positive energy, `β = 0`: the rest amplitude `ψ₀ = 1`, `p = m γ₀`, has `ψ₀ψ̃₀ = 1`. -/
theorem restAmplitude_beta (m : ℝ) :
    vec (m • basis 0) * 1 = m • ((1 : STA) * γ 0) ∧
      (1 : STA) * reverse 1 = (1 : ℝ) • (1 : STA) := by
  simp [γ]

/-- Negative energy, `β = π`: `ψ₀ = I`, `p = −m γ₀` solves `p ψ₀ = m ψ₀ γ₀`, and `ψ₀ψ̃₀ = −1`. -/
theorem negativeEnergy_amplitude (m : ℝ) :
    vec (-m • basis 0) * I = m • (I * γ 0) ∧ I * reverse I = (-1 : ℝ) • (1 : STA) := by
  refine ⟨?_, by rw [reverse_I, I_mul_I]; simp⟩
  rw [map_smul, smul_mul_assoc, ← γ, γ_mul_I, smul_neg, neg_smul, neg_neg]

/-- An amplitude with `β = π/2` is no massive plane wave: `ψ₀ = e^{Iπ/4}` admits no `p` with
`p ψ₀ = m ψ₀ γ₀`, `m > 0`. -/
theorem halfPi_not_planeWave {m : ℝ} (hm : 0 < m) (p : Spacetime) :
    vec p * expI (π / 4) ≠ m • (expI (π / 4) * γ 0) := by
  intro h
  obtain ⟨a, ha, -, -, -⟩ := planeWave_takabayasi hm (expI_mem_even _)
    (expI_ne_zero _) h
  rw [reverse_expI, expI_mul, show π / 4 + π / 4 = π / 2 by ring, expI] at ha
  obtain ⟨-, hb⟩ := scalar_pseudo_inj (a := Real.cos (π / 2)) (b := Real.sin (π / 2)) (a' := a)
    (b' := 0) (by rw [ha, zero_smul, add_zero])
  simp at hb

end Zitter
