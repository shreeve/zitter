/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MatterStress
import Zitter.Recurrent

/-!
# Total energy of a recurrent Maxwell–Dirac field

Combine the opposite local exchanges, the two trace calculations and
the sine-window virial theorem. The field equations, regularity, decay
and return of the momentum density are the only inputs to the identity.
No spectral sign, pointwise positivity or normalization is assumed.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory Set

private abbrev Pot := Spacetime → Spacetime
private abbrev Spinor := Spacetime → Fin 4 → ℂ

/-- Total classical stress-energy, with two upper indices, in ħ = c = 1 units. -/
def totalStress (q : ℝ) (a : Pot) (ψ : Spinor) : Tensor := fun i j t x =>
  matterStress q a ψ i j (slice t x) + radiationStress a i j (slice t x)

variable {m q P : ℝ} {a : Pot} {ψ : Spinor}

/-- The electromagnetic trace vanishes in four dimensions. The trace
of the matter tensor uses the equation, including its potential term. -/
theorem coupled_trace (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (t : ℝ) (x : Space) :
    totalStress q a ψ 0 0 t x - ∑ k : Fin 3, totalStress q a ψ k.succ k.succ t x =
      m * scalarDensity (ψ (slice t x)) := by
  have d := matter_trace eq hψ (slice t x)
  have e := radiation_trace a (slice t x)
  simp only [totalStress, Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  simp only [Fin.sum_univ_four, η, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_mul, neg_mul] at d e
  linarith

private theorem time_line {f : Spacetime → ℝ}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Space => f (slice z.1 z.2))) (t : ℝ) (x : Space) :
    HasDerivAt (fun r : ℝ => f (slice t x + r • basis 0))
      (dt (fun s y => f (slice s y)) t x) 0 := by
  have l : HasDerivAt (fun r : ℝ => (t+r, x)) ((1 : ℝ), (0 : Space)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add t).prodMk (hasDerivAt_const 0 x)
  have he (r : ℝ) : slice (t+r) x = slice t x + r • basis 0 := by
    ext i
    fin_cases i <;> simp [slice, basis]
  have h := ((hf.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 l (by simp)
  simpa only [Function.comp_def, he] using! h

private theorem space_line {f : Spacetime → ℝ}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Space => f (slice z.1 z.2))) (t : ℝ) (x : Space)
    (i : Fin 3) : HasDerivAt (fun r : ℝ => f (slice t x + r • basis i.succ))
      (pd (fun y => f (slice t y)) i x) 0 := by
  have l : HasDerivAt (fun r : ℝ => x + r • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Space)).const_add x
  have diff : Differentiable ℝ (fun y => f (slice t y)) :=
    (hf.comp (contDiff_prodMk_right t)).differentiable one_ne_zero
  have h := (diff x).hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
  simpa only [Function.comp_def, slice_add_smul] using! h

/-- Conservation follows from the two C² field equations. Only the
regularity part of the tensor hypotheses is needed locally. -/
theorem coupled_conserved (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (smooth : ∀ i j, ContDiff ℝ 1 (fun z : ℝ × Space => totalStress q a ψ i j z.1 z.2)) :
    Conserved (totalStress q a ψ) := by
  intro j t x
  obtain ⟨d, hd, ed⟩ := matter_exchange eq (ha.differentiable (by decide)) hψ (slice t x) j
  obtain ⟨e, he, ee⟩ := radiation_exchange src ha (slice t x) j
  let f (i) (z) := matterStress q a ψ i j z + radiationStress a i j z
  have dt' : dt (totalStress q a ψ 0 j) t x = d 0 + e 0 :=
    (time_line (f := f 0) (smooth _ _) t x).unique ((hd 0).add (he 0))
  have pd' (k : Fin 3) : pd (totalStress q a ψ k.succ j t) k x = d k.succ + e k.succ :=
    (space_line (f := f k.succ) (smooth _ _) t x k).unique ((hd _).add (he _))
  simp only [dt', pd', Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  rw [Fin.sum_univ_four] at ed ee
  linarith

/-- The energy times elapsed time equals the bare mass times the
space-time integral of the Dirac scalar. Return is imposed on total
momentum density only. Neither the wave nor the potential has to return. -/
theorem recurrent_energy (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x) :
    P * (∫ x, totalStress q a ψ 0 0 0 x) =
      m * ∫ z, scalarDensity (ψ (slice z.1 z.2)) ∂slab P := by
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  have tr := recurrent_trace hd hc hp ret (s := fun z => m * scalarDensity (ψ (slice z.1 z.2)))
    (coupled_trace eq (hψ.differentiable (by decide)))
  rw [integral_const_mul] at tr
  exact tr.symm

/-- At zero bare mass the signed total energy of a returning
configuration is zero at every nonnegative time. This does not exclude
fields with compensating positive and negative energies. -/
theorem massless_recurrent (eq : DiracMatrixA 0 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, totalStress q a ψ 0 0 t x) = 0 := by
  have h := recurrent_energy eq src ha hψ hd hp ret
  rw [zero_mul] at h
  rw [decaying_energy hd (coupled_conserved eq src ha hψ fun i j => (hd i j).smooth) ht]
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

/-- If the current is lightlike almost everywhere during a return,
then even at nonzero bare mass the signed total energy vanishes. A null
streamline on a set of volume zero does not meet this hypothesis. -/
theorem null_recurrent (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (null : ∀ᵐ z ∂slab P, Q (waveCurrent (ψ (slice z.1 z.2))) = 0) :
    (∫ x, totalStress q a ψ 0 0 0 x) = 0 := by
  have h := recurrent_energy eq src ha hψ hd hp ret
  have he : (fun z : ℝ × Space => scalarDensity (ψ (slice z.1 z.2))) =ᵐ[slab P] 0 := by
    filter_upwards [null] with z hz
    rw [current_square] at hz
    exact sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hz).1
  simp only [integral_congr_ae he, Pi.zero_apply, integral_zero, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

end Zitter.SelfField
