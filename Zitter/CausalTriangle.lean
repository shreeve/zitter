/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LoopCoordinates

/-!
# One numerator on both energy contours

Use the unique complex-linear extension of the real Pauli projection.
Its real part is the previous readout. The polynomial continued to
imaginary energy is checked against the actual shifted matrix product.
-/

noncomputable section
namespace Zitter.Causal
open Complex Vertex

variable {n : ℕ}

def project (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    (Fin 4 → SpinMatrix n) →ₗ[ℂ] ℂ :=
  Module.Dual.extendRCLike (readShell G m p k)

theorem project_real (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime)
    (X : Fin 4 → SpinMatrix n) :
    (project G m p k X).re = readShell G m p k X :=
  Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) (readShell G m p k) X

theorem contract_complex (G : Fin 4 → SpinMatrix n) (s : ℂ) (X : SpinMatrix n) :
    contract G (s • X) = s • contract G X := by
  change (∑ i, η i • (G i * (s • X) * G i)) = s • ∑ i, η i • (G i * X * G i)
  simp only [mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- Energy z measured from the real shift c. -/
def timePoly (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime) (q : Space) (z : ℂ) :=
  project G m p k (fun i =>
    contract G ((fermion G m (k-c) - slash G (four 0 q) - z • G 0) * G i *
      (fermion G m (p-c) - slash G (four 0 q) - z • G 0)))

private theorem expansion (G : Fin 4 → SpinMatrix n) (A B : SpinMatrix n) (z : ℂ) :
    (fun i => contract G ((A - z • G 0) * G i * (B - z • G 0))) =
      (fun i => contract G (A * G i * B)) +
      z • (fun i => -contract G (G 0 * G i * B) - contract G (A * G i * G 0)) +
      z^2 • (fun i => contract G (G 0 * G i * G 0)) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    map_sub, contract_complex, smul_sub, smul_neg, smul_smul, sq]
  abel

theorem time_quadratic (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime) (q : Space) :
    ∃ a b d : ℂ, ∀ z, timePoly G m p k c q z = a + b * z + d * z^2 := by
  let A := fermion G m (k-c) - slash G (four 0 q)
  let B := fermion G m (p-c) - slash G (four 0 q)
  refine ⟨project G m p k (fun i => contract G (A * G i * B)),
    project G m p k (fun i => -contract G (G 0 * G i * B) - contract G (A * G i * G 0)),
    project G m p k (fun i => contract G (G 0 * G i * G 0)), ?_⟩
  intro z
  rw [timePoly, expansion G A B, map_add, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, mul_comm z, mul_comm (z^2)]

private theorem slash_time (G : Fin 4 → SpinMatrix n) (x : ℝ) (q : Space) :
    slash G (four x q) = slash G (four 0 q) + (x : ℂ) • G 0 := by
  simp only [slash, Fin.sum_univ_four, four, η, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_mul, zero_smul, zero_add, Complex.coe_smul]
  abel

theorem real_time (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime) (q : Space) (x : ℝ) :
    timePoly G m p k c q x = project G m p k (triangle G m p k (c + four x q)) := by
  have e (s : Spacetime) : fermion G m (s-(c+four x q)) =
      fermion G m (s-c) - slash G (four 0 q) - (x : ℂ) • G 0 := by
    rw [← sub_sub, fermion, slash_sub, slash_time, fermion]
    abel
  unfold timePoly triangle photonNumerator
  simp only [e]

private theorem imaginary_slash (G : Fin 4 → SpinMatrix n) (y : ℝ) (q : Space) :
    wickSlash G (point y q) = slash G (four 0 q) + (y*I) • G 0 := by
  simp [wickSlash, wickAxis, point, four, slash, Fin.sum_univ_four, η, mul_smul]
  abel

theorem imaginary_time (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime)
    (q : Space) (y : ℝ) :
    timePoly G m p k c q (y*I) = project G m p k (wickTriangle G m p k c (point y q)) := by
  unfold timePoly wickTriangle
  simp only [imaginary_slash, sub_sub]

end Zitter.Causal
