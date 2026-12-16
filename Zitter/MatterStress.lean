/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MaxwellStress

/-!
# Gauge-covariant matter stress from the matrix equation

In units ħ = c = 1 use kinetic momentum pⱼ = i ∂ⱼ − q Aⱼ. Indices
on A are lowered with η. The stress uses upper indices and need not be
symmetrized. Its trace and divergence suffice for a virial argument.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle

private abbrev Col := Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime
private abbrev Spinor := Spacetime → Col

/-- The four current matrices α⁰ = 1, αᵏ = γ⁰γᵏ. -/
def currentMatrix (i : Fin 4) : M := CorrelationCircle.B * γhatUp i

theorem current_entries (i : Fin 4) :
    currentMatrix i = ![(1 : M), A 0, A 1, A 2] i := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [currentMatrix, CorrelationCircle.B, A, standardCoeffs, γhatUp, γhat, η, Matrix.mul_apply,
      Fin.sum_univ_four]

theorem alpha_adjoint (i : Fin 4) (u v : Col) :
    star ((currentMatrix i).mulVec u) ⬝ᵥ v = star u ⬝ᵥ (currentMatrix i).mulVec v := by
  rw [current_entries]
  fin_cases i <;> simp [A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.one_apply] <;> ring

theorem beta_adjoint (u v : Col) :
    star (CorrelationCircle.B.mulVec u) ⬝ᵥ v = star u ⬝ᵥ CorrelationCircle.B.mulVec v := by
  simp [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem current_entry (i : Fin 4) (u : Col) :
    (star u ⬝ᵥ (currentMatrix i).mulVec u).re = waveCurrent u i := by
  rw [current_entries]
  fin_cases i <;> simp [waveCurrent]

/-- Covariant momentum acting on a commuting Dirac wave. -/
def kineticColumn (q : ℝ) (a : Pot) (ψ : Spinor) (j : Fin 4) (x : Spacetime) : Col :=
  Complex.I • firstD ψ j x - (q * η j * a x j) • ψ x

/-- Tᵢⱼ with both indices raised. The unsymmetrized matter part is
the real part of the gauge-covariant canonical tensor. -/
def matterStress (q : ℝ) (a : Pot) (ψ : Spinor) (i j : Fin 4) (x : Spacetime) : ℝ :=
  η j * (star (ψ x) ⬝ᵥ (currentMatrix i).mulVec (kineticColumn q a ψ j x)).re

variable {m q : ℝ} {a : Pot} {ψ : Spinor}

theorem contracted_equation (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (x : Spacetime) :
    ∑ i, (currentMatrix i).mulVec (kineticColumn q a ψ i x) =
      m • CorrelationCircle.B.mulVec (ψ x) := by
  obtain ⟨D, hd, e⟩ := eq x
  have E (i) : D i = firstD ψ i x := (hd i).unique (first_line hψ x i)
  have g (i) : η i • (γhatUp i).mulVec (ψ x) = (γhat i).mulVec (ψ x) := by
    rw [γhatUp, Matrix.smul_mulVec, smul_smul, η_mul_self, one_smul]
  have p (i) : (γhatUp i).mulVec (kineticColumn q a ψ i x) =
      Complex.I • (γhatUp i).mulVec (D i) - q • a x i • (γhat i).mulVec (ψ x) := by
    rw [kineticColumn, E, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      mul_right_comm q, mul_smul, mul_smul, g]
  simp only [currentMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sum, p,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [one_smul] at e
  rw [e, Matrix.mulVec_smul]

/-- On shell the matter trace is precisely m ψ̄ψ, including the
electromagnetic potential in the kinetic momentum. -/
theorem matter_trace (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (x : Spacetime) : ∑ i, η i * matterStress q a ψ i i x = m * scalarDensity (ψ x) := by
  simp only [matterStress, ← mul_assoc (η _) (η _), η_mul_self, one_mul,
    ← Complex.re_sum, ← dotProduct_sum, contracted_equation eq hψ]
  simp [scalarDensity, dotProduct_smul]

private def kineticSlope (q : ℝ) (a : Pot) (ψ : Spinor) (i j : Fin 4) (x : Spacetime) : Col :=
  Complex.I • secondD ψ i j x -
    ((q * η j * a x j) • firstD ψ i x + (q * η j * firstD a i x j) • ψ x)

private theorem kinetic_line (ha : Differentiable ℝ a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ)
    (x : Spacetime) (i j : Fin 4) :
    HasDerivAt (fun r : ℝ => kineticColumn q a ψ j (x + r • basis i))
      (kineticSlope q a ψ i j x) 0 := by
  have h := ((hasDerivAt_pi.mp (first_line ha x i) j).const_mul (q * η j)).smul
    (first_line (hψ.differentiable (by decide)) x i)
  simp only [zero_smul, add_zero] at h
  exact ((second_line hψ x i j).const_smul Complex.I).sub h

private def twice (q : ℝ) (a : Pot) (ψ : Spinor) (i j : Fin 4) (x : Spacetime) : Col :=
  Complex.I • kineticSlope q a ψ i j x - (q * η i * a x i) • kineticColumn q a ψ j x

private theorem commutator (hψ : ContDiff ℝ 2 ψ) (q : ℝ) (a : Pot)
    (x : Spacetime) (i j : Fin 4) :
    twice q a ψ i j x =
      twice q a ψ j i x + Complex.I • (q * strength a j i x) • ψ x := by
  unfold twice kineticSlope kineticColumn strength
  rw [second_swap hψ x j i]
  simp only [smul_sub, smul_add, smul_comm (_ : ℝ) Complex.I, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  module

theorem mulVec_line {u : ℝ → Col} {d : Col} (r : M) (h : HasDerivAt u d 0) :
    HasDerivAt (fun s => r.mulVec (u s)) (r.mulVec d) 0 := by
  rw [hasDerivAt_pi]
  exact fun j => HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.mp h i).const_mul (r j i)

theorem inner_line {u v : ℝ → Col} {d e : Col}
    (h : HasDerivAt u d 0) (k : HasDerivAt v e 0) :
    HasDerivAt (fun s => (star (u s) ⬝ᵥ v s).re)
      (star d ⬝ᵥ v 0 + star (u 0) ⬝ᵥ e).re 0 := by
  have b := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.mp h.star i).mul (hasDerivAt_pi.mp k i)
  simp only [Finset.sum_add_distrib] at b
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 b

private theorem twice_equation (eq : DiracMatrixA m 1 q a ψ)
    (ha : Differentiable ℝ a) (hψ : ContDiff ℝ 2 ψ) (x : Spacetime) (j : Fin 4) :
    ∑ i, (currentMatrix i).mulVec (twice q a ψ j i x) =
      m • CorrelationCircle.B.mulVec (kineticColumn q a ψ j x) := by
  have diff := hψ.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have l := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    mulVec_line (currentMatrix i) (kinetic_line ha hψ q x j i)
  have r := (mulVec_line CorrelationCircle.B (first_line diff x j)).const_smul m
  simp only [contracted_equation eq diff] at l
  have d := l.unique r
  simp only [twice, Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, d, contracted_equation eq diff]
  rw [kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  module

private theorem transported_equation (eq : DiracMatrixA m 1 q a ψ)
    (ha : Differentiable ℝ a) (hψ : ContDiff ℝ 2 ψ) (x : Spacetime) (j : Fin 4) :
    ∑ i, (currentMatrix i).mulVec (twice q a ψ i j x) =
      m • CorrelationCircle.B.mulVec (kineticColumn q a ψ j x) +
      Complex.I • ∑ i, (q * strength a j i x) • (currentMatrix i).mulVec (ψ x) := by
  have h (i) : (currentMatrix i).mulVec (twice q a ψ i j x) =
      (currentMatrix i).mulVec (twice q a ψ j i x) +
      Complex.I • (q * strength a j i x) • (currentMatrix i).mulVec (ψ x) := by
    rw [commutator hψ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, twice_equation eq ha hψ]

private def matterSlope (q : ℝ) (a : Pot) (ψ : Spinor) (x : Spacetime) (i j : Fin 4) : ℝ :=
  η j * (star (firstD ψ i x) ⬝ᵥ (currentMatrix i).mulVec (kineticColumn q a ψ j x) +
    star (ψ x) ⬝ᵥ (currentMatrix i).mulVec (kineticSlope q a ψ i j x)).re

private theorem matter_line (ha : Differentiable ℝ a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ)
    (x : Spacetime) (i j : Fin 4) :
    HasDerivAt (fun r : ℝ => matterStress q a ψ i j (x + r • basis i))
      (matterSlope q a ψ x i j) 0 := by
  have h := (inner_line (first_line (hψ.differentiable (by decide)) x i)
    (mulVec_line (currentMatrix i) (kinetic_line ha hψ q x i j))).const_mul (η j)
  simp only [zero_smul, add_zero] at h
  exact h

private theorem kinetic_product (u v d e : Col) (b : ℝ) (i : Fin 4) :
    star d ⬝ᵥ (currentMatrix i).mulVec v + star u ⬝ᵥ (currentMatrix i).mulVec e =
    star ((currentMatrix i).mulVec (Complex.I • d - b • u)) ⬝ᵥ (Complex.I • v) -
      star u ⬝ᵥ (Complex.I • (currentMatrix i).mulVec (Complex.I • e - b • v)) := by
  rw [alpha_adjoint]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, star_sub, star_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_sub, Complex.real_smul, smul_eq_mul,
    star_trivial, Complex.star_def, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

/-- The gain of matter stress is q Fʲₖ jᵏ. Both copies of the
potential in the covariant product cancel, leaving the commutator. -/
theorem matter_exchange (eq : DiracMatrixA m 1 q a ψ)
    (ha : Differentiable ℝ a) (hψ : ContDiff ℝ 2 ψ) (x : Spacetime) (j : Fin 4) :
    ∃ d : Spacetime,
      (∀ i, HasDerivAt (fun r : ℝ => matterStress q a ψ i j (x + r • basis i)) (d i) 0) ∧
      ∑ i, d i = η j * ∑ k, q * strength a j k x * waveCurrent (ψ x) k := by
  refine ⟨fun i => matterSlope q a ψ x i j, fun i => matter_line ha hψ q x i j, ?_⟩
  have e (i) : matterSlope q a ψ x i j =
      η j * (star ((currentMatrix i).mulVec (kineticColumn q a ψ i x)) ⬝ᵥ
        (Complex.I • kineticColumn q a ψ j x) -
        star (ψ x) ⬝ᵥ (Complex.I • (currentMatrix i).mulVec (twice q a ψ i j x))).re := by
    unfold matterSlope
    rw [kinetic_product _ _ _ _ (q * η i * a x i)]
    rfl
  simp only [e, ← Finset.mul_sum (a := η j), ← Complex.re_sum, Finset.sum_sub_distrib,
    ← sum_dotProduct, ← star_sum, ← dotProduct_sum, ← Finset.smul_sum,
    contracted_equation eq (hψ.differentiable (by decide)), transported_equation eq ha hψ]
  simp only [StarModule.star_smul, star_trivial, smul_add, smul_smul Complex.I Complex.I,
    Complex.I_mul_I, neg_smul, one_smul, dotProduct_add, dotProduct_neg, smul_dotProduct,
    dotProduct_smul, beta_adjoint, dotProduct_sum, Complex.real_smul, smul_eq_mul]
  simp [sub_eq_add_neg, Complex.re_sum, current_entry]

/-- A scalar density at either extreme forces a single β eigenspace. -/
theorem beta_extreme {u : Col} {b : ℝ} (hb : b = 1 ∨ b = -1)
    (h : scalarDensity u = b * waveCurrent u 0) :
    CorrelationCircle.B.mulVec u = b • u := by
  simp only [scalarDensity, waveCurrent, Matrix.cons_val_zero] at h
  rcases hb with rfl | rfl
  · have e : (u 2).re ^ 2 + (u 2).im ^ 2 + ((u 3).re ^ 2 + (u 3).im ^ 2) = 0 := by
      simp only [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] at h
      norm_num [Complex.mul_re] at h
      nlinarith
    have a : u 2 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
      (by simp only [Complex.zero_im]; nlinarith)
    have c : u 3 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
      (by simp only [Complex.zero_im]; nlinarith)
    funext i
    fin_cases i <;> simp [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, a, c]
  · have e : (u 0).re ^ 2 + (u 0).im ^ 2 + ((u 1).re ^ 2 + (u 1).im ^ 2) = 0 := by
      simp only [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] at h
      norm_num [Complex.mul_re] at h
      nlinarith
    have a : u 0 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
      (by simp only [Complex.zero_im]; nlinarith)
    have c : u 1 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
      (by simp only [Complex.zero_im]; nlinarith)
    funext i
    fin_cases i <;> simp [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, a, c]

private theorem same_block {u v : Col} {b : ℝ} (hb : b ≠ 0) (i : Fin 3)
    (hu : CorrelationCircle.B.mulVec u = b • u) (hv : CorrelationCircle.B.mulVec v = b • v) :
    star u ⬝ᵥ (currentMatrix i.succ).mulVec v = 0 := by
  have anti : CorrelationCircle.B.mulVec ((currentMatrix i.succ).mulVec v) =
      -(currentMatrix i.succ).mulVec (CorrelationCircle.B.mulVec v) := by
    rw [current_entries]
    fin_cases i <;> funext k <;> fin_cases k <;>
      simp [CorrelationCircle.B, A, standardCoeffs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> ring
  have e := beta_adjoint u ((currentMatrix i.succ).mulVec v)
  rw [hu, StarModule.star_smul, star_trivial, smul_dotProduct, anti, hv,
    Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul] at e
  have z := add_eq_zero_iff_eq_neg.mpr e
  rw [← two_mul] at z
  exact (smul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left two_ne_zero)).resolve_left hb

/-- With a fixed saturated scalar sign across one time slice, every
spatial component of the matter stress vanishes on that slice. -/
theorem pure_spatial_stress (hψ : Differentiable ℝ ψ) (q : ℝ) (a : Pot)
    (t b : ℝ) (hb : b = 1 ∨ b = -1)
    (hs : ∀ x, scalarDensity (ψ (slice t x)) = b * waveCurrent (ψ (slice t x)) 0)
    (i j : Fin 3) (x : Space) : matterStress q a ψ i.succ j.succ (slice t x) = 0 := by
  have h (y) := beta_extreme hb (hs y)
  have d := first_line hψ (slice t x) j.succ
  have e := mulVec_line CorrelationCircle.B d
  have v (r : ℝ) : CorrelationCircle.B.mulVec (ψ (slice t x + r • basis j.succ)) =
      b • ψ (slice t x + r • basis j.succ) := by
    rw [← slice_add_smul]
    exact h _
  simp only [v] at e
  have p : CorrelationCircle.B.mulVec (kineticColumn q a ψ j.succ (slice t x)) =
      b • kineticColumn q a ψ j.succ (slice t x) := by
    rw [kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      e.unique (d.const_smul b), h]
    module
  have b0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  rw [matterStress, same_block b0 i (h x) p, Complex.zero_re, mul_zero]


theorem smooth_kineticColumn (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ)
    (j : Fin 4) : ContDiff ℝ 1 (kineticColumn q a ψ j) := by
  have h : ContDiff ℝ 1 (firstD ψ j) :=
    (hψ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have c : ContDiff ℝ 1 (fun _ : Spacetime => Complex.I) := contDiff_const
  have d : ContDiff ℝ 1 (fun _ : Spacetime => q * η j) := contDiff_const
  have e : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  exact (c.smul h).sub ((d.mul (contDiff_pi.mp ha j)).smul e)

private theorem kinetic_twice (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ)
    (x : Spacetime) (k l : Fin 4) :
    kineticColumn q a (kineticColumn q a ψ l) k x = twice q a ψ k l x := by
  have h := (first_line ((smooth_kineticColumn ha hψ q l).differentiable one_ne_zero) x k).unique
    (kinetic_line (ha.differentiable one_ne_zero) hψ q x k l)
  rw [kineticColumn, h, twice]

/-- Applying the Dirac operator to a covariant momentum of the
wave gives a curvature source. This is the local identity behind
the matter energy-momentum exchange. -/
theorem dirac_transport (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (x : Spacetime) (j : Fin 4) :
    ∑ i, (currentMatrix i).mulVec (kineticColumn q a (kineticColumn q a ψ j) i x) =
      m • CorrelationCircle.B.mulVec (kineticColumn q a ψ j x) +
      Complex.I • ∑ i, (q * strength a j i x) • (currentMatrix i).mulVec (ψ x) := by
  simp only [kinetic_twice ha hψ]
  exact transported_equation eq (ha.differentiable one_ne_zero) hψ x j

/-- The commutator of two covariant momenta on any C² spinor.
No field equation enters. -/
theorem kinetic_commutator (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ)
    (x : Spacetime) (i j : Fin 4) :
    kineticColumn q a (kineticColumn q a ψ j) i x =
      kineticColumn q a (kineticColumn q a ψ i) j x +
        Complex.I • (q * strength a j i x) • ψ x := by
  rw [kinetic_twice ha hψ, kinetic_twice ha hψ, commutator hψ q a x i j]

end Zitter.SelfField
