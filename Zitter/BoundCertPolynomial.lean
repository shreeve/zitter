/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertReach

/-!
# Verifying a univariate inequality with integer arithmetic
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}

namespace Cert


/-- Ascending integer coefficients, evaluated by Horner's rule. -/
abbrev Pol := List ℤ

def val : Pol → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * val p x

def plus : Pol → Pol → Pol
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

def times (a : ℤ) (p : Pol) : Pol := p.map (a * ·)

def prod : Pol → Pol → Pol
  | [], _ => []
  | a :: p, q => plus (times a q) (0 :: prod p q)

def grad : Pol → Pol
  | [] => []
  | _ :: p => plus p (0 :: grad p)

def translate : Pol → Pol
  | [] => []
  | a :: p =>
    let q := translate p
    plus q (a :: q)

theorem val_plus (p q : Pol) (x : ℝ) :
    val (plus p q) x = val p x + val q x := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q =>
      rw [plus,val,ih,val,val,Int.cast_add]
      ring

theorem val_times (a : ℤ) (p : Pol) (x : ℝ) :
    val (times a p) x = a * val p x := by
  induction p with
  | nil => simp [times,val]
  | cons b p ih =>
    change val (a * b :: times a p) x = _
    rw [val,ih,val,Int.cast_mul]
    ring

theorem val_prod (p q : Pol) (x : ℝ) : val (prod p q) x = val p x * val q x := by
  induction p with
  | nil => simp [prod,val]
  | cons a p ih =>
    rw [prod,val_plus,val_times,val,ih,val,Int.cast_zero]
    ring

theorem val_translate (p : Pol) (x : ℝ) : val (translate p) x = val p (x + 1) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [translate,val_plus,val,val,ih]
    ring

theorem val_grad (p : Pol) (x : ℝ) : HasDerivAt (val p) (val (grad p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have d := ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)
    rw [grad,val_plus,val,Int.cast_zero,zero_add]
    exact d.congr_deriv (by rw [one_mul])

theorem val_cont (p : Pol) : Continuous (val p) :=
  continuous_iff_continuousAt.mpr (fun x => (val_grad p x).continuousAt)

end Cert

end Zitter.BoundElectron.Parity
