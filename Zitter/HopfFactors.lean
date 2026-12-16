/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfForm

/-!
# Every homogeneous form is a product of raising factors

Each finite root r contributes η−rξ. The remaining positions
are copies of ξ. The leading coefficient accounts for the zero
polynomial as well.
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

open Polynomial
variable {p p' : Polynomial ℂ}

private theorem product_append (L M : List (ℂ × ℂ)) (x : Spacetime) :
    hopfProduct (L ++ M) x = hopfProduct L x * hopfProduct M x := by
  simp [hopfProduct]

private theorem product_roots (L : List ℂ) (hx : hopfU x ≠ 0) :
    hopfProduct (L.map fun r => (-r,1)) x =
      hopfU x ^ L.length * (L.map (hopfRatio x - ·)).prod := by
  induction L with
  | nil => simp [hopfProduct]
  | cons r L ih =>
    have a : hopfLinear (-r) 1 x = hopfU x * (hopfRatio x - r) := by
      rw [hopfLinear, hopfRatio, mul_sub, mul_div_cancel₀ _ hx]
      ring
    rw [List.map_cons, hopfProduct_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ]
    change hopfLinear (-r) 1 x * _ = _
    rw [a]
    ring

theorem hopfForm_factors (hp : p.natDegree ≤ k) :
    ∃ L : List (ℂ × ℂ), L.length = k ∧ ∀ x : Spacetime,
      hopfForm k p x = p.leadingCoeff * hopfProduct L x := by
  let roots := p.roots.toList
  let L := List.replicate (k-p.natDegree) ((1,0) : ℂ × ℂ) ++ roots.map fun r => (-r,1)
  have e : roots.length = p.natDegree := by
    rw [(IsAlgClosed.splits p).natDegree_eq_card_roots, Multiset.length_toList]
  refine ⟨L, ?_, fun x => ?_⟩
  · simp only [L, List.length_append, List.length_replicate, List.length_map, e,
      Nat.sub_add_cancel hp]
  have d : Continuous (fun x => p.leadingCoeff * hopfProduct L x) :=
    continuous_const.mul (hopfProduct_smooth L).continuous
  apply off_axis_ext (t := x 0) (hopfForm_smooth k p).continuous d _ rfl
  intro w _ hx
  have b : (roots.map (hopfRatio w - ·)).prod = (p.roots.map (hopfRatio w - ·)).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  unfold L
  rw [hopfForm_apply hp hx, (IsAlgClosed.splits p).eval_eq_prod_roots, product_append,
    hopfProduct_U, product_roots _ hx, b, e,
    ← mul_assoc (hopfU w ^ (k - p.natDegree)) (hopfU w ^ p.natDegree), ← pow_add,
    Nat.sub_add_cancel hp]
  ring

end Zitter.SelfField
