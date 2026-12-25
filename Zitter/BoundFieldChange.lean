/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBandLevel

/-!
# Controlling the electric field of a local change
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

/-- A voltage change whose slope in inverse radius has magnitude at
most ρ, and which goes to zero at large radius. -/
structure FieldChange (ρ : ℝ) (H : ℝ → ℝ) : Prop where
  bound : ∀ r, 0 < r → |H r| ≤ ρ / r
  slope : ∀ r s, 0 < r → r ≤ s → |H r - H s| ≤ ρ * (1 / r - 1 / s)
  cont : ContinuousOn H (Ioi 0)

theorem FieldChange.neg (h : FieldChange ρ H) : FieldChange ρ (-H) := by
  refine ⟨fun r hr => ?_, fun r s hr i => ?_, h.cont.neg⟩
  · simpa using h.bound r hr
  simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (H s)]
  exact h.slope r s hr i

def mixField (x : I) (F G : ℝ → ℝ) (r : ℝ) :=
  (1 - (x : ℝ)) * F r + (x : ℝ) * G r

theorem FieldChange.mix (f : FieldChange ρ F) (g : FieldChange ρ G) (x : I) :
    FieldChange ρ (mixField x F G) := by
  have b (a c d : ℝ) (i : |a| ≤ d) (j : |c| ≤ d) :
      |(1 - (x : ℝ)) * a + (x : ℝ) * c| ≤ d := by
    have u := sub_nonneg.mpr x.property.2
    have v := x.property.1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg v]
    linarith only [mul_le_mul_of_nonneg_left i u,mul_le_mul_of_nonneg_left j v]
  refine ⟨fun r hr => b _ _ _ (f.bound _ hr) (g.bound _ hr),?_,?_⟩
  · intro r s hr i
    convert b _ _ _ (f.slope r s hr i) (g.slope r s hr i) using 2
    unfold mixField
    ring
  exact (continuousOn_const.mul f.cont).add (continuousOn_const.mul g.cont)

/-- Lower and upper electric bounds in finite differences. -/
theorem FieldChange.field (h : FieldChange ρ H) (q : ℝ) {s : ℝ} (hr : 0 < r) (w : r ≤ s) :
    let V := point q + H
    V s - V r ∈ Icc ((q - ρ) * (1 / r - 1 / s)) ((q + ρ) * (1 / r - 1 / s)) := by
  intro V
  have i := abs_le.mp (h.slope r s hr w)
  simp only [V,Pi.add_apply,point,mem_Icc,div_eq_mul_inv]
  simp only [div_eq_mul_inv] at i
  constructor <;> linarith only [i.1,i.2]

theorem FieldChange.band (h : FieldChange ρ H) (p : ρ < q) (u : q + ρ < 1) :
    ForceBand (q + ρ) (q - ρ) (point q + H) := by
  have c : ContinuousOn (point q) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ i => (mem_Ioi.mp i).ne')
  refine ⟨sub_pos.mpr p,u,?_,?_,c.add h.cont,?_⟩
  · intro r hr
    have i := abs_le.mp (h.bound _ hr)
    rw [← neg_div,div_le_iff₀ hr,le_div_iff₀ hr] at i
    rw [effective,Pi.add_apply,point,mul_add,neg_mul, mul_div_cancel₀ _ hr.ne']
    constructor <;> linarith only [i.1,i.2]
  · intro r hr s hs i
    have b := (h.field q hr i).2
    simp only [point,div_eq_mul_inv,Pi.add_apply] at b ⊢
    linarith only [b]
  intro r hr s hs i
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr p.le)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hr i))).trans (h.field q hr i).1)

theorem FieldChange.strict (h : FieldChange ρ H) (p : ρ < q) :
    StrictMonoOn (point q + H) (Ioi 0) := by
  intro r hr s hs i
  exact sub_pos.mp ((mul_pos (sub_pos.mpr p)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hr i))).trans_le (h.field q hr i.le).1)

end Zitter.BoundElectron
