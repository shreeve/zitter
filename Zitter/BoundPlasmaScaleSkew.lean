/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleField

/-!
# An exact differential equation for the scaled determinant
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}

variable {S : ℝ → ℝ}


theorem Dilation.skew_step (h : Dilation S k u v a b F G) (hx : 0 < x) :
    HasDerivAt (skew k u v a b F G) (gain S u v a b x *
      (small k F (a * x) * small k G (b * x))) x := by
  have i := mul_pos h.left_pos hx
  have j := mul_pos h.right_pos hx
  have p := (h.first.channel.upper _ i).comp x ((hasDerivAt_id' x).const_mul a)
  have q := (h.first.channel.lower _ i).comp x ((hasDerivAt_id' x).const_mul a)
  have l := (h.second.channel.upper _ j).comp x ((hasDerivAt_id' x).const_mul b)
  have w := (h.second.channel.lower _ j).comp x ((hasDerivAt_id' x).const_mul b)
  refine (((p.const_mul u).mul w).sub ((l.const_mul v).mul q)).congr_deriv ?_
  simp only [Function.comp_apply,scaledField,mul_div_cancel_left₀ _ h.left_pos.ne',
    mul_div_cancel_left₀ _ h.right_pos.ne',gain,mul_one]
  have ha := h.left_pos
  have hb := h.right_pos
  field_simp
  ring

theorem dilate_zero (ha : 0 < a) :
    Tendsto (fun x => a * x) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul a
  filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos ha (mem_Ioi.mp hx)

theorem Dilation.left_limit (h : Dilation S k u v a b F G) :
    Tendsto (skew k u v a b F G) (𝓝[>] 0) (𝓝 0) := by
  have c := dilate_zero h.left_pos
  have d := dilate_zero h.right_pos
  simpa [skew] using! (((h.first.leftP.comp c).const_mul u).mul
    (h.second.leftQ.comp d)).sub (((h.second.leftP.comp d).const_mul v).mul
      (h.first.leftQ.comp c))

end Zitter.BoundElectron.Parity
