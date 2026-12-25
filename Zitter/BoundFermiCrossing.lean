/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermi
import Zitter.BoundCentralDensity

/-!
# Order and identifiability of Fermi sources
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r : ℝ}

theorem fermi_less (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) :
    fermiRadial u a c r < fermiRadial v b d r ↔ fermiInverse v b d r < fermiInverse u a c r := by
  rw [fermiRadial, fermiRadial, div_lt_div_iff₀ (fermiInverse_pos hu _ _ _)
    (fermiInverse_pos hv _ _ _)]
  exact mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)

/-- Higher diffuseness fixes the orientation of the crossing, independent
of the two radius parameters and without any small-size assumption. -/
theorem fermi_crosses (hz : 0 < z) (hb : 0 < b) (i : b ≤ a) (c d : ℝ) :
    Crosses (fermiSource z a c) (fermiSource z b d) := by
  have ha := hb.trans_le i
  have p := fermi_scale_pos hz ha c
  have q := fermi_scale_pos hz hb d
  rw [fermiSource, fermiSource, ite_eq_left ⟨hz, ha⟩, ite_eq_left ⟨hz, hb⟩]
  refine density_crossing (fermi_int p ha c) (fermi_int q hb d)
    (fun _ hr => (fermi_pos p a c hr).le) (fun _ hr => (fermi_pos q b d hr).le)
    ((fermi_norm hz ha c).trans (fermi_norm hz hb d).symm) ?_
  intro x y t hx xy yt l h
  exact ((fermi_less p q (hx.trans_le xy)).mpr
    (fermi_middle i hb q xy yt ((fermi_less p q hx).mp l)
      ((fermi_less p q ((hx.trans_le xy).trans_le yt)).mp h))).le

theorem fermi_unique (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) :
    fermiSource z a c = fermiSource z b d ↔ a = b ∧ c = d := by
  refine ⟨fun e => ?_, fun h => by rw [h.1, h.2]⟩
  have p := fermi_scale_pos hz ha c
  have q := fermi_scale_pos hz hb d
  rw [fermiSource, fermiSource, ite_eq_left ⟨hz, ha⟩, ite_eq_left ⟨hz, hb⟩] at e
  have v := shell_measure_eq (fermi_cont p a c) (fermi_cont q b d)
    (fermi_int p ha c) (fermi_int q hb d) (fun _ hr => (fermi_pos p a c hr).le)
    (fun _ hr => (fermi_pos q b d hr).le) e
  have h : EqOn (fermiInverse (fermiScale z a c) a c)
      (fermiInverse (fermiScale z b d) b d) (Ioi 0) := by
    intro r hr
    have w := mem_Ioi.mp hr
    have t := v hr
    unfold fermiRadial at t
    have s := (div_eq_div_iff (fermiInverse_pos p _ _ _).ne'
      (fermiInverse_pos q _ _ _).ne').mp t
    exact (mul_left_cancel₀ (sq_pos_of_pos w).ne' s).symm
  have u := fermiInverse_unique p q ha hb h
  exact ⟨u.1, u.2.1⟩

/-- The profile is centrally concentrated. In particular the sharp
uniform-ball comparison applies to every member of this family. -/
theorem fermi_central (hz : 0 < z) (ha : 0 < a) (c : ℝ) :
    Central (fermiSource z a c) := by
  have p := fermi_scale_pos hz ha c
  have n := fermi_int p ha c
  have q : ∀ r, 0 < r → 0 ≤ fermiRadial (fermiScale z a c) a c r :=
    fun _ hr => (fermi_pos p a c hr).le
  rw [fermiSource, ite_eq_left ⟨hz, ha⟩]
  have := shell_finite n q
  refine central_of_density (f := fun r => (fermiInverse (fermiScale z a c) a c r)⁻¹)
    ?_ ?_ ?_
  · intro r _ s _ h
    apply inv_anti₀ (fermiInverse_pos p _ _ _)
    unfold fermiInverse
    gcongr
  · intro R
    exact (n.mono_set Ioc_subset_Ioi_self).congr_fun
      (fun r _ => by rw [fermiRadial, div_eq_mul_inv, mul_comm]) measurableSet_Ioc
  intro R
  rw [shell_enclosed n q, show ({0} : Set ℝ≥0) = Iic 0 by ext; simp,
      shell_enclosed n q, NNReal.coe_zero, Ioc_self, setIntegral_empty, zero_add]
  exact setIntegral_congr_fun measurableSet_Ioc
    (fun r _ => by rw [fermiRadial, div_eq_mul_inv, mul_comm])

end Zitter.BoundElectron
