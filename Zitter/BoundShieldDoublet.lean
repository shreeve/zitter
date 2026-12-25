/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShieldInterval

/-!
# A spectral sign test for spreading positive charge versus screening a point
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem Screened.cartesian_interval (v : Screened Z z V) (l : ℕ)
    (w : ¬ EqOn V (point Z) (Ioi 0)) :
    let k : ℝ := l + 1
    ∃ e E : ℝ, IsLeast (angularLevels l true V) e ∧
      IsLeast (angularLevels (l+1) false V) E ∧
      let q := circularCharge (k + 1) E
      q ∈ Ioo z Z ∧ 0 < e ∧ e < E ∧ E < 1 ∧
      pointGap z k < pointGap q k ∧ E - e ∈ Ioo (pointGap q k) (pointGap Z k) := by
  intro k
  have hk : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  obtain ⟨e,ei,a,_⟩ := v.minimum (Or.inr hk)
  obtain ⟨E,Ej,b,_⟩ := v.minimum (k := -(k+1)) (Or.inl (by linarith))
  have u := v.cartesian l true (E := e) (by simpa [signedMass,k] using a) ei
  have t := v.cartesian (l+1) false (E := E) (by simpa [signedMass,k] using b) Ej
  obtain ⟨p,_,h,_,i,j,x,y⟩ := v.spin_orbit hk w a b
  have d := single_total v.pos.le 0
  have o := (channel_minimum (singleShell Z 0) (Or.inr hk) (by rw [d]; exact v.pos)
    (by rw [d]; exact v.subcritical)).2.1.1
  exact ⟨e,E,u,t,p,o.trans h,by linarith only [i,j,x],Ej.2,j,x,y⟩

theorem point_p_branch (hz : 0 < z) (hu : z < 1) :
    0 < channelEnergy (singleShell z 0) 1 ∧ 1 < 2 * channelEnergy (singleShell z 0) 1 ^ 2 ∧
      root (z / 2) ^ 2 - channelEnergy (singleShell z 0) 1 ^ 2 =
        (1 - channelEnergy (singleShell z 0) 1 ^ 2) ^ 2 := by
  have t := single_total hz.le 0
  have i : 0 < (singleShell z 0).real univ := by rwa [t]
  have j : (singleShell z 0).real univ < 1 := by rwa [t]
  have a := (channel_minimum (singleShell z 0) (k := 1) (by norm_num) i j).2.1
  have b := p_doublet i j
  have c := b.2.2.2.mpr (by rw [t])
  rw [circular_point_energy (by norm_num : (1 : ℝ) ≤ 2) hz hu] at c
  exact ⟨a.1,b.2.1,c⟩

/-- Every nonzero exterior screening cloud gives a strict sign, opposite
to that of any extended purely positive spherical charge. The inputs are
only the measures, with 0 < cloud charge < Z < 1 and no atom at the center.
The stated energies come from the Cartesian Dirac equation. -/
theorem shield_2p (h : μ {0} = 0) (p : 0 < μ.real univ) (a : μ.real univ < Z) (u : Z < 1) :
    let V := shield Z μ
    ∃ e E : ℝ, IsLeast (angularLevels 0 true V) e ∧
      IsLeast (angularLevels 1 false V) E ∧
      0 < e ∧ e < E ∧ E < 1 ∧ 1 < 2 * e ^ 2 ∧ (1 - e ^ 2) ^ 2 < E ^ 2 - e ^ 2 := by
  intro V
  have v := shielded h a u
  have w : ¬ EqOn V (point Z) (Ioi 0) :=
    fun y => (shield_strict Z p one_pos).ne' (y (mem_Ioi.mpr one_pos))
  obtain ⟨e,ei,i,_⟩ := v.minimum (k := 1) (by norm_num)
  obtain ⟨E,Ej,j,_⟩ := v.minimum (k := -2) (by norm_num)
  have x := v.cartesian 0 true (E := e) (by simpa [signedMass] using i) ei
  have y := v.cartesian 1 false (E := E) (by norm_num [signedMass]; exact j) Ej
  have d := v.spin_orbit le_rfl w i (E := E) (by norm_num; exact j)
  dsimp only at d
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at d
  obtain ⟨I,t,b,c,l,r,s,_⟩ := d
  obtain ⟨bp,bu,_⟩ := point_p_branch v.pos u
  have ep := bp.trans b
  have q := v.tail.trans I.1
  have z := point_p_branch q (I.2.trans u)
  have f : 1 < 2 * e ^ 2 := by linarith only [bu,pow_lt_pow_left₀ b bp.le (by decide : 2 ≠ 0)]
  refine ⟨e,E,x,y,ep,by linarith only [l,r,s],Ej.2,f,?_⟩
  have u₀ := pow_lt_pow_left₀ c ep.le (by decide : (2 : ℕ) ≠ 0)
  have o := pow_lt_pow_left₀ (by linarith only [u₀] :
    2 * e ^ 2 - 1 < 2 * channelEnergy (singleShell (circularCharge 2 E) 0) 1 ^ 2 - 1)
    (sub_nonneg.mpr f.le) (by decide : (2 : ℕ) ≠ 0)
  have w₀ := z.2.2
  rw [← t] at w₀
  linarith only [w₀,o]

end Zitter.BoundElectron
