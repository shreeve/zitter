/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShieldDoublet

/-!
# Two energies distinguish three classes with arbitrary total charges
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- Energies include the rest energy, set to one. -/
def contrast (e E : ℝ) := E ^ 2 - e ^ 2 - (1 - e ^ 2) ^ 2

/-- The lowest levels in the two stretched Cartesian p subspaces. -/
def Doublet (V : ℝ → ℝ) (e E : ℝ) : Prop :=
  IsLeast (angularLevels 0 true V) e ∧ IsLeast (angularLevels 1 false V) E

theorem Doublet.unique (i : Doublet V e E) (j : Doublet V a b) :
    e = a ∧ E = b := ⟨i.1.unique j.1,i.2.unique j.2⟩

/-- A single sign distinguishes the three source classes. Neither the
charge nor any radius is an input to contrast. The positive measure μ,
point charge q and screening pair Z, ν may be chosen independently. -/
theorem doublet_sign (i : 0 < μ.real univ) (j : μ.real univ < 1)
    (m : μ ≠ singleShell (μ.real univ) 0) (p : 0 < q) (t : q < 1)
    (h : ν {0} = 0) (l : 0 < ν.real univ) (a : ν.real univ < Z) (u : Z < 1) :
    (∃ e E, Doublet (shells μ) e E ∧ contrast e E < 0) ∧
    (∃ e E, Doublet (shells (singleShell q 0)) e E ∧ contrast e E = 0) ∧
    (∃ e E, Doublet (shield Z ν) e E ∧ 0 < contrast e E) := by
  obtain ⟨x,X,x₁,x₂,_,_,_,b,c⟩ := cartesian_2p i j
  have w := single_total p.le 0
  obtain ⟨y,Y,y₁,y₂,_,_,_,_,d⟩ := cartesian_2p (μ := singleShell q 0)
    (by rwa [w]) (by rwa [w])
  obtain ⟨z,W,z₁,z₂,_,_,_,_,f⟩ := shield_2p h l a u
  exact ⟨⟨_,_,⟨x₁,x₂⟩,sub_neg.mpr (b.lt_of_ne (m ∘ c.mp))⟩,
    ⟨_,_,⟨y₁,y₂⟩,sub_eq_zero.mpr (d.mpr (by rw [w]))⟩,
    ⟨_,_,⟨z₁,z₂⟩,sub_pos.mpr f⟩⟩

theorem single_off_center {R : ℝ≥0} (r : 0 < R) (z : ℝ) : singleShell z R {0} = 0 := by
  simp [singleShell,r.ne']

/-- The three signs are realized even with a common charge z at infinity.
Use a positive shell, a point, or a stronger point with a negative shell.
The radius is arbitrary. -/
theorem doublet_sign_examples (p : 0 < z) (t : z < Z) (u : Z < 1)
    {R : ℝ≥0} (r : 0 < R) :
    (∃ e E, Doublet (shells (singleShell z R)) e E ∧ contrast e E < 0) ∧
    (∃ e E, Doublet (shells (singleShell z 0)) e E ∧ contrast e E = 0) ∧
    (∃ e E, Doublet (shield Z (singleShell (Z - z) R)) e E ∧ 0 < contrast e E) := by
  have a := single_total p.le R
  have b := single_total (sub_nonneg.mpr t.le) R
  refine doublet_sign (by rwa [a]) (by rw [a]; exact t.trans u) ?_ p (t.trans u)
    (single_off_center r _) (by rw [b]; exact sub_pos.mpr t) (by rw [b]; linarith) u
  intro e
  have h := single_off_center r z
  rw [e,a] at h
  simp [singleShell, p.not_ge] at h

/-- The two inverse problems have disjoint data even if both charges
are fit freely. -/
theorem no_positive_screen_match (i : 0 < μ.real univ) (j : μ.real univ < 1)
    (h : ν {0} = 0) (l : 0 < ν.real univ) (a : ν.real univ < Z) (u : Z < 1)
    (w : Doublet (shells μ) e E) : ¬ Doublet (shield Z ν) e E := by
  intro v
  obtain ⟨x,X,x₁,x₂,_,_,_,b,_⟩ := cartesian_2p i j
  obtain ⟨y,Y,y₁,y₂,_,_,_,_,c⟩ := shield_2p h l a u
  obtain ⟨rfl,rfl⟩ := w.unique ⟨x₁,x₂⟩
  obtain ⟨rfl,rfl⟩ := v.unique ⟨y₁,y₂⟩
  exact c.not_ge b

end Zitter.BoundElectron
