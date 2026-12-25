/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySector

/-!
# The ordered discrete spectrum in the radial and Cartesian descriptions
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


def energyAt (k : ℝ) (V : ℝ → ℝ) (n : ℕ) := sInf {e | ∃ F, Mode k n e V F}

theorem Mode.value {n : ℕ} (h : Mode k n e V F) : energyAt k V n = e :=
  IsLeast.csInf_eq ⟨⟨F,h⟩,by
    rintro b ⟨G,g⟩
    exact (h.unique g).le⟩

theorem Ion.mode (v : Ion z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    ∃ F, Mode k n (energyAt k V n) V F := by
  obtain ⟨_,F,h⟩ := v.exists_mode hk n
  exact ⟨F,h.value.symm ▸ h⟩

theorem Ion.strict (v : Ion z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) :
    StrictMono (energyAt k V) := by
  intro n m l
  obtain ⟨_,h⟩ := v.mode hk n
  obtain ⟨_,g⟩ := v.mode hk m
  exact h.higher g l

theorem Ion.spectrum (v : Ion z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) :
    range (energyAt k V) = channelLevels k V ∩ Iio 1 := by
  ext e
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨_,h⟩ := v.mode hk n
    exact ⟨h.level,h.energy.2⟩
  rintro ⟨i,u⟩
  obtain ⟨_,h⟩ := v.launch hk ⟨(v.above_zero hk i).le,le_of_lt u⟩
  obtain ⟨n,g⟩ := h.sector v.toElectric i u
  exact ⟨n,g.value⟩

theorem Ion.cartesian (v : Ion z V Z) (l : ℕ) (flip : Bool) :
    range (energyAt (-signedMass flip (l+1)) V) = angularLevels l flip V ∩ Iio 1 := by
  have hk : -signedMass flip (l+1) ≤ -1 ∨ 1 ≤ -signedMass flip (l+1) := by
    cases flip <;> simp [signedMass]
  rw [v.spectrum hk]
  ext e
  constructor
  · rintro ⟨⟨b,P,Q,h,w⟩,i⟩
    have j := h.atomic w v.pos v.subcritical (abs_lt.mpr ⟨b,i⟩) v.box
    exact ⟨⟨b,P,Q,(partial_eigen _ _).mpr h,(partial_atomic _ _).mpr j⟩,i⟩
  rintro ⟨⟨b,P,Q,g,w⟩,i⟩
  have h := (partial_eigen _ _).mp g
  exact ⟨⟨b,P,Q,h,h.from_atomic ((partial_atomic _ _).mp w)⟩,i⟩

end Zitter.BoundElectron.Parity
