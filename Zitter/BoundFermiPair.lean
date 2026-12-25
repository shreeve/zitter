/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiCrossing

/-!
# Two measurements distinguish all two-parameter Fermi sources
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r : ℝ}

variable {B : ℝ}

/-- A softer surface at unchanged (or lower) electron energy implies
a smaller g and a lower level for *every* heavier lepton. -/
theorem fermi_sign (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (hb : 0 < b) (i : b < a)
    (h : (orbital (fermiSource z a c) m).E ≤ (orbital (fermiSource z b d) m).E) :
    magneticG (fermiSource z a c) B m < magneticG (fermiSource z b d) B m ∧
      ∀ n, m < n →
        (orbital (fermiSource z a c) n).E - (orbital (fermiSource z b d) n).E <
          (orbital (fermiSource z a c) m).E - (orbital (fermiSource z b d) m).E := by
  have ha := hb.trans i
  have u := fermi_total hz ha c
  have v := fermi_total hz hb d
  have q := fermi_crosses hz hb i.le c d
  have l := q.magnetic hm hB (by rwa [u]) (by rwa [u]) (by rwa [v]) (by rwa [v]) h
  have e : fermiSource z a c ≠ fermiSource z b d :=
    fun t => i.ne ((fermi_unique hz ha hb).mp t).1.symm
  exact ⟨l.1.lt_of_ne (l.2.not.mpr e), fun _ j =>
    q.heavier hm j (by rwa [u]) (by rwa [u]) (by rwa [v]) (by rwa [v]) e h⟩

/-- The two Cartesian magnetic states and one 1s energy identify both
profile parameters. Subcritical charge, mass and the static model are
known. Both radius parameters may range over the entire real line. -/
theorem fermi_pair (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (ha : 0 < a) (hb : 0 < b) :
    ((orbital (fermiSource z a c) m).E = (orbital (fermiSource z b d) m).E ∧
      magneticG (fermiSource z a c) B m = magneticG (fermiSource z b d) B m) ↔
        a = b ∧ c = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; exact ⟨rfl, rfl⟩⟩
  have u := fermi_total hz ha c
  have v := fermi_total hz hb d
  apply (fermi_unique hz ha hb).mp
  rcases le_total b a with i|i
  · exact ((fermi_crosses hz hb i c d).magnetic hm hB
      (by rwa [u]) (by rwa [u]) (by rwa [v]) (by rwa [v]) h.1.le).2.mp h.2
  exact (((fermi_crosses hz ha i d c).magnetic hm hB
    (by rwa [v]) (by rwa [v]) (by rwa [u]) (by rwa [u]) h.1.ge).2.mp h.2.symm).symm

/-- Alternatively use two energies with distinct positive lepton masses.
Each mass is used with the same fixed physical charge profile. -/
theorem fermi_two_masses (hm : 0 < m) (i : m < n) (hz : 0 < z) (hu : z < 1)
    (ha : 0 < a) (hb : 0 < b) :
    ((orbital (fermiSource z a c) m).E = (orbital (fermiSource z b d) m).E ∧
      (orbital (fermiSource z a c) n).E = (orbital (fermiSource z b d) n).E) ↔
        a = b ∧ c = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; exact ⟨rfl, rfl⟩⟩
  have u := fermi_total hz ha c
  have v := fermi_total hz hb d
  apply (fermi_unique hz ha hb).mp
  rcases le_total b a with w|w
  · exact (fermi_crosses hz hb w c d).two_masses hm i
      (by rwa [u]) (by rwa [u]) (by rwa [v]) (by rwa [v]) h.1 h.2
  exact ((fermi_crosses hz ha w d c).two_masses hm i
    (by rwa [v]) (by rwa [v]) (by rwa [u]) (by rwa [u]) h.1.symm h.2.symm).symm

end Zitter.BoundElectron
