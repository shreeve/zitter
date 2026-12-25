/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertVerify
import Zitter.BoundPlasmaScaleCharge

/-!
# Second-shell estimates for coupling between 0.155 and 0.17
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


def floorB : Witness where
  p :=
    [890962187210159685632, 185133489511048801157120, 88828880013672713289728,
     24120939940573817602048, 4776058746559857164288, 735641831087298445312,
     68533396635839815680, 7388005409908040704]
  q :=
    [-61209487572702249091072, 16988019774275127869440, -1787996479987689717760,
     81249709478948962304, -1070726754189816960, -15674046342503614, -186872682351737]
  num :=
    [10002268381116211200000, -3077621040343449600000, 430866945648082944000,
     -35905578804006912000, 1951390152391680000, -70959641905152000, 1689515283456000,
     -24135932620800, 158789030400]
  den :=
    [10002268381116211200000, 6924647340772761600000, 2354380095862738944000,
     523195576858386432000, 85303626661693440000, 10856825211488256000, 1120148632931328000,
     96012739965542400, 6948290392243200, 428906814336000, 22706831347200, 1032128697600,
     40138338240, 1323241920, 36352800, 807840, 13770, 162, 1]
  nodes := []
  cuts := [512, 2048]

theorem floorB_checked :
    verify floorB (-1) (1) 10000000000 289000000 45134000000
      (-1) 10000000000000000 0 = true := by decide +kernel

def ceilingB : Witness where
  p :=
    [58891780206931165184, 27514935660213706752, 7183179022835947520, 1371053831340361728,
     181264884392169696, 21559755089013512]
  q :=
    [14745090852113223680, 1779705122686348032, 476672419180300160, 59959597051601488,
     7127548113901589]
  num :=
    [30006805143348633600000, -10002268381116211200000, 1538810520171724800000,
     -143622315216027648000, 8976394701001728000, -390278030478336000, 11826606984192000,
     -241359326208000, 3016991577600, -17643225600]
  den :=
    [30006805143348633600000, 20004536762232422400000, 6539944710729830400000,
     1395188204955697152000, 217998157024327680000, 26538906072526848000,
     2613680143506432000, 213361644367872000, 14668613050291200, 857813628672000,
     42890681433600, 1834895462400, 66897230400, 2058376320, 52509600, 1077120, 16830, 180,
     1]
  nodes := []
  cuts := [512]

theorem ceilingB_checked :
    verify ceilingB (1) (-2) 10000000000 240250000 45373000000
      (15000000000) 10000000000000000 0 = true := by decide +kernel

theorem bracketB (h : z ∈ Ioo (0 : ℝ) 1) (i : z ∈ Icc (0.155 : ℝ) 0.17) :
    4.5134 ≤ scaledLength z 1 0 ∧ scaledLength z (-2) 0 < 4.5373 := by
  have b := verify_absence (δ := 4.5134) (a := (-1) / 10000000000)
    floorB_checked (z := 0.17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  have u := verify_upper (δ := 4.5373) ceilingB_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    (.inr ⟨h.1,by norm_num⟩) h.2
    (by norm_num; linarith only [pow_le_pow_left₀ (by norm_num) i.1 2])
    (by norm_num) (by norm_num) (by norm_num)
  have c := (debye_charge_order (k := 1) (by norm_num) 0).antitoneOn h
    (show (0.17 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) i.2
  exact ⟨le_trans (by simpa [scaledLength] using b) c,by simpa [scaledLength] using u⟩

end Cert

end Zitter.BoundElectron.Parity
