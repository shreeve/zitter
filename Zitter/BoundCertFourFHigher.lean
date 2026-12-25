/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertFourF

/-!
# Hydrogen-like iron at the 4F (j=7/2) threshold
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


def fourFHigherLower : Witness where
  p :=
    [942266309812840693760, 1410263315444368146432, 546500539603101220864,
     131384499971301343232, 23664879876988633088, 3377519594985436160, 353444446592391872,
     31397577215225392]
  q :=
    [117849768296600748032, 137297416153799114752, 17820744505428867072,
     4536571981326772736, 558830562102756032, 63315031615973552, 5436832118879293]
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
  cuts := [512]

theorem fourFHigherLower_checked :
    verify fourFHigherLower (-1) (-4) 10000000000 359979170 200615870000
      (34999999999) 10000000000000000 0 = true := by decide +kernel

theorem fourFHigherLower_bound (h : Iron z) :
    20.061587 ≤ z * lengthAt (debye z) (-4) 0 := by
  have b := verify_absence (δ := 20.061587) (a := 34999999999 / 10000000000)
    fourFHigherLower_checked (z := z) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h.box.1 h.box.2 (by exact_mod_cast h.square.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  simpa using b

def fourFHigherUpper : Witness where
  p :=
    [942268487858992185344, 1438970717947042463744, 555750745951505612800,
     130943868501584084992, 23537396210113052672, 3380333014843831296, 356328068160447488,
     31397577215225392]
  q :=
    [117849881811590021120, 140888494543721234432, 17785344958689853440,
     4342422891655003648, 602949139310495232, 58860151286437824, 5673275428978841]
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

theorem fourFHigherUpper_checked :
    verify fourFHigherUpper (1) (-4) 10000000000 359979150 200615900000
      (35000000000) 10000000000000000 0 = true := by decide +kernel

theorem fourFHigherUpper_bound (h : Iron z) :
    z * lengthAt (debye z) (-4) 0 < 20.06159 := by
  have b := verify_binding (δ := 20.06159) fourFHigherUpper_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    h.box.1 h.box.2 (by exact_mod_cast h.square.1) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using b

end Cert

end Zitter.BoundElectron.Parity
