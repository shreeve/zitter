/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertFiveG

/-!
# Hydrogen-like iron at the 5G (j=9/2) threshold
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


def fiveGHigherLower : Witness where
  p :=
    [942471335203693002752, 2249538669091193094144, 895110946227325894656,
     209624629610313187328, 36688806409214205952, 5151768531781695488, 535104692243848064,
     50050334880078224]
  q :=
    [94281281809335615488, 194002833243880816640, 21784953759746707456, 5634325932529664000,
     713064077516958208, 75504922897084096, 7060530313653615]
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

theorem fiveGHigherLower_checked :
    verify fiveGHigherLower (-1) (-5) 10000000000 359979170 318982030000
      (44999999999) 10000000000000000 0 = true := by decide +kernel

theorem fiveGHigherLower_bound (h : Iron z) :
    31.898203 ≤ z * lengthAt (debye z) (-5) 0 := by
  have b := verify_absence (δ := 31.898203) (a := 44999999999 / 10000000000)
    fiveGHigherLower_checked (z := z) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h.box.1 h.box.2 (by exact_mod_cast h.square.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  simpa using b

def fiveGHigherUpper : Witness where
  p :=
    [117809290401019559936, 280025488665520078848, 110329203375679242240,
     25546796884119670784, 4493788518393539584, 637026801416315392, 66930718808659008,
     6256291860009778]
  q :=
    [11785172873505054720, 24133735756028248064, 2605240685425681920, 682552606667229184,
     91885080043535488, 8929295286390363, 910118428513193]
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

theorem fiveGHigherUpper_checked :
    verify fiveGHigherUpper (1) (-5) 10000000000 359979150 318982060000
      (45000000000) 10000000000000000 0 = true := by decide +kernel

theorem fiveGHigherUpper_bound (h : Iron z) :
    z * lengthAt (debye z) (-5) 0 < 31.898206 := by
  have b := verify_binding (δ := 31.898206) fiveGHigherUpper_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    h.box.1 h.box.2 (by exact_mod_cast h.square.1) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using b

end Cert

end Zitter.BoundElectron.Parity
