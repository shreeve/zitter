/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertTwoP

/-!
# Hydrogen-like iron at the 2P (j=3/2) threshold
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


def twoPHigherLower : Witness where
  p :=
    [940610595733235433472, 641311710040711888896, 213318801131712643072,
     49070421860414578688, 8554967187854669824, 1171267171967709696, 93280030033719456,
     10723337030701544]
  q :=
    [235684550936476844032, 78977400869304483840, 14748362454446542848, 2916626929741186048,
     385736013803887936, 30837770218075532, 3546590544762541]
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

theorem twoPHigherLower_checked :
    verify twoPHigherLower (-1) (-2) 10000000000 359979170 45353420000
      (14999999999) 10000000000000000 0 = true := by decide +kernel

theorem twoPHigherLower_bound (h : Iron z) :
    4.535342 ≤ z * lengthAt (debye z) (-2) 0 := by
  have b := verify_absence (δ := 4.535342) (a := 14999999999 / 10000000000)
    twoPHigherLower_checked (z := z) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h.box.1 h.box.2 (by exact_mod_cast h.square.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  simpa using b

def twoPHigherUpper : Witness where
  p :=
    [1803673736059295105024, 1255717422920644952064, 422091712919421124608,
     97210928107956830208, 16945114234506024960, 2287645697711269888, 186560060067438912,
     18972698838442056]
  q :=
    [451937511175252541440, 157954149480865726464, 29282269649908019200,
     5724733618187823104, 759913394825453312, 61314603697613632, 6283794500719493]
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
  cuts := [512, 1024, 2048]

theorem twoPHigherUpper_checked :
    verify twoPHigherUpper (1) (-2) 10000000000 359979150 45353450000
      (15000000000) 10000000000000000 0 = true := by decide +kernel

theorem twoPHigherUpper_bound (h : Iron z) :
    z * lengthAt (debye z) (-2) 0 < 4.535345 := by
  have b := verify_binding (δ := 4.535345) twoPHigherUpper_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    h.box.1 h.box.2 (by exact_mod_cast h.square.1) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using b

end Cert

end Zitter.BoundElectron.Parity
