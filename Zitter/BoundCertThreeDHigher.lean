/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertThreeD

/-!
# Hydrogen-like iron at the 3D (j=5/2) threshold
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


def threeDHigherLower : Witness where
  p :=
    [1827090163908944068608, 1708832098081587331072, 641518423270094667776,
     157486008040693530624, 28727883536745705472, 4071850418558424064, 416804626198963328,
     31388830421570964]
  q :=
    [304820407928065228800, 182616053597781917696, 32182859770647310336,
     6920958374070544384, 873553124683638912, 100739712964417632, 6963862775766705]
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

theorem threeDHigherLower_checked :
    verify threeDHigherLower (-1) (-3) 10000000000 359979170 109414730000
      (24999999999) 10000000000000000 0 = true := by decide +kernel

theorem threeDHigherLower_bound (h : Iron z) :
    10.941473 ≤ z * lengthAt (debye z) (-3) 0 := by
  have b := verify_absence (δ := 10.941473) (a := 24999999999 / 10000000000)
    threeDHigherLower_checked (z := z) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h.box.1 h.box.2 (by exact_mod_cast h.square.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  simpa using b

def threeDHigherUpper : Witness where
  p :=
    [1828000864190217846784, 1831012090781519314944, 677489217637542920192,
     160779107712419758080, 28770196103352053760, 4059244882581174784, 400899704060971456,
     32226395927093896]
  q :=
    [304972065415945191424, 202949034511424421888, 31343429673296973824,
     6850368184232326144, 915630317104777728, 92187553166737024, 7363356961241895]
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

theorem threeDHigherUpper_checked :
    verify threeDHigherUpper (1) (-3) 10000000000 359979150 109414760000
      (25000000000) 10000000000000000 0 = true := by decide +kernel

theorem threeDHigherUpper_bound (h : Iron z) :
    z * lengthAt (debye z) (-3) 0 < 10.941476 := by
  have b := verify_binding (δ := 10.941476) threeDHigherUpper_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    h.box.1 h.box.2 (by exact_mod_cast h.square.1) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using b

end Cert

end Zitter.BoundElectron.Parity
