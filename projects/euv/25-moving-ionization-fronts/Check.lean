import Std

/- Swept planar ionization front. Inputs and scope are documented in this directory. -/
namespace Route25
-- For fixed phase index, density, intensity and duration, eliminate the group delay.
private theorem tradeoff (R B slip cost scale : Rat)
    (ion : R * slip = cost) (width : B = scale * slip) :
    R * B = cost * scale := by grind
#print axioms tradeoff

private theorem lowerBound (R B : Rat) (energy : 0 ≤ R)
    (narrow : B ≤ 2 / 100) (product : 185 / 100 ≤ R * B) :
    925 / 10 ≤ R := by
  have bound := Rat.mul_le_mul_of_nonneg_left narrow energy
  grind
#print axioms lowerBound

private theorem dispersion : (1 + (1216 / 8000 : Rat)^2) /
    (1 - (1216 / 8000 : Rat)^2) < 1048/1000 := by decide +kernel
#print axioms dispersion

private theorem ceiling (probe pump delivered : Rat)
    (cost : (281/2) * probe ≤ pump) (input : probe + pump ≤ 100000)
    (transfer : delivered ≤ probe / 2) : delivered < 35336/100 := by grind
#print axioms ceiling

private theorem refinedCeiling (probe pump delivered : Rat)
    (cost : (140508/1000) * probe ≤ pump) (input : probe + pump ≤ 100000)
    (transfer : delivered ≤ probe / 2) : delivered < 35334/100 := by grind
#print axioms refinedCeiling

private theorem check (probe ionization inBand : Rat)
    (cost : 157 * probe ≤ ionization) (conversion : inBand ≤ probe)
    (delivery : 500 ≤ inBand / 2) : 158000 ≤ probe + ionization := by grind
#print axioms check
end Route25
