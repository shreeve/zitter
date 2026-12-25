import Std

/- Each statement uses rational bounds. The experiment, geometry, and
   independence of the proposed parameter choices are external inputs. -/
namespace Route27

-- 4 kHz, 0.76 J, 90% duty, 90% yield, 90% aperture, 5 sr, 50% optics.
-- Treat the upper bound on the fraction of 4π as a hypothesis.
private theorem threeLosses (f : Rat) (angle : f ≤ 398/1000) :
    4000 * (76/100) * (9/10)^3 * f * (1/2) < 442 := by grind
#print axioms threeLosses

-- With 91% gas transmission, 62% mirror, and two more 90% factors,
-- even the outward-rounded acceptance forces more than 4963 Hz.
private theorem minimumRate (hz f : Rat) (rate : 0 ≤ hz)
    (angle : f ≤ 39788736/100000000)
    (target : 500 ≤ hz * f * (76/100) * (9/10)^5 * (91/100) * (62/100)) :
    4963 < hz := by
  have h := Rat.mul_le_mul_of_nonneg_left angle rate
  grind
#print axioms minimumRate

private theorem smallMargin (f : Rat)
    (lo : 39788735/100000000 ≤ f) (hi : f ≤ 39788736/100000000) :
    let p := 5000 * f * (76/100) * (9/10)^5 * (91/100) * (62/100)
    500 < p ∧ p * (99/100) < 500 := by
  dsimp
  grind
#print axioms smallMargin

-- An averaged 4500 shots/s means at least 1/9 J per actual shot.
private theorem interface (joules : Rat) :
    500 ≤ 4500 * joules ↔ 1/9 ≤ joules := by grind
#print axioms interface

-- Keep the stored train, recycled capacitor energy, and optical output distinct.
private theorem ledger (stored returned charger line delivered : Rat) :
    (charger - (stored - returned)) + (stored - returned - line) +
      (line - delivered) + delivered = charger := by grind
#print axioms ledger

-- 25 J times 4500 shots/s. Even a 95% charger at 100 kW needs this return.
private theorem returnFloor (returned : Rat)
    (budget : 4500 * (25 - returned) ≤ 100000 * (95/100)) :
    35/9 ≤ returned := by grind
#print axioms returnFloor

-- Conservative integrated IF test. Delivered energy is bounded bin by bin.
private theorem binSum (lo energy hi extraLo extra extraHi : Rat)
    (a : lo ≤ energy) (b : energy ≤ hi)
    (c : extraLo ≤ extra) (d : extra ≤ extraHi) :
    lo + extraLo ≤ energy + extra ∧ energy + extra ≤ hi + extraHi := by grind
#print axioms binSum

-- Rounded outwards from 0.1119378219 J delivered per shot. No frequency
-- can close the gap if charging 24.919 J/shot from at most 95 kW.
private theorem chargerBound (shots power : Rat)
    (supply : (24919/1000) * shots ≤ 95000)
    (output : power ≤ (111938/1000000) * shots) :
    power < 427 := by grind
#print axioms chargerBound

-- Average net energy density over the actual 4.5 sr opening in mJ/sr.
-- No 4π extrapolation. Bound the threshold on both sides in each case.
private theorem acceptedFive (m : Rat) :
    let power := 4500 * (9/2) * (m/1000) * (457002/1000000)
    (500 ≤ power → 5402/100 < m) ∧ (5403/100 ≤ m → 500 ≤ power) := by
  dsimp
  grind
#print axioms acceptedFive

private theorem acceptedSix (m : Rat) :
    let power := 5400 * (9/2) * (m/1000) * (457002/1000000)
    (500 ≤ power → 4502/100 < m) ∧ (4503/100 ≤ m → 500 ≤ power) := by
  dsimp
  grind
#print axioms acceptedSix

-- At unchanged total diode signal, a different spectral partition changes
-- the inferred watts. This is sensitivity, not a claim of calibration error.
private theorem partition (baseline revised : Rat)
    (upper : baseline ≤ 504) (scaling : 69 * revised = 68 * baseline) :
    revised < 500 := by grind
#print axioms partition

end Route27
