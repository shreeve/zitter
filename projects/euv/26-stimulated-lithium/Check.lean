import Std

/- Conditional rational identities and inequalities. The plasma inputs are in README.md. -/
namespace Route26

-- U=2p, L=1s. In thermal balance Qup ≤ 3 Qdown. Even an
-- additional positive radiative drain rules out U ≥ 3 L at steady state.
private theorem thermal (u l up down loss : Rat)
    (pop : 0 ≤ l) (rate : 0 ≤ down) (balance : up ≤ 3 * down)
    (decay : 0 < loss) (steady : up * l = down * u + loss) :
    u < 3 * l := by
  have h := Rat.mul_le_mul_of_nonneg_right balance pop
  apply Classical.byContradiction
  intro bad
  have h' := Rat.mul_le_mul_of_nonneg_left (show 3 * l ≤ u by grind) rate
  grind
#print axioms thermal

-- Eliminate total recombination R from a two-level plus continuum balance.
private theorem recycle (b R ground upper spontaneous extra : Rat)
    (conserve : R = ground + upper)
    (balance : b * R = upper + spontaneous + extra) :
    b * ground = (1-b) * upper + spontaneous + extra := by grind
#print axioms recycle

-- At inversion, if ionization per upper ion is ≥4 times the lower rate,
-- at least 12 upper ions are lost per ground-state ion lost.
private theorem branch (b ground upper spontaneous extra : Rat)
    (positive : 0 ≤ ground) (rate : 12 * ground ≤ upper)
    (frac : b ≤ 1) (loss : 0 < spontaneous) (net : 0 ≤ extra)
    (balance : b * ground = (1-b) * upper + spontaneous + extra) :
    12/13 < b := by
  have h := Rat.mul_le_mul_of_nonneg_left rate (show 0 ≤ 1-b by grind)
  apply Classical.byContradiction
  intro bad
  have h' := Rat.mul_le_mul_of_nonneg_right (show b ≤ 12/13 by grind) positive
  grind
#print axioms branch

-- Even perfect return to 2p needs ground clearing faster than 3 A.
private theorem clearing (u l A I : Rat) (aPos : 0 < A) (lPos : 0 < l)
    (gain : 3*l < u) (replacement : A*u ≤ I*l) : 3*A < I := by
  have h := Rat.mul_lt_mul_of_pos_left gain aPos
  apply Classical.byContradiction
  intro bad
  have h' := Rat.mul_le_mul_of_nonneg_right (show I ≤ 3*A by grind)
    (show 0 ≤ l by grind)
  grind
#print axioms clearing

-- Count stimulated transitions only until transparency, without refill.
private theorem extraction (u l photons : Rat)
    (remaining : 3 * (l + photons) ≤ u - photons) :
    4 * photons ≤ u - 3*l := by grind
#print axioms extraction

private theorem singleUse (u l photons : Rat) (ground : 0 ≤ l)
    (remaining : 3 * (l + photons) ≤ u - photons) :
    4 * photons ≤ u + l := by
  have h := extraction u l photons remaining
  grind
#print axioms singleUse

-- Sharp at full inversion and transparency. At half initial excitation
-- there is no positive gain even before extracting a single photon.
private theorem examples : (3 : Rat) * (0 + 1) = 4 - 1 ∧
    (1 : Rat) - 3 * 1 < 0 := by decide +kernel
#print axioms examples

-- 0.38 sr / (4π) < 0.03024. Assume 3040 W total in-band, half transfer.
private theorem collection (d f : Rat) (inventory : 4*d ≤ 1)
    (acceptance : f ≤ 3024/100000) :
    1520 * (d + (1-d)*f) < 415 := by
  have h := Rat.mul_le_mul_of_nonneg_left acceptance (show 0 ≤ 1-d by grind)
  grind
#print axioms collection

-- 1.5 sr / (4π) > 0.119. Wider collection admits a budget pass.
private theorem wider : (1520 : Rat) * (1/4 + (3/4)*(119/1000)) > 515 := by
  decide +kernel
#print axioms wider

-- Use milliJoules. Even allowing all amplified energy in band and 50%
-- transport, the 0.38 sr case stays below 50 W at 4000 pulses per second.
private theorem smallBore (redirected f : Rat)
    (energy : redirected ≤ 1838/1000) (acceptance : f ≤ 3024/100000) :
    2 * (redirected + (760 - redirected)*f) < 50 := by
  have h := Rat.mul_le_mul_of_nonneg_left acceptance (show 0 ≤ 760-redirected by grind)
  grind
#print axioms smallBore

-- At unchanged optical throughput and total energy, the increase from a
-- slightly larger isotropic acceptance beats the modeled extraction.
private theorem aperture (f g x : Rat) (positive : 0 ≤ x)
    (limit : x ≤ 1838/1000) (original : 3023/100000 ≤ f)
    (extra : 2387/1000000 ≤ g) :
    x + (760-x)*f < 760*(f+g) := by
  have h := Rat.mul_le_mul_of_nonneg_left original positive
  grind
#print axioms aperture

end Route26
