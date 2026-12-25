import Std

/- Inverse Compton scattering. Inputs and scope are documented in this directory. -/
namespace Route03
private theorem check (p : Rat) (h : p ≤ 0.000065) : p*10000000/2 < 500 := by grind
#print axioms check
end Route03
