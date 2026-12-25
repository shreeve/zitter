import Std

/- Steady-state microbunching. Inputs and scope are documented in this directory. -/
namespace Route02
private theorem check (f : Rat) (h : f < 1) : 1000*(1/2)*f < 500 := by grind
#print axioms check
end Route02
namespace Route02
private theorem floor (f : Rat) (h : f ≤ 0.476) : 1049*f < 500 := by grind
#print axioms floor
end Route02
