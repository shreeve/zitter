import Std

/- Stimulated EUV emission. Inputs and scope are documented in this directory. -/
namespace Route17
private theorem check (f : Rat) (h : f ≤ 1) : 0.05*2*f*0.5 ≤ 0.05 := by grind
#print axioms check
end Route17
