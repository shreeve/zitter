import Std

/- Smith–Purcell emission. Inputs and scope are documented in this directory. -/
namespace Route12
private theorem check (p : Rat) (h : p ≤ 714285) : p*0.0014*0.5 < 500 := by grind
#print axioms check
end Route12
