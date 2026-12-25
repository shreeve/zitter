import Std

/- Dielectric laser accelerator. Inputs and scope are documented in this directory. -/
namespace Route04
private theorem check (i : Rat) (h : i ≤ 0.015) : i*6660000*0.01*0.5 < 500 := by grind
#print axioms check
end Route04
