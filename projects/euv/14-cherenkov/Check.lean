import Std

/- Cherenkov radiation. Inputs and scope are documented in this directory. -/
namespace Route14
private theorem check : (0.0073:Rat)*1.838*1.921*0.1 < 0.0026 := by decide +kernel
#print axioms check
end Route14
