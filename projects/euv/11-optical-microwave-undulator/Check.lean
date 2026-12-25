import Std

/- Optical and microwave undulators. Inputs and scope are documented in this directory. -/
namespace Route11
private theorem check : (129000000 : Rat)*4376*11424000000*250*120/1000000000000000000000000 < 194 := by decide +kernel
#print axioms check
end Route11
