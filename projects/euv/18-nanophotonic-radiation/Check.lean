import Std

/- Nanophotonic electron radiation. Inputs and scope are documented in this directory. -/
namespace Route18
private theorem check : (108 : Rat)*92*0.1*0.5 < 500 := by decide +kernel
#print axioms check
end Route18
