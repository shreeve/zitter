import Std

/- Gas high harmonics. Inputs and scope are documented in this directory. -/
namespace Route05
private theorem check : (180000000000 : Rat)*14715*188000000/1000000000000000000000 < 500 := by decide +kernel
#print axioms check
end Route05
