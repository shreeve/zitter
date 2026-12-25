"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for p,tr,duty,j in product([1000,1500,2000],[.3,.5,.7,.9],[.75,.9,1],[0,.25,.5,1,1.25,1.5,2,3]):
    nominal=p*tr*duty
    factor=exp(-(2*pi*j/13.5)**2)
    tol=13.5/(2*pi)*sqrt(log(nominal/goal)) if nominal>=goal else 'insufficient'
    rows.append((p,tr,duty,j,factor,nominal*factor,tol))
save('results.csv','nominal_band_W transport duty extra_rms_nm power_factor delivered_W maximum_extra_rms_nm',rows)
