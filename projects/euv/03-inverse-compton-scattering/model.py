"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for L,w,r in product([1030,10600],[15,40,50,120],[4,7,10]):
    ratio=L/13.5
    u=(ratio-1)/(2*ratio)
    y=(1-1/1.01)/u
    f=3/8*(2*y-(1+u)*y**2+(1+2*u)*y**3/3-u*y**4/4)
    gain=77e-12/e*6.65246e-29/(2*pi*(r*r+w*w/4)*1e-12)*ratio*f
    rows.append((L,w,r,f,gain*710000,goal/(.5*gain)))
save('results.csv','pump_nm waist_um electron_rms_um angular_energy_factor source_W required_optical_W',rows)
