"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

from cmath import exp as cexp

rows=[]
for fundamental in (1026,1030,1590,1593,1595,1596,1600):
    orders=range(ceil(fundamental/band_hi_nm),floor(fundamental/band_lo_nm)+1)
    for drive,tr in product((1000,10000,100000),(1.,.5)):
        estimate=deliver(drive*1e-6*len(orders),1,tr)
        rows.append((fundamental,fundamental/2,"+".join(map(str,orders)),
                     band_lo_nm*max(orders),band_hi_nm*min(orders),
                     drive,tr,required_efficiency(drive,tr)/len(orders),estimate,goal/estimate))
save("results.csv","fundamental_nm second_nm orders range_lo_nm range_hi_nm "
     "drive_W transport required_per_order trial_W gap_factor",rows)

with open("../00-common/factors.csv") as f:
    factors={r["element"]:float(r["center_f2"]) for r in csv.DictReader(f)}
rows=[]
for gas,depth,mismatch in product(("Ne","He"),(.5,1,3,6,12),(0,.5,2)):
    density=1e24
    mu=2*2.81794032e-15*wl*density*factors[gas]
    length=depth/mu
    a=mu*(.5+1j*mismatch)
    field=(1-cexp(-a*length))/a
    rows.append((gas,density,1000/mu,1000*length,depth,mismatch,abs(field*mu/2)**2))
save("propagation.csv","gas density_m3 absorption_mm length_mm optical_depth "
     "mismatch_over_mu relative_to_matched_infinite",rows)
