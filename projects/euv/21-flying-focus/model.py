"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

seed=400.
def gain(w):
    return (seed/w)**2-1

def wavelength(first_cm,length_cm):
    return seed/sqrt(1+length_cm*gain(first_cm))

def fraction_below(w,length_cm):
    initial=seed/sqrt(1+gain(w)/length_cm)
    return sqrt(max(0,min(1,(initial-91)/83)))

rows=[]
for length in [1]+[gain(w)/gain(91) for w in (band_hi_nm,13.5,band_lo_nm)]:
    band=fraction_below(band_hi_nm,length)-fraction_below(band_lo_nm,length)
    for tr in (1.,.5):
        rate=goal/deliver(43e-6,1,tr)
        rows.append((length,wavelength(91,length),wavelength(174,length),band,
                     tr,rate,5.6*rate,required_efficiency(1e5,tr)/(43e-6/5.6)))
save("results.csv","cm fast_nm slow_nm illustrative_band_fraction transport "
     "all_in_band_required_Hz all_in_band_drive_W needed_gain_at_100kW",rows)
