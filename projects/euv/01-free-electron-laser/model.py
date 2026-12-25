"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

power=14400
print('beam_W, extraction, pulse_J',800e6*.00975,power/(800e6*.00975),power/162.5e6)
rows=[]
for width,offset,n,pupil,sustain in product([.002,.01,.02,.04],[0,.0675,.135],[3,5,7,9],[.5,.8,1],[.25,.5,1]):
    g=gaussian_band(13.5+offset,13.5*width)
    tr=.70**n*pupil
    watts=deliver(power*sustain,g,tr)
    rows.append((width,offset,n,pupil,sustain,g,watts,goal/(power*g*tr)))
save('results.csv','relative_fwhm offset_nm mirrors pupil sustained_fraction in_band delivered_W minimum_sustained_fraction',rows)
