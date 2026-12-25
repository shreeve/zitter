"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for theta,I,tr in product([90,120,135,150,170],[.001,.01,.1,1],[.25,.5,1]):
    sn=sin(radians(theta/2))
    rows.append((theta,2*11.32*sn,13.5/(2*sn),I,tr,goal*e/(photon*I*tr)))
save('results.csv','angle_deg estimated_original_nm target_period_nm current_A transfer required_photons_per_electron',rows)
