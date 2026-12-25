"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
with open('../00-common/factors.csv') as f:
    for item in csv.DictReader(f):
        x=float(item['maximum_band_ratio'])
        ev=alpha*photon/e*(1/.99-1/1.01)*x
        rows.append((item['element'],float(item['center_f1'])<0,x>0,x,ev,.1*ev))
rows.sort(key=lambda v:-v[3])
print('eligible center and band',sum(x[1] for x in rows),sum(x[2] for x in rows))
save('results.csv','element center_possible band_possible max_ratio energy_ceiling_eV power_at_100mA_W',rows)
