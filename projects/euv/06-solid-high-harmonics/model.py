"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

with open('../00-common/factors.csv') as src:
    f2=next(float(r['center_f2']) for r in csv.DictReader(src) if r['element']=='Si')
N=2329/.0280855*6.02214076e23
d=1/(2*2.81794032e-15*wl*N*f2)
print('Si attenuation length nm',d*1e9)
rows=[]
for pump,order in product([400,515,796.5,800,1030],range(5,101,2)):
    out=pump/order
    rows.append((pump,order,out,13.365<=out<=13.635,order*13.5,d*1e9,exp(-1e-6/d)))
save('results.csv','pump_nm order ideal_nm in_window centered_pump_nm Si_escape_nm Si_transmission_at_13p5nm_from_1um',rows)
