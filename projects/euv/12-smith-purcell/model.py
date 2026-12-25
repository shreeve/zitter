"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for ke,gap in product([.1,1.75,6.66,50,500],[5,10,20,50,100,500]):
    g=1+ke/mc2
    bg=sqrt(g*g-1)
    decay=bg*13.5/(4*pi)
    f=exp(-gap/decay)
    rows.append((ke,gap,bg/g*13.5,decay,decay*log(2),f,goal/.5/f if f>1e-300 else 'over_1e303'))
save("results.csv","kinetic_MeV gap_nm period_nm decay_nm half_nm retention equivalent_zero_gap_W",rows)
