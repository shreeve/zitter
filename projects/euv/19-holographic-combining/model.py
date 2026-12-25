"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for n,rms in product([2,10,100,1000,2000],[0,.5,.7,1,2,5]):
    f=1/n+(1-1/n)*exp(-(2*pi*rms/13.5)**2)
    rows.append((n,rms,f,13.5/(2*pi)*sqrt(-log((.9-1/n)/(1-1/n))),deliver(n,f,.5)))
save('results.csv','count rms_path_nm combined_fraction rms_for_90pct_nm delivered_W',rows)
