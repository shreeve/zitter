"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

with open("../00-common/factors.csv") as f:
    f2=next(float(r["center_f2"]) for r in csv.DictReader(f) if r["element"]=="Si")
attenuation_nm=1e9/(2*2.81794032e-15*wl*5e28*f2)
rows=[]
for cap in (.01,.05,.10):
    n=ceil(log(64)/log1p(cap))
    g=64**(1/n)
    threshold=.5**(1/n)
    for tr,s in product((1.,.5),(1.,.999,.99,threshold)):
        seed=goal/tr/(64*s**n)
        work=fsum((g-1)*seed*(g*s)**i for i in range(n))
        rows.append((cap,n,g,s,s**n,threshold,attenuation_nm,-log(threshold)*attenuation_nm,
                     tr,seed,work,fsum((1-s)*g*seed*(g*s)**i for i in range(n))))
save("results.csv","shift_cap stages ratio survival retained min_s_for_half "
     "Si_attenuation_nm Si_budget_nm transport seed_W work_W lost_before_delivery_W",rows)
