"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

coef=pi*alpha/3*photon/e
print(coef,goal/coef)
rows=[]
for period,K,I,N in product([.005,.015,.03],[.3,1,2,4],[.01,.1,.5],[50,100,200]):
    g=sqrt(period*(1+K*K/2)/(2*wl))
    P=coef*I*N*K*K/(1+K*K/2)
    rows.append((period,K,I,N,(g-1)*mc2,K/(.934*period*100),P,.5*P))
save('results.csv','period_m K current_A periods kinetic_MeV peak_T total_W optimistic_delivered_W',rows)
