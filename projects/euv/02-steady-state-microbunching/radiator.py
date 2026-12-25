"""Recompute the FLS 2023 table using the fundamental undulator mode."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../00-common')
from euv import *

def power(I,b,r):
    period=.02
    length=3.2
    K=planar_k(period,1.15)
    chi=K*K/(4+2*K*K)
    S=(r*1e-6)**2*(2*pi/wl)/length
    F=2/pi*(atan(1/(2*S))+S*log((2*S)**2/(1+(2*S)**2)))
    return 1183*(length/period)*chi*coupling(K)**2*F*b*b*I*I
if __name__=='__main__':
    p=power(1.5,.11,10)
    print('resonance_nm, output_W, required transfer, b_min at 0.50, additional spread tolerance nm')
    print(resonant_nm(.8,.02,planar_k(.02,1.15)),p,goal/p,.11*sqrt(goal/(p*.5)),13.5*sqrt(log(.5*p/goal))/(2*pi))
    rows=[]
    for I,b,r,tr,duty,g in product([.5,1,1.5,2],[.08,.10,.11,.12,.14],[5,10,15,20,30],[.3,.5,.7],[.75,1],[.8,1]):
        P=power(I,b,r)
        rows.append((I,b,r,tr,duty,g,P,deliver(P*duty,g,tr),I*sqrt(goal/(P*duty*g*tr))))
    save('radiator.csv','train_current_A bunching rms_um transport fill in_band train_W delivered_W minimum_train_A',rows)
