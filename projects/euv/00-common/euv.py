"""Shared SI accounting. An in-band fraction and delivery factor must each be charged once."""
from math import *
from itertools import product
from pathlib import Path
import csv

wl=13.5e-9
e=1.602176634e-19
c=299792458.
h=6.62607015e-34
photon=h*c/wl
goal=500.
mc2=.51099895 # MeV
alpha=.00729735256
def fraction(x):
    if not 0<=x<=1: raise ValueError('fraction out of range')
    return x
def deliver(watts,band,transport):
    if not isfinite(watts) or watts<0: raise ValueError('invalid source power')
    return watts*fraction(band)*fraction(transport)
def gaussian_band(center_nm,fwhm_nm):
    t=2*sqrt(log(2))/fwhm_nm
    return .5*(erf(t*(13.635-center_nm))-erf(t*(13.365-center_nm)))
def save(file,columns,rows):
    with Path(file).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        labels=columns.split()
        w.writerow(labels)
        for row in rows:
            if len(labels)!=len(row):raise ValueError(row)
            if any(isinstance(x,float) and not isfinite(x) for x in row):raise ValueError(row)
            w.writerow(row)

def planar_k(period_m,field_T):
    return .934*period_m*100*field_T
def coupling(K):
    # Planar fundamental J0(x)-J1(x) by the converging power series, x < 1/2
    x=K**2/(4+2*K**2)
    return fsum((-1)**i*(x/2)**(2*i)/factorial(i)**2*(1-x/2/(i+1)) for i in range(15))
def resonant_nm(E_GeV,period_m,K):
    return period_m*1e9*(1+K*K/2)/(2*(E_GeV*1000/mc2)**2)

# A fixed wavelength window, independent of the actual linewidth.
band_lo_nm=13.365
band_hi_nm=13.635

def required_efficiency(input_W,transport):
    """Source energy in the specified band / total driver energy needed."""
    if not isfinite(input_W) or input_W<=0 or fraction(transport)==0:
        raise ValueError('positive drive and transmission required')
    return goal/(input_W*transport)
