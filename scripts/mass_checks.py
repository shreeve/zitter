"""Reproduce the numerical checks. Standard library only. No parameter fit.

Inputs from NIST CODATA 2022 (https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)
and the base flat Lambda-CDM fit of Planck 2018 (https://arxiv.org/abs/1807.06209).
This is a central-value comparison, not an independent measurement or a likelihood.
"""
from math import pi, sqrt

c = 299792458.0                         # m/s
G = 6.67430e-11                         # m^3 / (kg s^2)
hbar = 6.62607015e-34 / (2 * pi)        # J s
MeV = 1.602176634e-13                   # J
Mpc = 3.085677581491367e22              # m
alpha = 1 / 137.035999177
H0 = 67.4e3 / Mpc
Omega_m = 0.315

# Invert Beck's conjecture, arXiv:0810.0752. No measured electron mass on this side.
Lambda = 3 * (1 - Omega_m) * (H0 / c)**2  # ignore radiation at z = 0
ell_sq = hbar * G / c**3
length = (ell_sq / sqrt(Lambda))**(1 / 3)
prediction = alpha * hbar * c / length / MeV
print(f"Planck central Lambda (flat, no radiation) = {Lambda:.6g} m^-2")
print(f"Beck mass energy = {prediction:.6g} MeV")

# Only now bring in the measured electron rest energy for comparison and inversion.
measured = 0.51099895069
print(f"Fractional difference = {prediction/measured - 1:+.4%}")
required = Lambda * (measured / prediction)**6
print(f"Lambda required by the measured mass = {required:.6g} m^-2")
print(f"Required change of Lambda = {required/Lambda - 1:+.3%}")

# This is a calibration of the toy tension, NOT a prediction.
energy = measured * MeV
kappa = energy**2 / (2 * hbar * c)
print(f"Loop radius for the measured mass = {hbar*c/energy:.6g} m")
print(f"Required support energy per radius = {kappa:.6g} N")
print(f"Required energy per circumference = {kappa/(2*pi):.6g} N")

# Dimensionless transfer x = Q/(2m) in natural units.
print("x       J(Q)       F(2Q)       2 J(Q)^2 + F(2Q)     classical ceiling")
for x in (0, 0.1, 0.5, 1, 2, 5):
    j = x/sqrt(1+x*x)
    f = 1/sqrt(1+4*x*x)
    print(f"{x:<6}  {j:.7f}  {f:.7f}   {2*j*j+f:.7f}             1")
