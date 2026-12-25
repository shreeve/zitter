# Calculation note

## Coordinates and assumptions

We assume a round, freely drifting electron beam and a counterpropagating weak Gaussian laser at their common waist. During scattering we freeze the transverse profiles, velocities and laser wavefront, and give all electrons the same velocity on axis. The finite beam emittance and Rayleigh length enter only as geometry screens. A prescribed modulation of the electron density has fundamental bunching amplitude b between zero and one. We assume the electrons are independent samples from that distribution. We omit nonlinear recoil, self-fields, collective gain, pump depletion, space charge, energy loss, wavefront variation, time jitter and phase slip. The energy check below detects one breakdown of this approximation. The setup assumes phase coordination within each bunch. Successive pulses need not have a common carrier phase in this power sum.

Write λ₀ = 13.5 nm, k = 2π/λ₀, L for the laser wavelength and D = √(L/λ₀). In recoil-free head-on scattering, γ = (D + 1/D)/2 and β = (D² − 1)/(D² + 1). The exact on-axis Thomson frequency ratio is D². The phase difference between initially longitudinally displaced electrons includes both the incident and outgoing waves. The required spatial angular frequency at common laboratory time is q = k(1 + 1/D²). It differs slightly from k. The longitudinal envelope has rms length z = βc τe with τe the electron rms duration.

Take y = 1 − cos θ* for outgoing angle θ* relative to the electron velocity in the electron rest frame and s for the fractional incident frequency offset. Lorentz transformation gives the energy ratio to the desired photon energy as (1+s)R, where R = 1 − βy/(1+β). The transverse wave vector has magnitude k(1+s)√[y(2−y)]/D. The longitudinal momentum transfer in wave-number units is q(1+s)(1−y/2).

The laser energy spectrum g(s) is Gaussian with rms width σs = L/(4πc τL), truncated at |s| ≤ 0.005 and renormalized. τL is rms intensity duration. For the screen, retained spectral mass must be ≥ 0.9999. Only wavelengths in [0.99,1.01]λ₀ contribute. Thus 1/1.01 ≤ (1+s)R ≤ 1/0.99 and y ≤ 0.04 for either pump. This is in-band power after ideal rejection. It places no constraint on the total unfiltered spectrum.

## Integrating coherent and incoherent signal

Let w be laser 1/e² intensity radius and r the electron transverse rms size in each axis. Averaging laser field amplitude and intensity over the Gaussian electron distribution gives A = 1/(1+2r²/w²) and B = 1/(1+4r²/w²). The amplitude-weighted transverse variance is A r². Put H = A(kr/D)² and C = (qz)². The squared phase form factor at the selected density harmonic, excluding b², is

    F = exp[−H y(2−y)(1+s)² − C ((1−y/2)(1+s)−1)²].

Other harmonics are separated by far more than the pulse spectrum. Treat the selected harmonic alone. For average circulating power PL, N electrons per shot and Thomson cross section σT, define P₀ = 2 PL N σT D²/(πw²). The factor of D²R comes from scattered energy divided by incident energy, so g is an energy distribution. The azimuth-integrated unpolarized Thomson kernel is 3[1+(1−y)²]/8 and has unit integral over 0 to 2. Integrate only over the allowed band.

    Psource = P₀ ∫∫ g(s) R 3[1+(1−y)²]/8
                        · [ B + (N−1)b² A² F ] ds dy.

The term B sums intensities independently. The additional term comes from pairs of distinct electrons with correlated phases. Multiplying the full single-electron power by N² over all angles and frequencies would omit F. The output is proportional to pulse energy times repetition rate. At fixed average optical power and fixed N, frequency cancels. Conversion to delivered power uses the assumed 0.5 transmission.

The code integrates the product of the Gaussians in s by completing the square, then applies adaptive quadrature in y. The independent check uses two-dimensional Gauss–Legendre quadrature in scaled coordinates. It checks the coherent term. In the CSV, generous_W drops longitudinal dephasing and thus exceeds the tighter analytical bound in some rows. phase_only_b_req above one flags an impossible amplitude for the frozen model. Rows in cases.csv can intentionally fail geometric screening.

## A bound valid between grid points

Use w, r and λ₀ in µm in this section. Let t = τL/τe. With collision rms length ℓ = βc√(τL²+τe²)/(1+β), the screening inequalities are πw²/L ≥ ℓ and βγr²/εn ≥ ℓ for normalized rms emittance εn. These are explicit design choices for maintaining near-waist overlap, not fundamental limits. The weak-field filter is a₀ ≤ 0.1. We require τe = 3 ps, εn = 0.30 µm, Q = 77 pC, PL = 710 kW. Let w² ≥ U√(1+t²) and r² ≥ V√(1+t²). The constants U and V follow from the two geometric inequalities.

On the accepted domain, (1+s)²(2−y) ≥ 1.94. Therefore the transverse part is at most exp(−1.94 H y). Its integral is at most 1/(1.94 H). For the longitudinal factor, bound the laser spectral density by its maximum and integrate the longitudinal Gaussian over all s. This yields at most S t, where

    S = √2 λ₀ / [0.98 β (1+1/D²) L · 0.9999].

The kernel times R is at most 0.75. Write T = P₀ w² and K = 0.75 (N−1) D²/[1.94 k²]. Since b², A and B are at most one, the incoherent and coherent contributions obey

    Pi ≤ 0.03 T / U
    Pc U V (1+t²) ≤ T K S t.

The following rounded values increase the upper bound. The unrounded numbers are printed in stress.log and checked by Python with ordinary floating point.

| Pump | T upper | K upper | S upper | U lower | V lower |
|---|---:|---:|---:|---:|---:|
| 1,030 nm | 1.11 | 66,000 | 0.020 | 140 | 30 |
| 10,600 nm | 11.4 | 675,000 | 0.0019 | 1,490 | 9.5 |

Lean proves 2t ≤ 1+t² and the power consequences of the two inequalities with these rounded inputs, using exact rational arithmetic. The same algebra works over real numbers on paper. Lean does not derive the integral, the Gaussian model or the bounds on the physical coefficients.

## Check on energy lost by each electron

For on-axis tracking, D² must stay between L/(1.005 × 13.635) and L/(0.995 × 13.365) with L in nm. The pump range permits an idealized frequency adjustment across its entire support. With decreasing D, the change in electron kinetic energy in eV is at most 255500 times the decrease in D, since the reciprocal term in γ increases. At least 98.6% of the energy of an output photon comes from electron kinetic energy in the single-pump-photon picture. For total current 0.0077 A and assumed 50% throughput, use the energy inequality

    0.986 Pdelivered ≤ 0.5 × 0.0077 × 255500 × (Din − Dout).

Lean encloses the two Doppler factors by rational square-root brackets and proves delivered power below 131 W or 420 W respectively under these premises. The same bound applies after averaging over electrons satisfying the same interval. energy.csv uses the tighter reciprocal expression and the individual frequency ratios. These are consistency checks for maintained resonance in the stated model. They are not bounds on a tapered, energy-replenished, nonlinear or high-gain source.

## Further warning on bunch survival

The leading-order drift displacement from fractional momentum spread σp/p is approximately drift length times (σp/p)/γ². A Gaussian spread then suppresses coherent power by exp[−(q × drift × (σp/p)/γ²)²]. At 0.001 rms momentum spread the 1/e distances are about 42 µm and 422 µm, respectively. This free-drift diagnostic is not included in the power integral. Correlated chirp, optical guiding and collective evolution would require different transport models.
