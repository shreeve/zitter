"""Forward and inverse budgets. See README.md for evidence, assumptions, and scope."""
import sys
from dataclasses import dataclass, replace
from itertools import product
from math import acos, cos, degrees, expm1, isfinite, log1p, pi, radians, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, "../00-common")
from euv import c, e, h, goal, photon, wl, fraction, gaussian_band, save

STORED = 25.0          # J initially stored per pulse
REFERENCE = 0.76       # J in-band inferred into 4π, not delivered energy
RETURNED = 0.081       # J recovered on the reported overshoot
RESIDUAL = 19.0        # J on capacitor at focus formation, NOT measured recovery
FULL = 4*pi


@dataclass(frozen=True)
class Case:
    hz: float = 4000
    duty: float = 1
    yield_ratio: float = 1
    sr: float = 5
    clear: float = 1
    gas: float = 1
    mirror: float = .5
    other: float = 1
    pupil: float = 1

    def __post_init__(self):
        if not (isfinite(self.hz) and self.hz > 0 and 0 < self.sr <= FULL):
            raise ValueError("invalid frequency or collection angle")
        for x in (self.duty, self.yield_ratio, self.clear, self.gas,
                  self.mirror, self.other, self.pupil):
            if fraction(x) == 0:
                raise ValueError("positive factors required for inverse budgets")

    @property
    def shots(self):
        return self.hz*self.duty

    @property
    def captured(self):
        return self.sr*self.clear/FULL

    @property
    def throughput(self):
        return self.gas*self.mirror*self.other*self.pupil

    @property
    def delivered(self):
        return self.shots*REFERENCE*self.yield_ratio*self.captured*self.throughput


def scenarios():
    base = Case()
    stress = replace(base, duty=.9, yield_ratio=.9, clear=.9, gas=.91,
                     mirror=.62, other=.9, pupil=.9)
    return {
        "burst_geometry": Case(hz=200, sr=.38, mirror=1),
        "original_angle": replace(base, sr=.38),
        "wide_idealized": base,
        "two_losses": replace(base, duty=.9, clear=.9),
        "three_losses": replace(base, duty=.9, clear=.9, yield_ratio=.9),
        "before_filter_pupil": replace(stress, other=1, pupil=1),
        "stress": stress,
        "stress_5k": replace(stress, hz=5000),
        "stress_hemisphere": replace(stress, sr=2*pi),
        "stress_6k": replace(stress, hz=6000),
    }


def budgets():
    rows = []
    for name, x in scenarios().items():
        k = goal/x.delivered
        rows.append((name, x.hz, x.duty, x.yield_ratio, x.sr, x.clear, x.gas, x.mirror,
                     x.other, x.pupil, x.throughput, x.shots*REFERENCE*x.yield_ratio,
                     x.delivered, x.hz*k, x.sr*k, x.throughput*k,
                     REFERENCE*x.yield_ratio*k, 1000*goal/x.shots))
    save("results.csv", "case active_Hz duty line_retention nominal_sr clear gas mirror "
         "other pupil optical_product emitted_W delivered_W required_active_Hz "
         "required_nominal_sr required_optical_product required_line_J required_IF_mJ", rows)


def geometry():
    # Equivalent conical entrance. Uniform spoke blockage outside any central hole.
    # Distribution per sr proportional to 1 + a P2(cos(theta)), normalized on 4π.
    rows = []
    for outer, hole, a in product((60, 70, degrees(acos(1-5/(2*pi))), 90),
                                  (0, 15, 30), (-.5, 0, .5)):
        lo, hi = cos(radians(outer)), cos(radians(hole))
        sr = 2*pi*(hi-lo)
        captured = ((hi-lo) + a*((hi**3-hi)-(lo**3-lo))/2)/2
        ref = scenarios()["stress"]
        watts = ref.shots*REFERENCE*ref.yield_ratio*ref.clear*captured*ref.throughput
        # If 4π was inferred from one direction, fix that reading instead.
        rows.append((outer, hole, a, sr, captured, watts, ref.hz*goal/watts,
                     watts/(1+a), watts/(1-a/2)))
    save("geometry.csv", "outer_deg central_hole_deg quadrupole nominal_open_sr "
         "angular_fraction_before_spokes stress_W required_active_Hz "
         "fixed_axial_reading_W fixed_equatorial_reading_W", rows)


def power():
    # Return is total reusable capacitor energy, never added to optical yield.
    rows = []
    for name in ("wide_idealized", "stress", "stress_5k", "stress_6k"):
        x = scenarios()[name]
        for returned, charger in product((RETURNED, .5*RESIDUAL, .9*RESIDUAL), (.85, .95)):
            train = x.shots*STORED
            reuse = x.shots*returned
            fresh = (train-reuse)/charger
            line = x.shots*REFERENCE*x.yield_ratio
            unallocated = train-reuse-line
            if unallocated < 0:
                raise ValueError("inconsistent electrical and optical energies")
            rows.append((name, returned, charger, train, reuse, fresh, fresh-train+reuse,
                         unallocated, line-x.delivered, x.delivered,
                         fresh-x.delivered, x.delivered/fresh, x.shots*3600*8))
    save("recovery.csv", "case returned_J charger_eff stored_W reused_W charger_input_W "
         "charger_loss_W non_line_W rejected_line_W delivered_W non_delivered_W "
         "IF_per_charger_W shots_per_8h", rows)


def coupled_limits():
    # Inverse design at fixed pulse shape. Each limit applies to the same shot.
    rows = []
    x = scenarios()["stress"]
    for budget, charger, retained in product((50000, 100000, 150000),
                                              (.85, .95), (.7, .8, .9, 1.)):
        trial = replace(x, yield_ratio=retained)
        needed = trial.shots*goal/trial.delivered
        energy = trial.delivered/trial.shots
        required = max(0., STORED-budget*charger/needed)
        available = budget*charger/(STORED-RETURNED)
        rows.append((budget, charger, retained, energy, needed/x.duty, required,
                     required/RESIDUAL, available*energy,
                     available/x.duty))
    save("limits.csv", "charger_limit_W efficiency yield_ratio IF_J "
         "min_active_Hz min_return_J share_of_residual "
         "charger_limited_W_at_reported_return active_Hz_at_charger_limit", rows)


def radiance():
    # Time-integrated in-band source radiance times accepted optical phase space.
    # Thermal consistency test uses a rectangular equivalent width, not the FWHM.
    rows = []
    for g, ns, width in product((1, 3.3, 6), (50, 100, 500), (.03, .27)):
        for name in ("wide_idealized", "stress"):
            x = scenarios()[name]
            need = goal/(x.shots*x.gas*x.mirror*x.other*g*1e-6)
            peak = need/(ns*1e-9)
            # B_lambda near center times equivalent width. kT is expressed in eV.
            scale = 2*h*c*c*width*1e-9/wl**5
            temp = (photon/e)/log1p(scale/peak)
            cap = scale/expm1(photon/e/30)*ns*1e-9
            rows.append((name, g, ns, width, need, temp, cap, goal*cap/need,
                         2*sqrt(g/(pi*x.sr*x.clear))))
    save("radiance.csv", "case admitted_mm2_sr equivalent_ns equivalent_nm "
         "required_J_m2_sr brightness_kT_eV thermal_30eV_J_m2_sr "
         "thermal_30eV_IF_W filled_disk_diameter_mm", rows)


def spectral():
    rows = []
    for width, offset in product((.03, .135, .27, .30), (0., .05, .10, .135)):
        share = gaussian_band(13.5+offset, width)
        # Separate test using a hypothetical total line yield instead of in-band J.
        x = scenarios()["wide_idealized"]
        rows.append((width, offset, share, x.delivered*share,
                     width <= .27 and x.delivered*share >= goal))
    save("spectrum.csv", "FWHM_nm offset_nm fraction_in_window IF_W meets_both", rows)


if __name__ == "__main__":
    budgets()
    geometry()
    power()
    coupled_limits()
    radiance()
    spectral()
