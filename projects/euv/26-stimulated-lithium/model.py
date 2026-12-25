"""Conditional Li III gain and power screens. Run in this folder with Python 3."""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, "../00-common")
import csv
from euv import (c, e, h, goal, wl, photon, deliver, save, gaussian_band)
from itertools import product
from math import exp, expm1, log, pi, sqrt

# Physical inputs and limits of each model are in README.md.
A = 6.2648e8 * 3**4                 # hydrogenic 2p -> 1s rate, /s
binding = 122.45435913              # 1s ionization energy, eV
bore = .0003                        # m
length = .005                       # m
area = pi * bore**2 / 4
pulse_J = .76                       # historical line energy, all directions
store_J = 25                        # stored electrical energy per pulse
ref_rate = 4000                     # hypothetical sustained Hz
transport = .5
collection_sr = .38


def steady():
    """Necessary thresholds, not a calculation of the actual cascade branching."""
    # Maximum of v * Lotz cross section for one hydrogenic electron.
    kinetic_eV = exp(2) * binding
    v = 100 * sqrt(2 * e * kinetic_eV / 9.1093837e-31)  # cm/s
    k_max = v * 4.5e-14 * log(kinetic_eV / binding) / (kinetic_eV * binding)
    rows = []
    for ne, ratio in product((1e18, 1e19, 1e20, 2e20, 5e20, 1e21), (0, 1, 4, 7)):
        ground_rate = ne * k_max
        # b I1 > 3 [A + (1-b) I2], with I2 = ratio * I1.
        threshold = (3*A/ground_rate + 3*ratio) / (1 + 3*ratio)
        rows.append((ne, ratio, kinetic_eV, k_max, ground_rate, 3*A/k_max,
                     threshold, int(threshold < 1)))
    save("steady.csv", "electrons_cm3 I2_over_I1 best_eV max_k_cm3_s I1_s "
         "min_density_at_b1_cm3 b_must_exceed threshold_below_one", rows)


def directed_fraction(branch, initial_ground, delay, span):
    """Optimistic area under the positive inversion, averaged over axial timing."""
    # One fresh capture per ion, or a pre-existing ground ion. No recycle.
    upper = (1-initial_ground) * branch * exp(-A*delay)
    if upper <= .75:
        return 0.
    if span == 0:
        return upper - .75
    end = min(span, log(upper/.75)/A)
    return (upper * (-expm1(-A*end))/A - .75*end) / span


def collection():
    rows = []
    for sr, rate, tr in product((.38, 1.5, 2., 4., 5.), (200, 2500, ref_rate, 10000), (.3, .5, 1.)):
        f = sr/(4*pi)
        output = pulse_J * rate
        required = max(0., (goal/(output*tr)-f)/(1-f))
        raw = deliver(output, 1, tr*f)
        mixed = deliver(output, 1, tr*(.25+.75*f))
        rows.append((sr, rate, tr, store_J*rate, output, raw, required, mixed,
                     goal*rate/mixed, goal*store_J*rate/mixed,
                     goal/(rate*tr*(.25+.75*f))))
    save("results.csv", "sr Hz transfer stored_W line_W isotropic_delivered_W "
         "required_directed_fraction ideal_mixed_W required_Hz required_stored_W "
         "required_line_J", rows)


def transient():
    rows = []
    for branch, ground, delay_ps, slip, sr in product(
            (1., .95, .8, .75), (0., .05), (0., .5, 2., 6.),
            (0., .01, .1, 1.), (collection_sr, 1.5, 2.)):
        span = slip * length/c
        directed = directed_fraction(branch, ground, delay_ps*1e-12, span)
        accept = directed + (1-directed)*sr/(4*pi)
        delivered = deliver(pulse_J*ref_rate, 1, accept*transport)
        rows.append((branch, ground, delay_ps, slip, span*1e12, sr, directed,
                     delivered, int(delivered >= goal)))
    save("timing.csv", "upper_branch initial_ground delay_ps slip_fraction "
         "span_ps sr directed_fraction delivered_W budget_pass", rows)


def reservoir():
    # Interpret gL=5.5 as uniform small-signal peak gain, free of passive loss.
    # The line shape for absorption and stimulated emission is assumed identical.
    rows = []
    for width in (1e-4, 1e-3, .005, .01, .02):
        dnu = width*c/wl
        sigma = wl**2*A/(8*pi)*sqrt(4*log(2)/pi)/dnu
        column = 5.5/sigma
        energy = area * column * photon/4
        band = gaussian_band(13.5, 13.5*width)
        rows.append((width, width*13.5, sigma, column, column/length/1e6, energy,
                     band, goal/(energy*transport), goal/(energy*transport*band),
                     energy*ref_rate*transport, pulse_J*.25/energy))
    save("reservoir.csv", "fractional_FWHM FWHM_nm sigma_m2 inversion_m2 "
         "inversion_cm3 ideal_extracted_J gaussian_band min_Hz_all_in_band "
         "Hz_gaussian delivered_W_4000_all_in_band bores_for_quarter_pulse", rows)


def comparison():
    # Replace part of an isotropic line with directed photons at fixed total yield.
    # The peak gain and the DPF pulse are deliberately combined only as a test.
    with open("reservoir.csv") as f:
        energies = [float(r["ideal_extracted_J"]) for r in csv.DictReader(f)]
    rows = []
    for sr, energy in product((collection_sr, 1.5, 2., 4., 5.), (0., *energies)):
        f = sr/(4*pi)
        accepted = f*pulse_J + energy*(1-f)
        required = max(0., (goal/(transport*ref_rate)-f*pulse_J)/(1-f))
        rows.append((sr, energy, accepted, goal/(ref_rate*accepted),
                     ref_rate*transport*accepted, required, 4*pi*energy*(1-f)/pulse_J,
                     goal*store_J/(accepted*transport)))
    save("comparison.csv", "sr redirected_J accepted_J required_transfer "
         "delivered_W required_redirected_J equivalent_extra_sr required_stored_W", rows)


def wide_collector():
    # The historical yield was quoted in-band. Retention includes any relative
    # degradation of that measured yield at higher repetition, including drift.
    rows = []
    nominal_sr = 5.
    for rate, live, clear, retained, tr in product(
            (200., 2500., 4000., 5000.), (1., .9), (1., .9, .75),
            (1., .9), (.5, .4, .3)):
        f = nominal_sr * clear / (4*pi)
        output = deliver(rate*live*pulse_J*retained, 1., tr*f)
        rows.append((rate, live, clear, retained, tr, output, goal*rate/output,
                     rate*store_J, live*rate*store_J,
                     goal*4*pi/(rate*live*pulse_J*retained*tr),
                     int(output >= goal)))
    save("collector.csv", "active_Hz duty clear_fraction line_retention transfer "
         "delivered_W required_active_Hz active_stored_W avg_stored_W "
         "required_clear_sr budget_pass", rows)


def inventory():
    # The 0.76 J pulse and this small capillary come from DIFFERENT experiments.
    # What inventory would be needed to combine them with one photon per ion?
    n = pulse_J/photon
    save("inventory.csv", "photon_eV line_nm photons_per_pulse ions_cm3_single_use "
         "min_strip_J upper_lifetime_ps time_to_transparency_ps transit_ps "
         "max_path_mm required_directed_ions_s",
         [(photon/e, h*c/(.75*binding*e)*1e9, n, n/(area*length)/1e6,
           n*binding*e, 1e12/A, log(4/3)*1e12/A, 1e12*length/c,
           1e3*c*log(4/3)/A, 4*goal/(transport*photon))])


if __name__ == "__main__":
    steady()
    collection()
    transient()
    reservoir()
    comparison()
    wide_collector()
    inventory()
