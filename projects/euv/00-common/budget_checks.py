"""Alternative unit and energy checks on regenerated #01–20 operating points."""
import csv
from math import ceil, erf, exp, isclose, log, pi, sqrt

from euv import e, photon


def near(actual, expected, tolerance=1e-9):
    assert isclose(float(actual), expected, rel_tol=tolerance, abs_tol=1e-16), (actual, expected)


def check_budgets(root):
    def rows(number, file="results"):
        path, = root.glob(f"{number:02d}-*/{file}.csv")
        with path.open() as src:
            return list(csv.DictReader(src))

    # 01. Independently apply the Gaussian CDF in standard deviations.
    for r in rows(1):
        sigma = float(r["relative_fwhm"])*13.5/sqrt(8*log(2))
        offset = float(r["offset_nm"])
        band = sum(erf((.135+sign*offset)/(sqrt(2)*sigma)) for sign in (-1, 1))/2
        watts = 14400*float(r["sustained_fraction"])*float(r["pupil"])
        near(r["delivered_W"], watts*band*.7**int(r["mirrors"]))

    # 02. Invert the current scaling. 03. Use the required laser drive.
    for r in rows(2, "radiator"):
        ratio = float(r["minimum_train_A"])/float(r["train_current_A"])
        near(float(r["delivered_W"])*ratio**2, 500)
    for r in rows(3):
        near(float(r["required_optical_W"])*float(r["source_W"])/710000, 1000)

    # 04. Convert charge per bunch back into average current and beam power.
    for r in rows(4):
        amps = float(r["pC_per_100MHz_pulse"])*1e-12*1e8
        near(amps*float(r["target_MeV"])*1e6*float(r["conversion"]), 1000)
        stages = int(r["equivalent_stages"])
        assert (stages-1)*23.7 < float(r["target_MeV"])*1000-100 <= stages*23.7

    # 05–08. Check photon counts, accepted harmonic orders, and two unit conversions.
    for r in rows(5):
        single = 1.8e11*photon*float(r["transfer"])
        n = int(r["required_emitters"])
        assert (n-1)*single < 500 <= n*single
    for r in rows(6):
        h = int(r["order"])
        assert (r["in_window"] == "True") == (13.365*h <= float(r["pump_nm"]) <= 13.635*h)
    for r in rows(7):
        delivered_mJ = 6*float(r["spatial_fraction"])*float(r["transfer"])
        assert int(r["required_Hz"]) == ceil(500000/delivered_mJ)
    for r in rows(8):
        near(float(r["tube_delivered_W"])*float(r["required_A"])/.015, 500)

    # 09–12. Undo the current extrapolation, check a total-power bound, integrate
    # charge per RF train, and compare two descriptions of exponential attenuation.
    ring = rows(9)
    assert len(ring) == 48
    assert max(float(r["delivered_W"]) for r in ring) < .039
    for r in ring:
        near(2*float(r["required_current_A"])*float(r["delivered_W"]), 500)
    for r in rows(10):
        n = int(r["periods"])
        amp = float(r["current_A"])
        assert 0 < float(r["total_W"]) < 1.41*amp*n
        near(float(r["total_W"]), 2*float(r["optimistic_delivered_W"]))
    for r in rows(11):
        # 11.424 GHz for 250 ns gives 2,856 buckets in a train.
        joules = 2856*4.376e-12*float(r["charge_factor"])*129e6
        near(r["beam_W"], joules*float(r["repetition_Hz"]))
    for r in rows(12):
        near(r["retention"], 2**(-float(r["gap_nm"])/float(r["half_nm"])))

    # 13–18. Check peak vs average, eV/electron, and collection planes.
    for r in rows(13):
        near(float(r["required_peak_A"])*float(r["delivered_W"])/.1, 500)
    bulk = rows(14)
    assert len({r["element"] for r in bulk}) == 92
    assert sum(r["band_possible"] == "True" for r in bulk) == 9
    for r in bulk:
        near(float(r["power_at_100mA_W"])/.1, float(r["energy_ceiling_eV"]))
    for r in rows(15):
        near(float(r["required_Hz"])*float(r["delivered_W"])/float(r["Hz"]), 500)
    for r in rows(16):
        near(float(r["required_hemisphere_W"])*float(r["delivered_W"]),
             500*702*float(r["source_multiplier"]))
    for r in rows(17):
        near(float(r["required_EUV_J_per_pulse"])*float(r["Hz"])*float(r["transfer"]), 500)
    for r in rows(18):
        near(float(r["required_photons_per_electron"])*float(r["current_A"])
             * float(r["transfer"])*photon/e, 500)

    # 19. Sum diagonal and off-diagonal field correlations at the 90% threshold.
    for r in rows(19):
        n = int(r["count"])
        variance = (2*pi*float(r["rms_for_90pct_nm"])/13.5)**2
        near((n+n*(n-1)*exp(-variance))/(n*n), .9)

    # 20. Confirm both the screened maximum and the energy-window failure.
    screen = rows(20, "screen")
    assert len(screen) == 622
    assert .164 < max(float(r["delivered_b1_W"]) for r in screen) < .165
    for r in rows(20, "energy"):
        assert float(r["window_eV"]) < float(r["required_eV"])
        assert float(r["tracking_ceiling_W"]) < 500
    print("Budget checks 01-20 OK")
