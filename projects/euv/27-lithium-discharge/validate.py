"""Independent checks on the regenerated tables and synthetic instrument inputs."""
import csv
from decimal import Decimal as D
from io import StringIO
from math import cos, exp, isclose, log, pi, radians, sin, sqrt
from pathlib import Path

from measure import evaluate
from model import Case


def read(file):
    with Path(file).open() as stream:
        return list(csv.DictReader(stream))


def near(x, y, tol=1e-9):
    assert isclose(float(x), float(y), rel_tol=tol, abs_tol=1e-12), (x, y)


def tables():
    cases = {row["case"]: row for row in read("results.csv")}
    legacy = read("../26-stimulated-lithium/collector.csv")
    for name in ("wide_idealized", "two_losses", "three_losses"):
        r = cases[name]
        match, = [v for v in legacy if float(v["active_Hz"]) == 4000
                  and float(v["transfer"]) == .5 and float(v["duty"]) == float(r["duty"])
                  and float(v["clear_fraction"]) == float(r["clear"])
                  and float(v["line_retention"]) == float(r["line_retention"])]
        near(match["delivered_W"], r["delivered_W"])
    for row in cases.values():
        r = {k: float(v) for k, v in row.items() if k != "case"}
        per_sr = .76*r["line_retention"]/(4*pi)
        capture = per_sr*r["nominal_sr"]*r["clear"]
        for key in ("gas", "mirror", "other", "pupil"):
            capture *= r[key]
        near(capture*r["active_Hz"]*r["duty"], r["delivered_W"])
        for key in ("active_Hz", "nominal_sr", "optical_product"):
            near(r["delivered_W"]*r["required_"+key]/r[key], 500)
        near(r["required_line_J"]*r["delivered_W"], 500*.76*r["line_retention"])
        near(r["required_IF_mJ"]*r["active_Hz"]*r["duty"], 500000)
    assert .39788735 < 5/(4*pi) < .39788736
    assert 4963 < float(cases["stress"]["required_active_Hz"]) < 4964
    p = float(cases["stress_5k"]["delivered_W"])
    assert p > 500 > .99*p

    # Integrate in polar angle instead of using antiderivatives in cosine.
    for row in read("geometry.csv"):
        r = {k: float(v) for k, v in row.items()}
        start = radians(r["central_hole_deg"])
        step = (radians(r["outer_deg"])-start)/10000
        angles = (start+(j+.5)*step for j in range(10000))
        integral = sum(sin(t)*(1+r["quadrupole"]*(3*cos(t)**2-1)/2)
                       for t in angles)*step/2
        near(integral, r["angular_fraction_before_spokes"], 1e-8)
        near(r["fixed_axial_reading_W"]*(1+r["quadrupole"]), r["stress_W"])
        near(r["fixed_equatorial_reading_W"]*(1-r["quadrupole"]/2), r["stress_W"])

    for row in read("recovery.csv"):
        r = {k: float(v) for k, v in row.items() if k != "case"}
        near(sum(r[k] for k in ("non_line_W", "rejected_line_W", "delivered_W",
                                "charger_loss_W")), r["charger_input_W"])
        near(r["reused_W"]+r["charger_input_W"]*r["charger_eff"], r["stored_W"])
        near(r["delivered_W"], cases[row["case"]]["delivered_W"])
        assert r["non_line_W"] >= 0 and r["rejected_line_W"] >= 0

    for row in read("limits.csv"):
        r = {k: float(v) for k, v in row.items()}
        shots = r["min_active_Hz"]*.9
        near(shots*r["IF_J"], 500)
        supply = r["efficiency"]*r["charger_limit_W"]
        near((25-r["min_return_J"])*shots, min(25*shots, supply))
        near(r["charger_limited_W_at_reported_return"]*24.919, supply*r["IF_J"])

    for row in read("radiance.csv"):
        # Independent Planck calculation in frequency units.
        c, h, e = 299792458., 6.62607015e-34, 1.602176634e-19
        nu = c/13.5e-9
        factor = 2*h*nu**3/c**2 * nu*float(row["equivalent_nm"])/13.5
        energy = factor*float(row["equivalent_ns"])*1e-9
        temp = float(row["brightness_kT_eV"])
        near(energy/(exp(h*nu/(e*temp))-1), row["required_J_m2_sr"])

    for row in read("spectrum.csv"):
        width = float(row["FWHM_nm"])
        center = 13.5+float(row["offset_nm"])
        dx = .27/20000
        integral = sum(exp(-4*log(2)*((13.365+(i+.5)*dx-center)/width)**2)
                       for i in range(20000))*dx*sqrt(4*log(2)/pi)/width
        near(integral, row["fraction_in_window"], 1e-7)


def published():
    marks = read("evidence/markers.csv")
    # Scale cancels from the coefficient of variation. Use raw pixel moments.
    v = [264 - float(m["y_px"]) for m in marks]
    for r, selection in zip(read("burst.csv"), (v, v[:-1], v[1:]), strict=True):
        n = len(selection)
        assert n == int(r["points"])
        cv = sqrt(n*sum(y*y for y in selection)/sum(selection)**2-1)
        near(cv, r["population_cv"])
        assert .054 < cv < .060
    cases = {r["case"]: r for r in read("results.csv")}
    for r, hz in zip(read("thresholds.csv"), (5000, 6000), strict=True):
        row = cases[f"stress_{hz//1000}k"]
        assert int(r["active_Hz"]) == hz
        near(r["min_source_J"], row["required_line_J"])
        near(r["retained_90pct_IF_W"], row["delivered_W"])
        near(float(r["full_yield_IF_W"])*float(r["min_retention"]), 500)
        near(float(r["min_open_mean_mJ_sr"])*4.5*.457002*hz*.9/1000, 500)
        near(float(r["min_calibration_fraction_at_90pct"]) *
             float(row["delivered_W"])/.69, 500)
        near(float(r["shots_8h"])*float(r["min_IF_J"]), 500*8*3600)


def instrument():
    # Entirely synthetic, not experimental data.
    def trial(signal, seconds=1, shift=".001", drop=None):
        lines = ["lo_nm,hi_nm,energy_J,error_J"]
        for i in range(-25, 25):
            if i != drop:
                lo = D("13.5")+D(".01")*i
                energy, error = signal.get(i, (0, 0))
                lines.append(f"{lo},{lo+D('.01')},{energy},{error}")
        return evaluate(StringIO("\n".join(lines)), D(seconds), D(shift))

    pulse = {0: (510, 5)}
    test = trial(pulse)
    assert test["min_W"] == 505 and test["max_W"] == 515
    assert test["decision"] == "clears binned screen"
    assert trial(pulse, 2)["decision"] == "below power target"
    assert trial({0: (500, 1)})["decision"] == "inconclusive"
    assert trial({13: (520, 1)})["min_W"] == 0
    assert trial({0: (510, 5), 17: (300, 0)})["decision"] == "inconclusive"
    assert trial({i: (20, 0) for i in range(-15, 15)})["decision"] == "inconclusive"
    for bad in (lambda: trial(pulse, drop=1), lambda: trial(pulse, 0),
                lambda: trial(pulse, shift="-.01"), lambda: trial({0: ("NaN", 0)}),
                lambda: Case(hz=0), lambda: Case(sr=13), lambda: Case(pupil=1.1)):
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    tables()
    published()
    instrument()
    print("Lithium trace, rate, collection, energy, radiance, and spectral checks OK")
