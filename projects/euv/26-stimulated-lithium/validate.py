"""Cross-check the regenerated tables without importing the forward model."""
import csv
from math import exp, isclose, log, pi, sqrt


def rows(file):
    with open(file + ".csv") as stream:
        return [{k: float(v) for k, v in row.items()} for row in csv.DictReader(stream)]


def near(x, y, tol=1e-9):
    assert isclose(x, y, rel_tol=tol, abs_tol=1e-12), (x, y)


def check():
    inv, = rows("inventory")
    assert 13.365 < inv["line_nm"] < 13.635
    lifetime = inv["upper_lifetime_ps"]
    near(exp(-inv["time_to_transparency_ps"]/lifetime), .75)
    assert inv["transit_ps"] > inv["time_to_transparency_ps"]
    assert 1.69 < inv["max_path_mm"] < 1.70

    # Numerical peak search in 0.1 eV increments independent of analytic optimum.
    def coefficient(energy):
        threshold = 122.45435913
        return (5.9309696e7 * sqrt(energy) * 4.5e-14
                * log(energy/threshold)/(energy*threshold))

    k = max(coefficient(i/10) for i in range(1225, 25001))
    for row in rows("steady"):
        near(k, row["max_k_cm3_s"], 1e-6)
        b = row["b_must_exceed"]
        # Upper and lower balances meet at transparency U = 3 L.
        ground = row["I1_s"]
        upper = 3 * row["I2_over_I1"] * ground
        near(b*(ground+upper), upper + 3e12/lifetime)
        assert bool(row["threshold_below_one"]) == (ground > 3e12/lifetime)

    # Directly evolve fresh ions, then average extraction by midpoint quadrature.
    seen = set()
    for r in rows("timing"):
        seen.add(r["budget_pass"])
        branch = r["upper_branch"] * (1-r["initial_ground"])
        n = 65536 if r["span_ps"] else 1
        d = sum(max(0., branch*exp(-(r["delay_ps"] + (j+.5)*r["span_ps"]/n)
                                  / lifetime) - .75) for j in range(n))/n
        near(d, r["directed_fraction"], 2e-6)
        near(1520*(d+(1-d)*r["sr"]/(4*pi)), r["delivered_W"], 1e-7)
        assert bool(r["budget_pass"]) == (r["delivered_W"] >= 500)
    assert seen == {0, 1}

    for r in rows("results"):
        f = r["sr"]/(4*pi)
        near(r["required_Hz"] * .76 * (.25 + .75*f) * r["transfer"], 500)
        d = r["required_directed_fraction"]
        near((d+(1-d)*f)*r["transfer"]*r["line_W"],
             max(500, r["isotropic_delivered_W"]))

    for r in rows("reservoir"):
        # Recover the line-integrated cross section by spectral quadrature.
        dx = .001
        shape = sum(exp(-4*log(2)*(i*dx)**2) for i in range(-5000,5001))*dx
        integral = r["sigma_m2"]*shape*r["fractional_FWHM"]*299792458/13.5e-9
        near(integral, (13.5e-9)**2*1e12/lifetime/(8*pi))
        ions = r["ideal_extracted_J"] * inv["photons_per_pulse"]/.76 * 4
        near(ions*r["sigma_m2"]/(pi*.00015**2), 5.5)
        assert r["ideal_extracted_J"] <= .001838

    assert .03023 <= .38/(4*pi) <= .03024 and .03/(4*pi) >= .002387
    for r in rows("comparison"):
        d = r["redirected_J"]
        f = r["sr"]/(4*pi)
        near(.76*(r["sr"]+r["equivalent_extra_sr"])/(4*pi), r["accepted_J"])
        near(2000*(d+(.76-d)*f), r["delivered_W"])
        if r["sr"] == .38:
            assert r["delivered_W"] < 50 and r["equivalent_extra_sr"] < .03
    collectors = rows("collector")
    for r in collectors:
        accepted = 5*r["clear_fraction"]/(4*pi)
        near(r["avg_stored_W"]*.0304*r["line_retention"]*accepted*r["transfer"],
             r["delivered_W"])
        near(r["required_clear_sr"]*r["delivered_W"], 500*5*r["clear_fraction"])
        assert bool(r["budget_pass"]) == (r["delivered_W"] >= 500)
    assert {r["budget_pass"] for r in collectors} == {0, 1}
    print("Lithium rate, timing, photon inventory, and delivery checks OK")


if __name__ == "__main__":
    check()
