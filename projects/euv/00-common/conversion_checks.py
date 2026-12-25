"""Alternative calculations for routes 21–25, run on regenerated tables."""
import cmath
import csv
import math


def check_conversions(root):
    def records(pattern):
        with next(root.glob(pattern)).open() as f:
            return list(csv.DictReader(f))

    def near(x, y, tol=1e-9):
        assert math.isclose(x, y, rel_tol=tol, abs_tol=1e-13), (x, y)

    for row in records("21-*/results.csv"):
        length = float(row["cm"])
        samples = 50000
        count = 0
        for j in range(samples):
            w = 91 + 83 * ((j + .5)/samples)**2
            inv_square = (1-length)/400**2 + length/w**2
            count += 1/13.635**2 <= inv_square <= 1/13.365**2
        assert abs(count/samples-float(row["illustrative_band_fraction"])) < 2/samples
        near(float(row["all_in_band_drive_W"])*43e-6/5.6*float(row["transport"]), 500)

    for row in records("22-*/results.csv"):
        path = list(map(float, row["path_nm"].split(">")))
        assert path[-1] == 13.5
        power = float(row["input_W"])*.4
        for _ in path[3:]:
            power *= float(row["required_geometric_mean"])
        near(power*float(row["transport"]), 500)

    for row in records("23-*/results.csv"):
        w = float(row["fundamental_nm"])
        accepted = [h for h in range(1, 201) if 13.365 <= w/h <= 13.635]
        assert accepted == list(map(int, row["orders"].split("+")))
    for row in records("23-*/propagation.csv"):
        # Midpoint quadrature in optical depth units.
        n = 20000
        dz = float(row["optical_depth"])/n
        a = .5 + 1j*float(row["mismatch_over_mu"])
        amplitude = sum(cmath.exp(-a*(j+.5)*dz) for j in range(n))*dz
        near(abs(amplitude)**2/4, float(row["relative_to_matched_infinite"]), 1e-6)

    for row in records("24-*/results.csv"):
        n = int(row["stages"])
        assert (1+float(row["shift_cap"]))**(n-1) < 64 <= (1+float(row["shift_cap"]))**n
        power = float(row["seed_W"])
        lost = work = 0
        for _ in range(n):
            work += power*(float(row["ratio"])-1)
            power *= float(row["ratio"])
            lost += power*(1-float(row["survival"]))
            power *= float(row["survival"])
        near(work, float(row["work_W"]))
        near(lost, float(row["lost_before_delivery_W"]))
        near(power*float(row["transport"]), 500)

    for row in records("25-*/results.csv"):
        p, dn, dg = [float(row[k]) for k in ("p","phase_offset","group_offset")]
        # Solve outgoing dispersion for frequency given the front, then
        # differentiate numerically with incident k linearized at the carrier.
        def frequency(s, y):
            k = dn+s+(dg+s)*(y-1)
            a = s*(2-s)
            return ((1-s)*k+math.sqrt(k*k+a*p))/a
        for key, nm in [("min_slip",13.365),("one_minus_b",13.5),("max_slip",13.635)]:
            near(800/frequency(float(row[key]), 1), nm)
        s = float(row["one_minus_b"])
        delta = 1e-5
        slope = (frequency(s,1+delta)-frequency(s,1-delta))/(2*delta)
        near(slope*.441*13.5e-9/(299792458*30e-15),float(row["fractional_FWHM"]),1e-6)
    for row in records("25-*/tradeoff.csv"):
        width = float(row["fractional_FWHM"])
        cost = float(row["ionization_per_witness"])
        near(width*cost*float(row["duration_fs"]), 55.54138140049214)
        probe = float(row["witness_W"])
        near(probe+probe*cost/float(row["ionization_utilization"]), 1e5)
        near(float(row["required_mode_energy_per_witness"])*float(row["trial_delivered_W"]), 500)
    for row in records("25-*/hydrogen.csv"):
        assert float(row["group_max"])/float(row["phase_max"]) < 1.048
        assert float(row["cost_min"]) > 140.508
        assert float(row["ceiling_W_at_100kW"]) < 353.34
        near(float(row["minimum_input_W"])*float(row["ceiling_W_at_100kW"]), 500*1e5)
    print("Independent conversion checks 21-25 OK")
