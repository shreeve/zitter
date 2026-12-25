"""Audit the 200 Hz trace and compute the required high-rate measurements.
No high-rate lithium traces are synthesized. See EVIDENCE.md for provenance.
"""
import csv
import hashlib
from pathlib import Path
from statistics import mean, pstdev

from model import FULL, REFERENCE, RETURNED, STORED, goal, save, scenarios

TRACE_SHA = "cd7bb2f876814dc854f56014248be878418252f06e2e04b32b163300b3dc2879"


def trace():
    source = Path("evidence/markers.csv")
    if hashlib.sha256(source.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != TRACE_SHA:
        raise ValueError("check the published Figure 3 transcription")
    with source.open() as stream:
        points = list(csv.DictReader(stream))
    assert len(points) == 51
    values = []
    for i, row in enumerate(points):
        ms = float(row["nominal_ms"])
        assert ms == 5*i
        assert abs(float(row["x_px"]) - (65+347*ms/250)) <= 1.5
        values.append((264-float(row["y_px"]))*1.4/230)
    return values


def summarize(values):
    rows = []
    for label, v in (("plotted", values), ("first_50", values[:-1]), ("last_50", values[1:])):
        windows = [mean(v[i:i+10]) for i in range(len(v)-9)]
        rows.append((label, len(v), mean(v), pstdev(v)/mean(v), min(v), max(v),
                     min(windows), max(windows), mean(v[:10]), mean(v[-10:])))
    save("burst.csv", "selection points mean_normalized population_cv minimum maximum "
         "lowest_10_mean highest_10_mean first_10_mean last_10_mean", rows)


def thresholds():
    rows = []
    for hz in (5000, 6000):
        x = scenarios()[f"stress_{hz//1000}k"]
        assert hz == x.hz
        required = goal/(x.shots*x.throughput*x.captured)
        # With raw diode charge and all other calibration terms fixed, inferred
        # energy is proportional to the fraction assigned to the target line.
        critical_fraction = .69 * required/(REFERENCE*x.yield_ratio)
        rows.append((hz, hz/200, x.shots, STORED*hz, (STORED-RETURNED)*x.shots,
                     REFERENCE*x.shots, REFERENCE*x.shots*x.captured*x.throughput,
                     x.delivered, goal/x.shots, required, required/REFERENCE,
                     1000*required/FULL, critical_fraction,
                     x.shots*8*3600, 1-goal/x.delivered))
    save("thresholds.csv", "active_Hz rate_vs_200Hz mean_Hz active_stored_W "
         "net_recharge_W full_yield_source_W full_yield_IF_W retained_90pct_IF_W "
         "min_IF_J min_source_J min_retention min_open_mean_mJ_sr "
         "min_calibration_fraction_at_90pct shots_8h allowable_extra_loss_at_90pct", rows)


if __name__ == "__main__":
    summarize(trace())
    thresholds()
