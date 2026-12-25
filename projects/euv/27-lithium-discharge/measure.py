"""Bound in-band power from a calibrated, time-integrated spectrum at the interface."""
import argparse
import csv
from decimal import Decimal
from pathlib import Path

D = Decimal
LOW, HIGH = D("13.365"), D("13.635")
FIELDS = ["lo_nm", "hi_nm", "energy_J", "error_J"]


def evaluate(stream, seconds, shift):
    """Use whole bins for bounds. No distribution within a bin is assumed for watts."""
    if not (seconds.is_finite() and seconds > 0 and shift.is_finite() and shift >= 0):
        raise ValueError("require positive elapsed time and nonnegative wavelength error")
    reader = csv.DictReader(stream)
    if reader.fieldnames != FIELDS:
        raise ValueError("expected " + ",".join(FIELDS))
    bins = []
    lower = upper = D(0)
    for raw in reader:
        if None in raw or None in raw.values():
            raise ValueError("wrong column count")
        lo, hi, energy, error = (D(raw[k]) for k in FIELDS)
        if not all(v.is_finite() for v in (lo, hi, energy, error)):
            raise ValueError("non-finite bin")
        if not (0 < lo < hi and energy >= 0 and error >= 0):
            raise ValueError("invalid bin limits or energy")
        if bins and lo != bins[-1][1]:
            raise ValueError("bins must be ordered and contiguous")
        minimum, maximum = max(0, energy-error), energy+error
        if lo-shift >= LOW and hi+shift <= HIGH:
            lower += minimum
        if lo-shift < HIGH and hi+shift > LOW:
            upper += maximum
        bins.append((lo, hi, minimum/(hi-lo), maximum/(hi-lo)))
    if not bins or bins[0][0]+shift >= LOW or bins[-1][1]-shift <= HIGH:
        raise ValueError("include guard bands beyond the full window and calibration error")

    # Conservative span of all bins possibly above half maximum, even across gaps.
    # This is a resolved histogram test. Instrument resolution still matters.
    peak_floor = max(b[2] for b in bins)
    possible = [b for b in bins if 2*b[3] >= peak_floor]
    left, right = possible[0][0]-shift, possible[-1][1]+shift
    resolved = (peak_floor > 0 and possible[0] != bins[0] and possible[-1] != bins[-1]
                and len(bins) >= 5 and max(b[1]-b[0] for b in bins) <= D(".027"))
    width_ok = resolved and left >= LOW and right <= HIGH
    if upper < 500*seconds:
        decision = "below power target"
    elif lower >= 500*seconds and width_ok:
        decision = "clears binned screen"
    else:
        decision = "inconclusive"
    return {"min_W": lower/seconds, "max_W": upper/seconds,
            "outer_half_max_span_nm": right-left, "resolved_in_window": width_ok,
            "decision": decision}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectrum", type=Path)
    parser.add_argument("--elapsed-s", type=D, required=True)
    parser.add_argument("--shift-nm", type=D, required=True)
    args = parser.parse_args()
    with args.spectrum.open(newline="") as stream:
        result = evaluate(stream, args.elapsed_s, args.shift_nm)
    for key, value in result.items():
        print(key, value)


if __name__ == "__main__":
    main()
