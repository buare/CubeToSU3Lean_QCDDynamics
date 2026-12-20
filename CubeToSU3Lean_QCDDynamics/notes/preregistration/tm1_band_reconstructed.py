#!/usr/bin/env python3
"""Reconstruct the TM1 P2 curve band from the frozen v1 formulas.

RECONSTRUCTED FROM THE FROZEN FORMULA. This is not the original `tm1_curve.py`,
which was not found. It uses only (R1) and (R2) of PREREGISTRATION_TM1.md §2
and the s13 range of §3; the frozen registration files are not changed.

    (R1) sin^2 theta12 = (1 - 3 s13^2) / (3 (1 - s13^2))
    (R2) cos delta = (1/6 - s12^2 c23^2 - c12^2 s23^2 s13^2)
                     / (2 s12 c12 s23 c23 s13)      (PDG parametrization)

For each sin^2 theta23 on a 0.005 grid it prints, as CSV, the two delta
branches at the central s13^2 = 0.02195 and the band they sweep as s13^2 runs
over its 3 sigma range 0.02023-0.02376 (NuFIT 6.0 NO, as in v1). Columns are
empty where (R2) has no real solution. Standard library only.

Usage:
    python3 tm1_band_reconstructed.py           # CSV to stdout
    python3 tm1_band_reconstructed.py --check   # compare with v1 §3 table
"""
import math
import sys

S13SQ_CENTRAL = 0.02195
S13SQ_LO, S13SQ_HI = 0.02023, 0.02376
S13SQ_STEPS = 400


def sin2_theta12(s13sq):
    """(R1)."""
    return (1 - 3 * s13sq) / (3 * (1 - s13sq))


def cos_delta(s13sq, s23sq):
    """(R2); may lie outside [-1, 1], meaning no real delta."""
    s12sq = sin2_theta12(s13sq)
    c12sq, c23sq = 1 - s12sq, 1 - s23sq
    num = 1 / 6 - s12sq * c23sq - c12sq * s23sq * s13sq
    den = 2 * math.sqrt(s12sq * c12sq * s23sq * c23sq * s13sq)
    return num / den


def delta_low(s13sq, s23sq):
    """The branch in [0, 180] degrees; the other branch is 360 minus it."""
    c = cos_delta(s13sq, s23sq)
    if abs(c) > 1:
        return None
    return math.degrees(math.acos(c))


def band(s23sq):
    """Min and max of the low branch over the s13 3 sigma range."""
    vals = []
    for k in range(S13SQ_STEPS + 1):
        s13sq = S13SQ_LO + (S13SQ_HI - S13SQ_LO) * k / S13SQ_STEPS
        d = delta_low(s13sq, s23sq)
        if d is not None:
            vals.append(d)
    if not vals:
        return None
    return min(vals), max(vals), len(vals) == S13SQ_STEPS + 1


def fmt(x):
    return "" if x is None else f"{x:.2f}"


def table():
    print("# RECONSTRUCTED FROM THE FROZEN FORMULA (PREREGISTRATION_TM1.md R1, R2); "
          "not the original tm1_curve.py")
    print("sin2_theta23,delta_low_central,delta_high_central,"
          "band_low_min,band_low_max,band_high_min,band_high_max,"
          "band_covers_full_s13_range")
    for i in range(60, 141):  # 0.300 ... 0.700
        s23sq = i * 0.005
        d = delta_low(S13SQ_CENTRAL, s23sq)
        b = band(s23sq)
        row = [f"{s23sq:.3f}", fmt(d), fmt(None if d is None else 360 - d)]
        if b is None:
            row += ["", "", "", "", ""]
        else:
            lo, hi, full = b
            row += [fmt(lo), fmt(hi), fmt(360 - hi), fmt(360 - lo), str(full)]
        print(",".join(row))


def check():
    """Compare with the key values printed in v1 §3 (P1 and the P2 table)."""
    ok = True
    s12 = sin2_theta12(S13SQ_CENTRAL)
    print(f"P1: sin^2 theta12 = {s12:.4f} (v1: 0.3184)")
    ok &= round(s12, 4) == 0.3184
    expected = {0.45: 102.8, 0.47: 97.6, 0.50: 90.0, 0.53: 82.4, 0.561: 74.3}
    for s23sq, d_v1 in expected.items():
        d = delta_low(S13SQ_CENTRAL, s23sq)
        match = round(d, 1) == d_v1
        ok &= match
        print(f"sin^2 theta23 = {s23sq}: delta = {d:.1f} / {360 - d:.1f} "
              f"(v1: {d_v1} / {360 - d_v1:.1f}) {'ok' if match else 'MISMATCH'}")
    print("all match" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    if "--check" in sys.argv[1:]:
        sys.exit(check())
    table()
