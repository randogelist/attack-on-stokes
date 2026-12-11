"""Test the MZ-24 and MZ-25 inequalities on a certified base-five prefix.

Input is an ASCII file of fractional digits, optionally prefixed by "1.". For each shift
h, retain 32 further digits so the exact distance lies in a rational interval.
Report best approximation exponents restricted to numerator coprime to five.
Only the printed approximation exponents are rounded. The maximizers and
threshold comparisons are certified by disjoint outward enclosures.
"""

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from pathlib import Path

GUARD = 32
BASE = 5 ** GUARD
THRESHOLDS = ((17, 1), (1, 1), (1, 10), (1, 100), (1, 1000),
              (1, 10000), (1, 100000))
with localcontext() as _ctx:
    _ctx.prec = 55
    _log5 = Decimal(5).ln()
    LOG5_LO, LOG5_HI = _log5.next_minus(), _log5.next_plus()


def score_interval(lo, hi, h):
    """Enclose -log_5(distance)/h; lo/BASE <= distance <= hi/BASE."""
    if lo <= 0:
        raise ArithmeticError("More guard digits are needed at this shift")
    with localcontext() as ctx:
        ctx.prec = 55
        log5 = Decimal(5).ln()
        low_log5, high_log5 = log5.next_minus(), log5.next_plus()
        loglo = Decimal(lo).ln().next_minus()
        loghi = Decimal(hi).ln().next_plus()
        # Decimal.ln is correctly rounded to nearest; outward neighboring
        # decimals enclose it. The two quotients below use directed rounding.
        ctx.rounding = ROUND_CEILING
        high_ratio = loghi / low_log5
        ctx.rounding = ROUND_FLOOR
        low = (Decimal(GUARD) - high_ratio) / h
        low_ratio = loglo / high_log5
        ctx.rounding = ROUND_CEILING
        high = (Decimal(GUARD) - low_ratio) / h
        return low, high


def distance_limits(digits, h):
    """Return scaled distance bounds and rounding direction for reduced a."""
    v = 0
    for d in digits[h:h + GUARD]:
        v = 5 * v + d
    left = (v, v + 1, "floor")
    right = (BASE - v - 1, BASE - v, "ceil")
    if digits[h - 1] == 0:
        return right
    if digits[h - 1] == 4:
        return left
    if left[1] <= right[0]:
        return left
    if right[1] <= left[0]:
        return right
    # The prefix straddles the midpoint. Both numerators are primitive.
    return min(left[0], right[0]), min(left[1], right[1]), "nearest"


def compare_threshold(lo, hi, h, num, den):
    """Decide the strict threshold with a certified comparison."""
    power = GUARD * den - num * h
    if power < 0:
        if lo > 0:
            return False
        raise ArithmeticError(f"Unresolved threshold at shift {h}")
    if den >= 10000 and power % den:
        # Bracket exp((power/den)*log(5)) to avoid repeatedly raising a
        # 32-digit base-five integer to its 10,000th or 100,000th power.
        # Decimal.exp rounds correctly to nearest; outward neighbors enclose
        # the endpoints. Ambiguous cases fall through to exact integers.
        with localcontext() as ctx:
            ctx.prec = 55
            ctx.rounding = ROUND_FLOOR
            low_cutoff = (LOG5_LO * power / den).exp().next_minus()
            if hi < low_cutoff:
                return True
            ctx.rounding = ROUND_CEILING
            high_cutoff = (LOG5_HI * power / den).exp().next_plus()
            if lo >= high_cutoff:
                return False
    if power % den == 0:
        cutoff = 5 ** (power // den)
        if hi < cutoff:
            return True
        if lo >= cutoff:
            return False
        raise ArithmeticError(f"Unresolved threshold at shift {h}")
    cutoff = 5 ** power
    if hi ** den < cutoff:
        return True
    if lo ** den >= cutoff:
        return False
    raise ArithmeticError(f"More digits needed at shift {h}")


def run(digits, end):
    if not 1 <= end <= len(digits) - GUARD:
        raise ValueError(f"Need at least {end + GUARD} digits")
    # The largest initial run of zeros/fours after h determines an integer
    # bracket for -log_5(distance). A nonprimitive close endpoint is excluded.
    band_starts = []
    start = 1
    while start <= end:
        band_starts.append(start)
        start *= 10
    maxima = {}
    counts = {t: 0 for t in THRESHOLDS}
    lasts = {t: None for t in THRESHOLDS}
    longest_zero = longest_four = 0
    zeros = fours = 0
    for d in reversed(digits[end:end + GUARD]):
        zeros = zeros + 1 if d == 0 else 0
        fours = fours + 1 if d == 4 else 0

    # Process increasing h so lower score bounds prune most late candidates.
    # Initial tail lengths for each h are computed once in a backward pass.
    lengths = bytearray(end + 1)
    for h in range(end, 0, -1):
        longest_zero, longest_four = max(longest_zero, zeros), max(longest_four, fours)
        extreme = max(zeros if digits[h - 1] != 0 else 0,
                      fours if digits[h - 1] != 4 else 0)
        if extreme >= GUARD:
            raise ArithmeticError(f"At least {GUARD} guard digits agree at {h}")
        lengths[h] = extreme
        d = digits[h - 1]
        zeros = zeros + 1 if d == 0 else 0
        fours = fours + 1 if d == 4 else 0

    band = 1
    for h in range(1, end + 1):
        if h == 10 * band:
            band = h
        r = lengths[h]
        previous = maxima.get(band)
        # Compare (r+1)/h with the current certified score lower bound.
        # as_integer_ratio and cross-multiplication avoid rounding here.
        contender = previous is None or (r + 1) * previous[5] >= h * previous[4]
        limits = None
        if contender:
            limits = distance_limits(digits, h)
            low, high = score_interval(limits[0], limits[1], h)
            if previous is None or low > previous[2]:
                n, d = low.as_integer_ratio()
                maxima[band] = (h, low, high, limits[2], n, d)
            elif high >= previous[1]:
                raise ArithmeticError("Unresolved maximizer; increase guard length")
        for t in THRESHOLDS:
            num, den = t
            if (r + 1) * den <= num * h:
                continue
            if r * den > num * h:
                hit = True
            else:
                if limits is None:
                    limits = distance_limits(digits, h)
                hit = compare_threshold(limits[0], limits[1], h, num, den)
            if hit:
                counts[t] += 1
                lasts[t] = h

    print(f"Certified input digits {len(digits)}, tested reduced denominators 5^h for 1 <= h <= {end}")
    print(f"Longest following zero/four runs: {longest_zero} and {longest_four}")
    for b in band_starts:
        h, low, high, side, _, _ = maxima[b]
        left, right = 1 + low, 1 + high
        # Verify the rounded value is the same at both ends.
        if f"{left:.10f}" != f"{right:.10f}":
            raise ArithmeticError("Unresolved displayed exponent")
        print(f"band {b}..{min(end,10*b-1)}: h={h}, exponent={left:.10f}, numerator={side}")
    for t in THRESHOLDS:
        print(f"strict exponent > 1+{t[0]}/{t[1]}: {counts[t]} hits, last h={lasts[t]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--end", type=int)
    args = parser.parse_args()
    raw = b"".join(args.prefix.read_bytes().split())
    raw = raw.removeprefix(b"1.")
    if not raw or any(c < 48 or c > 52 for c in raw):
        raise ValueError("Expected fractional base-five digits 0 through 4")
    digits = bytes(c - 48 for c in raw)
    run(digits, len(digits) - GUARD if args.end is None else args.end)


if __name__ == "__main__":
    main()
