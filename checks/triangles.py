#!/usr/bin/env python3
"""Exact finite checks for the binary and ternary residue grid.

Python 3.9+ standard library only. Two finite calculations compare the
modular grid with its triangle representation. The large tests enumerate
each shifted child rectangle without scanning the entire parent. No test
here certifies the number-theoretic input or the infinite claim.
"""

from collections import Counter
from dataclasses import dataclass, replace
from math import gcd


def require(test, reason):
    if not test:
        raise ValueError(reason)


def rows(height, p):
    """Least M such that 3**M >= 2**(512*p*height), without logarithms."""
    target = 1 << (512 * p * height)
    lo, hi = 0, 512 * p * height
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if pow(3, mid) < target:
            lo = mid
        else:
            hi = mid
    require(pow(3, hi - 1) < target <= pow(3, hi), "row ceiling")
    return hi


def counted(numerator, h, denominator=24):
    modulus = 1 << h
    r = numerator & (modulus - 1)
    return denominator * min(r, modulus - r) >= modulus


@dataclass(frozen=True)
class Triangle:
    # xi = a - error/3**v, with signed nonzero error.
    # The side is u - log_2(4*abs(error)).
    u: int
    v: int
    error: int


def triangle(value, h, j, height):
    """Canonical record from a grid point with value = a*3**j."""
    power = 1 << h
    nearest = (value + power // 2) >> h
    error = value - (nearest << h)
    require(0 < 4 * abs(error) < power, "strict recording threshold")
    if nearest == 0:
        u = height
    else:
        u = min(height, h + (nearest & -nearest).bit_length() - 1)
    v = j
    while v and nearest % 3 == 0:
        nearest //= 3
        error //= 3
        v -= 1
    return Triangle(u, v, error)


def direct(a, height, p):
    """Read each modular distance and each actual consecutive bit pair."""
    records = set()
    hits = set()
    points = set()
    value = a
    for j in range(rows(height, p)):
        allocation = Counter()
        changes = set()
        for h in range(1, height + 1):
            modulus = 1 << h
            r = value % modulus
            if ((value ^ (value << 1)) >> (h - 1)) & 1:
                changes.add(h)
            require((h in changes) == (modulus <= 4 * r < 3 * modulus),
                    "digit identity")
            if not counted(value, h, 4):
                records.add(triangle(value, h, j, height))
                points.add((h, j))
            if counted(value, h):
                hits.add((h, j))
                # Up to three doublings modulo one reach a bit change.
                k = max(i for i in changes if i <= h)
                require(h - k <= 3, "doubling distance")
                allocation[k] += 1
        require(max(allocation.values()) <= 4, "digit charge multiplicity")
        value *= 3
    return records, hits, points


def geometry(a, height, p, records, direct_hits, direct_points):
    """Rebuild the strict grid from triangles and count covered cells.

    For a cell based at (-h,j*theta), its far corner replaces 4 by 24
    in the strict triangle inequality. Equality is impossible there.
    Hence the area missed is at most theta times the number of hits.
    The number of lattice points along a half-open horizontal base is
    the ceiling of its side. We charge those points, not a rounded log.
    """
    length = rows(height, p)
    # Cache only the low bits and an exact positivity bound. Neighboring
    # triangles repeatedly ask for the same power of three.
    power = 1 << height
    low = a % power
    capped = min(a, power)
    numerators = []
    for _ in range(length):
        numerators.append((low, capped))
        low = 3 * low % power
        capped = min(3 * capped, power)
    owner = set()
    covered = set()
    base_zero = 0
    charged = set()
    for rec in records:
        u, v, e = rec.u, rec.v, rec.error
        require(1 <= u <= height and 0 <= v < length, "record location")
        require(0 < 4 * abs(e) < 1 << u, "positive side")
        require(not v or e % 3 != 0, "denominator reduction")
        lo, cap = numerators[v]
        numerator = lo - e
        require(cap >= e and numerator % (1 << u) == 0,
                "record arithmetic")
        require(u == height or (numerator >> u) % 2, "numerator reduction")
        ceil_side = u - (4 * abs(e)).bit_length() + 1
        require(1 <= ceil_side <= height, "side bound")
        err = abs(e)
        j = v
        while j < length and 4 * err < 1 << u:
            # Tests 4*err < 2**h including the case of powers of two.
            first = (4 * err).bit_length()
            for h in range(first, u + 1):
                cell = (h, j)
                require(cell not in owner, "overlapping records")
                owner.add(cell)
                if 24 * err < 1 << h:
                    covered.add(cell)
                if j == v and v:
                    prev = (h, v - 1)
                    require(prev in direct_hits, "base missed a charge")
                    require(prev not in charged, "duplicate base charge")
                    charged.add(prev)
            if j == v:
                require(u - first + 1 == ceil_side, "base cardinality")
                if not v:
                    base_zero += ceil_side
            j += 1
            err *= 3
    require(owner == direct_points, "strict grid")
    require(base_zero <= height, "bottom strip bound")
    require(base_zero + len(charged) <= height + len(direct_hits),
            "total side charge")
    require(covered.isdisjoint(direct_hits), "incorrectly covered hit")
    require(len(covered) + len(direct_hits) == height * length,
            "uncovered cell count")


@dataclass(frozen=True)
class Shift:
    band: int
    p: int
    u: int
    v: int
    error: int
    multiplier: int
    a: int


def make_shift(band, p, v, error, residue):
    """Solve m*2**u + error = a*3**v, prescribing low bits of m."""
    child = band // (4096 * p)
    require(gcd(error, 6) == 1 and residue % 2, "construction parity")
    u = band + 2 + (abs(error) - 1).bit_length()
    power = 1 << u
    q = pow(3, v)
    low = 1 << child
    # Residue fixes the first row of the child at its largest bit.
    t = (-(residue * power + error) * pow(low * power, -1, q)) % q
    m = residue + low * t
    a, rem = divmod(m * power + error, q)
    require(not rem and a > 0 and a % 2, "constructed parent")
    return Shift(band, p, u, v, error, m, a)


def shifted(s, parent_denominator=24):
    """Check all shifted cells, including those outside the child count."""
    b, p, u, v = s.band, s.p, s.u, s.v
    e, m, a = s.error, s.multiplier, s.a
    height = u + b
    child = b // (4096 * p)
    length = rows(child, p)
    require(b >= 4096 * p and not (b & (b - 1)), "dyadic child")
    power = 1 << u
    require((4 * abs(e) << b) <= power < (4 * abs(e) << (2 * b)),
            "band membership")
    # theta < 2 and M*theta >= 512*p*height prove the two margins.
    require(2 * v + b <= 512 * p * height and u + child <= height,
            "parent margins")
    require(2 * (v + length) <= 512 * p * height, "child location")
    parent = a * pow(3, v)
    require(triangle(parent, u, v, height) == Triangle(u, v, e),
            "canonical parent record")
    require(m > 0 and m % 2 and parent - (m << u) == e,
            "shift identity")
    small = m
    err = e
    hits = 0
    for _ in range(length):
        require(parent - (small << u) == err, "shift recurrence")
        require(24 * abs(err) < power, "shift tolerance")
        for i in range(1, child + 1):
            den = 1 << i
            r = small % den
            gap = 24 * min(r, den - r) - den
            require(abs(gap) >= 1, "threshold separation")
            target = counted(parent, u + i, parent_denominator)
            require((gap >= 0) == target, "shifted membership")
            hits += int(target)
        parent *= 3
        small *= 3
        err *= 3
    return child * length, hits


def rejects(reason, function, *args):
    try:
        function(*args)
    except ValueError as ex:
        require(str(ex) == reason, "unexpected failure of negative control")
        return
    raise RuntimeError("negative control accepted: " + reason)


def main():
    grids = [(1, 1, 1), (1, 2, 1), (1, 7, 1), (7, 9, 1),
             (3**11, 12, 1), (2**47 - 1, 14, 1), (13, 3, 32)]
    cells, triangles = 0, 0
    for a, height, p in grids:
        records, hits, points = direct(a, height, p)
        geometry(a, height, p, records, hits, points)
        triangles += len(records)
        cells += height * rows(height, p)
    print(f"{len(grids)} full grids, {cells} cells, {triangles} distinct records")

    tests = [
        # band, p, v, signed residue error, low bits of child multiplier
        (4096, 1, 0, 1, 1),
        (4096, 1, 1, -1, 1),
        (8192, 1, 5, 5, 3),
        (16384, 1, 91, -7, 13),
        (32768, 1, 12, 1, 11),
        (32768, 1, 37, -1, 245),
        (131072, 32, 29, 1, 1),
        (262144, 33, 17, -131071, 1),
    ]
    n, count = 0, 0
    for case in tests:
        size, good = shifted(make_shift(*case))
        n += size
        count += good
    print(f"{len(tests)} shifted grids, {n} cells, {count} hits")

    records, hits, points = direct(1, 7, 1)
    first = Triangle(7, 0, 1)
    require(first in records, "zero record")
    rejects("strict grid", geometry, 1, 7, 1, records - {first}, hits, points)
    rejects("overlapping records", geometry, 1, 7, 1,
            [first, first], hits, points)
    rejects("incorrectly covered hit", geometry, 1, 7, 1,
            records, hits | {(7, 0)}, points)
    sample = make_shift(32768, 1, 12, 1, 11)
    rejects("shift identity", shifted, replace(sample, multiplier=sample.multiplier + 2))
    rejects("canonical parent record", shifted, replace(sample, v=sample.v + 1))
    # 11/256 is counted at 1/24 but not at 1/22.
    rejects("shifted membership", shifted, sample, 22)
    print("PASS: all checks succeeded and six mutations were rejected")


if __name__ == "__main__":
    main()
