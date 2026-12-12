"""Constructions from the note. Standard Python 3.10+ only."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path


def size(k, r, b):
    """Universe size guaranteed by the construction for b blocks, draw 2r.

    Sharp through r+2 blocks. For r+3 blocks see the range in extension.md.
    """
    if k < 3 or r < 2 or not 1 <= b <= r + 3:
        raise ValueError("Require k >= 3, r >= 2, 1 <= b <= r+3")
    if b <= r:
        return min(b, r - 1) * (k - 2) + 2 * r - 1
    core = ((3 * k + 1) // 2, (5 * k + 1) // 3, (9 * k + 1) // 5)
    return (r - 2) * k + core[b - r - 1]


def types(k, count):
    """Point membership types in the four-draw construction, before padding."""
    if count == 3:
        q, t = divmod(k, 2)
        return {"12": q, "13": q, "23": q + t, "1": t}
    if count == 4:
        q, t = divmod(k, 3)
        return {"12": q, "13": q + (t == 2), "14": q + (t > 0),
                "23": int(t == 1), "234": 2 * q + (t == 2)}
    if count == 5:
        # Generalizes the pattern in the archived (31,11,3,6) construction.
        u, t = divmod(k, 5)
        o, q, a, b, c = [
            (0, 0, 0, 0, 0),
            (1, 0, 0, 0, 1),
            (0, 0, 1, 1, 1),
            (0, 1, 0, 1, 2),
            (0, 1, 1, 2, 2),
        ][t]
        return {"15": o, "25": u + q, "35": u + q, "123": 2 * u + a,
                "145": 3 * u + b, "234": 2 * u + c}
    raise ValueError("The core uses three, four or five blocks")


def construct(k, r, b, v=None):
    """Return at most b blocks on 1..v, defaulting to the constructed endpoint."""
    limit = size(k, r, b)
    if v is None:
        v = limit
    if not max(k, 2 * r) <= v <= limit:
        raise ValueError("Requested v outside this construction's range")

    blocks = []
    start = 1
    if b <= r:
        isolated = min(b, r - 1)
    else:
        isolated = r - 2
        count = b - isolated
        blocks = [set() for _ in range(count)]
        for label, amount in types(k, count).items():
            for digit in label:
                blocks[int(digit) - 1].update(range(start, start + amount))
            start += amount
        if start - 1 != limit - k * isolated:
            raise ArithmeticError("Wrong core size")

    for _ in range(isolated):
        blocks.append(set(range(start, start + k)))
        start += k
    # Restrict to v points. Adding arbitrary points to a short block is safe.
    universe = set(range(1, v + 1))
    for block in blocks:
        if len(block) > k:
            raise ArithmeticError("Oversized block before padding")
        block.intersection_update(universe)
        block.update(sorted(universe - block)[:k - len(block)])
    return [tuple(sorted(block)) for block in blocks]


def hit_distribution(blocks, v, k, draw_size):
    """Examine every draw, without reference to the proof or membership types."""
    bits = [1 << i for i in range(v)]
    masks = []
    for block in blocks:
        if len(block) != k or len(set(block)) != k or min(block) < 1 or max(block) > v:
            raise ValueError("Invalid block")
        masks.append(sum(bits[j - 1] for j in block))
    freq = Counter()
    for selected in combinations(bits, draw_size):
        draw = sum(selected)
        best = max((block & draw).bit_count() for block in masks)
        freq[best] += 1
    if sum(freq.values()) != comb(v, draw_size) or min(freq) < 3:
        raise ArithmeticError(f"Coverage failure at v={v}, k={k}, m={draw_size}: {freq}")
    return dict(sorted(freq.items()))


def check_types(k, count):
    """Check every possible four-point draw by type, before any padding."""
    pattern = types(k, count)
    labels = [str(i) for i in range(1, count + 1)]
    if min(pattern.values()) < 0 or sum(pattern.values()) != size(k, 2, count):
        raise ArithmeticError("Incorrect core multiplicities")
    for i in labels:
        if sum(mult for kind, mult in pattern.items() if i in kind) > k:
            raise ArithmeticError("Capacity exceeded in core")
    for draw in combinations_with_replacement(pattern, 4):
        if any(draw.count(t) > pattern[t] for t in set(draw)):
            continue
        if all(sum(i in t for t in draw) < 3 for i in labels):
            raise ArithmeticError(f"Bad type draw for k={k}, b={count}: {draw}")


def main():
    for k in range(3, 201):
        for count in (3, 4, 5):
            check_types(k, count)
    print("All feasible four-point type draws checked for k=3..200, b=3..5.")

    # These finite checks exercise all residue classes and some larger draws.
    checks = 0
    for k in range(3, 21):
        for b in (3, 4, 5):
            hit_distribution(construct(k, 2, b), size(k, 2, b), k, 4)
            checks += 1
    for r in (2, 3, 4, 5):
        for b in range(1, r + 4):
            v = size(3, r, b)
            hit_distribution(construct(3, r, b), v, 3, 2 * r)
            checks += 1
    print(f"{checks} additional endpoint constructions verified exhaustively.")

    path = Path(__file__).with_name("witness-31.txt")
    witness = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    if witness != construct(11, 3, 6):
        raise ArithmeticError("Stored witness differs from construction")
    for v, b in [(28, 4), (29, 5), (30, 6), (31, 6)]:
        blocks = witness if v == 31 else construct(11, 3, b, v)
        dist = hit_distribution(blocks, v, 11, 6)
        print(f"v={v}, k=11, m=6, b={b}: {sum(dist.values()):,} draws, "
              f"0 failures, best-hit counts {dist}")


if __name__ == "__main__":
    main()
