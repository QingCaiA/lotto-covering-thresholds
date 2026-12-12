"""Rebuild and compare the two Lean search trees. Python 3.10+, no dependencies.

Run: python reproduce_trees.py
This searches from scratch, then reads the certificates for comparison.
The mathematical proof uses Lean's checker and does not trust this script.
"""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations
from math import gcd
from pathlib import Path


def draws(b, pairs):
    """Sorted candidate draws. For six blocks, pair types alone suffice."""
    masks = pairs if b == 6 else range(1, 1 << b)
    for row in combinations_with_replacement(masks, 6 if b == 6 else 4):
        seen = twice = 0
        for a in row:
            if a & twice:
                break
            twice |= a & seen
            seen |= a
        else:
            yield row


def prices(b):
    """Target q per point, minimum deficit and positive charges by mask."""
    n = 9 if b == 5 else 14
    # The six-block search needs only permutations of these three prices.
    six = {2: (0, 1, 1, 1, 1, 1), 3: (1, 1, 1, 1, 2, 2), 4: (1, 1, 2, 2, 2, 3)}
    for q in range(1, 6):
        for w in combinations_with_replacement(range(q + 1), b):
            if not sum(w) or 5 * sum(w) > n * q or gcd(*w, q) != 1:
                continue
            if b == 6 and w != six.get(q):
                continue
            # 5v >= nk+2 and k >= 100 force qv - sum(w)k >= target.
            target = ((n * q - 5 * sum(w)) * 100 + 2 * q + 4) // 5
            for p in sorted(set(permutations(w))):
                weights = {}
                for a in range(1, 1 << b):
                    cost = sum(x for i, x in enumerate(p) if a & (1 << i))
                    if cost < q:
                        weights[a] = q - cost
                yield sum(x * 10**i for i, x in enumerate(p)), q, target, weights


# Each subtree carries just the hypotheses it used: (mask, threshold, >=?).
# If one side did not need the branch condition, discard the other side.
def split(a, t, high, low):
    left, lh = high
    right, rh = low
    used_l = {(i, j, ge) for i, j, ge in lh if ge and i == a and j <= t}
    used_r = {(i, j, ge) for i, j, ge in rh if not ge and i == a and j >= t}
    if not used_l:
        return high
    if not used_r:
        return low
    return ("S", a, t, left, right), (lh - used_l) | (rh - used_r)


def search(b):
    masks = range(1 << b)
    pairs = [a for a in masks if a.bit_count() == 2]
    singles = {1 << i for i in range(b)}
    rows = list(draws(b, pairs))
    clauses = [Counter(row) for row in rows]
    watched = defaultdict(list)
    for j, clause in enumerate(clauses):
        for a, t in clause.items():
            watched[a, t].append(j)
    candidates = list(prices(b))

    def draw(j):
        return ("D", rows[j]), {(a, t, True) for a, t in clauses[j].items()}

    def solve(lo, hi):
        # For a nearly realizable bad draw, its last missing multiplicity
        # must stay below the threshold. Reinsert these splits in reverse.
        missing = [sum(lo[a] < t for a, t in cl.items()) for cl in clauses]
        if 0 in missing:
            return draw(missing.index(0))
        forced = []
        hi = hi.copy()
        for j, count in enumerate(missing):
            if count == 1:
                for a, t in clauses[j].items():
                    if lo[a] < t <= hi[a]:
                        hi[a] = t - 1
                        forced.append((j, a, t))

        def gap(price):
            return sum(w * hi[a] for a, w in price[3].items()) - price[2]

        # A negative gap means a weighted incidence inequality is impossible.
        gaps = list(map(gap, candidates))
        best = min(gaps)
        if best < 0:
            price, q, _, weights = candidates[gaps.index(best)]
            slack = -best - 1
            required = set()
            for a, w in weights.items():
                upper = hi[a]
                if upper == 0 and slack >= w:
                    slack -= w
                    upper = 1
                if upper != 1 or a not in singles:
                    required.add((a, upper + 1, False))
            result = ("W", price, q), required
        else:
            if b == 6:
                def score(a):
                    js = watched[a, 2]
                    return 10 * sum(missing[j] <= 2 for j in js) + len(js)

                a = max((i for i in pairs if lo[i] < 2 <= hi[i]), key=score)
                t = 2
            else:
                # Branch inside the tightest price row that can still change.
                def open_mask(a):
                    return lo[a] < min(2, hi[a])

                p = min((j for j, row in enumerate(candidates)
                         if any(map(open_mask, row[3]))), key=gaps.__getitem__)
                weights = candidates[p][3]

                def score(a):
                    js = watched[a, min(2, hi[a])]
                    return 50000 * (10 - a.bit_count()) + 5 * sum(
                        missing[j] == 2 for j in js) + weights[a]

                a = max(filter(open_mask, weights), key=score)
                t = min(2, hi[a])
            higher, lower = lo.copy(), hi.copy()
            higher[a], lower[a] = t, t - 1
            result = split(a, t, solve(higher, hi), solve(lo, lower))
        for j, a, t in reversed(forced):
            result = split(a, t, draw(j), result)
        return result

    lo = [0 for _ in masks]
    hi = [1 if a in singles else 1000 for a in masks]
    hi[0] = 0
    if b == 5:
        lo[18] = lo[20] = 2  # Repeated pairs established before runFive.
    tree, used = solve(lo, hi)
    for a, t, ge in used:
        if not (lo[a] >= t if ge else hi[a] < t):
            raise ValueError("Unjustified starting condition")
    return tree


def render(tree, depth=0):
    if tree[0] == "W":
        return f"(W {tree[1]} {tree[2]})"
    if tree[0] == "D":
        return f"(D {list(tree[1])})"
    _, a, t, left, right = tree
    sep = "\n" + "  " * (depth + 1)
    return f"(S {a} {t}{sep}{render(left, depth + 1)}{sep}{render(right, depth + 1)})"


if __name__ == "__main__":
    for b in (5, 6):
        rebuilt = render(search(b))
        path = Path(__file__).resolve().parent / "Lotto" / f"Cert{b}.lean"
        source = path.read_text(encoding="utf-8")
        actual = source.split(f"def tree{b} : Tree :=\n  ", 1)[1].split("\n\n", 1)[0]
        if rebuilt != actual:
            raise SystemExit(f"{path.name}: tree{b} differs")
        print(f"{path.name}: tree{b} matches exactly ({rebuilt.count('(S ')} splits)")
