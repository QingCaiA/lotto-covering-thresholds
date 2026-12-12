"""Independent check for four 11-subsets on 18 to 20 points, including unused points.

No third-party packages. A histogram records the number of points of each
membership pattern. Bit i is 1 if the point is in block i. We keep block
labels fixed and quotient only by permutations of the points.
"""

from math import comb


def histograms(n, k, blocks):
    """Yield every membership histogram once by adding one block at a time."""
    if blocks == 0:
        yield (n,)
        return

    for old in histograms(n, k, blocks - 1):
        width = len(old)
        result = [0] * (2 * width)

        def split(i, remaining, slots):
            if i == width:
                if remaining == 0:
                    yield tuple(result)
                return

            after = slots - old[i]
            # Choose how many points of type i enter the new block.
            low = max(0, remaining - after)
            high = min(remaining, old[i])
            for take in range(low, high + 1):
                result[i] = old[i] - take
                result[i + width] = take
                yield from split(i + 1, remaining - take, after)

        yield from split(0, k, n)


def has_bad_four(hist):
    """Try all four-point choices until one hits every block at most twice."""
    # The list has one entry per actual point. Equal masks are distinct points.
    masks = [mask for mask, count in enumerate(hist) for _ in range(count)]
    n = len(masks)
    for a in range(n - 3):
        x = masks[a]
        for b in range(a + 1, n - 2):
            y = masks[b]
            for c in range(b + 1, n - 1):
                z = masks[c]
                if x & y & z:
                    continue
                twice = (x & y) | (x & z) | (y & z)
                for d in range(c + 1, n):
                    if not (twice & masks[d]):
                        return True
    return False


def check(n, k, expected):
    total = covers = mass = 0
    # Independent completeness check: each histogram represents a multinomial
    # number of ordered block families on labeled points.
    ways = [[comb(i, j) for j in range(i + 1)] for i in range(n + 1)]
    for hist in histograms(n, k, 4):
        total += 1
        left = n
        weight = 1
        for count in hist:
            weight *= ways[left][count]
            left -= count
        if left:
            raise ArithmeticError("Point count mismatch")
        mass += weight
        if not has_bad_four(hist):
            covers += 1

    if mass != comb(n, k) ** 4:
        raise ArithmeticError("Multinomial sum disagrees with the labeled count")
    if (total, covers) != expected:
        raise ArithmeticError(f"Unexpected result for n={n}: {(total, covers)}")
    print(f"n={n}, k={k}: {total:,} histograms, {covers:,} covers, "
          f"{mass:,} labeled families accounted for")


if __name__ == "__main__":
    check(18, 11, (134982, 124))  # Positive control at the attainable boundary.
    check(19, 11, (306109, 0))
    check(20, 11, (595982, 0))
