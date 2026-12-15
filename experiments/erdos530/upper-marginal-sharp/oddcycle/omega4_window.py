"""Bit-set reference for the interval and cycle certificates in OMEGA4.md."""

from functools import lru_cache


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def orientation(weights, cycle=True):
    n = len(weights)
    return sum(1 << i for i in range(n if cycle else n - 1)
               if weights[i] < weights[(i + 1) % n])


class Window:
    """Bit j of a column corresponds to the availability set encoded by j."""

    def __init__(self, n, cycle, doubles=0):
        self.n = n
        self.cycle = cycle
        self.full = (1 << n) - 1
        self.doubles = doubles
        free = tuple(vertices(self.full ^ doubles))
        self.universe = (1 << (1 << len(free))) - 1
        self.step = {v: 1 << i for i, v in enumerate(free)}
        self.present = [self.universe] * n
        for v, step in self.step.items():
            self.present[v] = (self.universe // ((1 << step) + 1)) << step
        self.missing = {0: self.universe}
        self.edges = [(i, (i + 1) % n) for i in range(n if cycle else n - 1)]
        self.neighbours = [set() for _ in range(n)]
        for i, j in self.edges:
            self.neighbours[i].add(j)
            self.neighbours[j].add(i)
        self.candidates = []
        for chosen in range(1 << n):
            if any((chosen >> i) & (chosen >> j) & 1 for i, j in self.edges):
                continue
            places = tuple(vertices(chosen))
            viable = self.universe
            for v in places:
                viable &= self.present[v]
            unavailable = left = right = 0
            for v in range(n):
                ns = self.neighbours[v]
                if len(ns) < 2:
                    continue
                neighbours = [i for i in ns if chosen >> i & 1]
                if v in places:
                    a, b = ns
                    if len(self.neighbours[a]) < 2 or len(self.neighbours[b]) < 2:
                        continue
                    outer = (self.neighbours[a] | self.neighbours[b]) - {v}
                    if not any(chosen >> i & 1 for i in outer):
                        viable &= ~(self.present[a] & self.present[b])
                elif not neighbours:
                    unavailable |= 1 << v
                elif len(neighbours) == 1:
                    i = neighbours[0]
                    if (i + 1) % n == v:
                        left |= 1 << i
                    else:
                        right |= 1 << v
            viable &= self.avoid(unavailable)
            if viable:
                self.candidates.append((places, viable, left, right))

    def avoid(self, mask):
        if mask not in self.missing:
            bit = mask & -mask
            self.missing[mask] = self.avoid(mask ^ bit) & ~self.present[bit.bit_length() - 1]
        return self.missing[mask]

    def columns(self, word):
        possible = [0] * self.n
        for places, viable, left, right in self.candidates:
            # left records the edge index, so its rejected vertex is its successor.
            up = left & word
            forbidden = ((up << 1) & self.full) | (up >> (self.n - 1)) | (right & ~word)
            allowed = viable & self.avoid(forbidden)
            for v in places:
                possible[v] |= allowed
        forced = [col | (col >> self.step[v]) if v in self.step else col
                  for v, col in enumerate(possible)]
        return possible, forced

    def flip(self, column, v):
        step = self.step[v]
        high = self.present[v]
        return ((column & high) >> step) | ((column & ~high) << step)

    def split_columns(self, forced, d):
        assert self.doubles & d == self.doubles
        valid = self.universe
        for v in vertices(d):
            valid &= self.present[v]
        result = []
        for column in forced:
            other = column
            for v in vertices(self.full ^ d):
                other = self.flip(other, v)
            result.append(valid & column & other)
        return valid, result

    def upper_costs(self, d, valid, cap, actual=None):
        count = valid.bit_count()
        hits = [col.bit_count() for col in cap]
        lower = []
        for i, j in self.edges:
            empty = valid & ~(cap[i] | cap[j])
            if d & ((1 << i) | (1 << j)):
                unpaired = empty
                if actual is not None:
                    assert not (actual[i] & actual[j])
            else:
                opposite = self.present[i] ^ self.present[j]
                mates = self.flip(self.flip(cap[i] & cap[j], i), j)
                unpaired = empty & ~(opposite & mates)
                if actual is not None:
                    conflicts = actual[i] & actual[j]
                    assert not (conflicts & ~opposite)
                    images = self.flip(self.flip(conflicts, i), j)
                    assert not (images & (actual[i] | actual[j] | unpaired))
            bound = max(unpaired.bit_count(), count - hits[i] - hits[j])
            if actual is not None:
                assert bound <= count - actual[i].bit_count() - actual[j].bit_count()
            lower.append(bound)
        return hits, lower

    def margin(self, count, hits, lower):
        direct = (self.n // 2) * count - sum(hits)
        if self.cycle and direct >= 0:
            return direct
        best = sum(lower) - count
        for start in range(self.n):
            costs = [0]
            length = self.n if self.cycle else self.n - start
            for j in range(length):
                v = (start + j) % self.n
                bound = costs[-1] + hits[v]
                if j:
                    bound = min(bound, costs[-2] + count - lower[(v - 1) % self.n])
                costs.append(bound)
                if j % 2 == 0:
                    best = max(best, (j // 2) * count - bound)
        return best

    def certificate(self, word, d):
        _, forced = self.columns(word)
        valid, cap = self.split_columns(forced, d)
        return self.margin(valid.bit_count(), *self.upper_costs(d, valid, cap))


@lru_cache(maxsize=6)
def model(n, cycle=True):
    return Window(n, cycle)


def actual_columns(n, table):
    """Transpose a table of vertex masks from split_check into availability columns."""
    data = [bytearray(((1 << n) + 7) // 8) for _ in range(n)]
    for mask, chosen in enumerate(table):
        for v in vertices(chosen):
            data[v][mask // 8] |= 1 << (mask % 8)
    return [int.from_bytes(col, 'little') for col in data]
