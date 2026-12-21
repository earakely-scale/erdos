"""Record-region indices in the HOSTM layouts. Run with python3 -IB."""
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_hostm as hostm
import density4_random as d4

if not __debug__:
    raise RuntimeError("run with assertions enabled")

LEVEL, TABLE, H, P = 6, "ordinary", 3, 9216


class RegionRandom(Random):
    """Observe the population of the most recent ten-index sample."""
    last_z = None

    def sample(self, population, k, *, counts=None):
        if k == 10:
            self.last_z = population.stop
        return super().sample(population, k, counts=counts)


def geometry(pool, step):
    span = pool["S"]
    offset = step * max(pool["B"])
    return 2 * (span + 2 * offset) + 1, offset


def target_differences(indices, lengths, stride):
    # The common offset cancels.
    sites = [stride * a + end for a, length in zip(indices, lengths)
             for end in (0, length)]
    distances = {abs(x - y) for x, y in combinations(sites, 2)}
    assert len(indices) == len(lengths) == 10
    assert len({a + b for a in indices for b in indices}) == 55
    assert len(distances) == 190 and 0 not in distances
    return distances


def greedy_indices(forbidden):
    indices, gaps = [], set()
    while len(indices) < 10:
        x = 0
        while True:
            new = {abs(x - a) for a in indices}
            if (len(new) == len(indices) and 0 not in new
                    and new.isdisjoint(gaps) and new.isdisjoint(forbidden)):
                break
            x += 1
        indices.append(x)
        gaps.update(new)
    return sorted(indices)


def alpha_bound(k):
    return 693 + 3420 * (k - 1)


def deterministic_regions(pools, steps):
    k = len(pools)
    shorts = {d for pool in pools for d in pool["lengths"]}
    assert len(shorts) == 10 * k
    reserved = shorts.copy()
    alpha = 0
    for j, (pool, step) in enumerate(zip(pools, steps)):
        stride, _ = geometry(pool, step)
        span = pool["S"]
        forbidden = set()
        for t in reserved:
            n = (t + stride // 2) // stride
            if n > 0 and abs(t - stride * n) <= span:
                forbidden.add(n)
        assert len(forbidden) <= 10 * (k - 1) + 180 * j
        indices = greedy_indices(forbidden)
        assert max(indices) <= 693 + 18 * len(forbidden) <= alpha_bound(k)
        distances = target_differences(indices, pool["lengths"], stride)
        assert distances & reserved == set(pool["lengths"])
        reserved.update(distances)
        alpha = max(alpha, max(indices))
    assert len(reserved) == 190 * k
    return alpha


def row(rulers, seed):
    k = len(rulers)
    threshold = d4.thresholds(LEVEL, TABLE)[3]
    rng = RegionRandom(f"density4_wr:greedy:{LEVEL}:{TABLE}:{k}:{H}:{P}:{seed}")
    labels_used, target_used = set(), set()
    pools, old_z = [], []
    for ruler in rulers:
        pool = hostm.wr.make_pool_fixed(rng, threshold, H, P, 31, labels_used,
                                        target_used, D=list(ruler))
        pools.append(pool)
        old_z.append(rng.last_z)

    old_steps = [pool["step"] for pool in pools]
    new_steps = hostm.st.new_steps(pools)
    # Seed 1 uses HOSTM's original redraw tag, independent of the old RNG.
    tag = f"greedy L={LEVEL} {TABLE} k={k}"
    if seed != 1:
        tag += f" seed={seed}"
    rng = RegionRandom(f"density4_steps:{tag}")
    new_indices, new_z, new_used = [], [], set()
    for pool, step in zip(pools, new_steps):
        stride, offset = geometry(pool, step)
        new_indices.append(d4.draw_region(rng, stride, offset, pool["lengths"], new_used))
        new_z.append(rng.last_z)

    bh = max(pools[0]["B"])
    x = max(bh, max(pool["S"] for pool in pools))
    print(f"k={k} seed={seed} X={x} f(k)={alpha_bound(k)}", flush=True)
    for rule, steps, indices, zs, logged_targets in (
            ("WR", old_steps, [pool["A"] for pool in pools], old_z, target_used),
            ("STEPS", new_steps, new_indices, new_z, new_used)):
        seen = set()
        for pool, step, a, z in zip(pools, steps, indices, zs):
            assert 56 <= z and (z - 56) % 8 == 0 and 0 <= min(a) <= max(a) < z
            distances = target_differences(a, pool["lengths"], geometry(pool, step)[0])
            assert seen.isdisjoint(distances)
            seen.update(distances)
        assert seen == logged_targets and len(seen) == 190 * k
        alpha = max(map(max, indices))
        det = deterministic_regions(pools, steps)
        bound = alpha_bound(k)
        assert alpha <= bound  # empirical for the original draws
        host_bound = hostm.Mb(x, P, bh, k, max(steps), bound)
        assert hostm.Mb(x, P, bh, k, max(steps), det) <= host_bound
        print(f"  {rule} alpha={alpha} maxZ={max(zs)} finalZ={zs} "
              f"detAlpha={det} Mb(f)={host_bound}", flush=True)


if __name__ == "__main__":
    rulers = list(hostm.wr.greedy(32))
    for k in (2, 4, 8, 16, 32):
        for seed in range(1, 6):
            row(rulers[:k], seed)
