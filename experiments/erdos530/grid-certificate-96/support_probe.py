"""Float probe (not a certificate): slack of box witnesses whose deviation from the
bulk value h = 6 is confined to an end profile (windows [-71, KE] and its mirror)
and a centre profile (windows [i-35-KC, i-36+KC]).

Run: python3 -B support_probe.py
"""

import sys

import numpy as np

from box_probe import SPAN, MARGIN, local_term, optimise


def mask_for(n, i, ke, kc):
    v = np.arange(-SPAN + 1, n + 1)
    m = (v <= ke) | (v >= n - SPAN - ke)
    if kc is not None:
        m |= (v >= i - 35 - kc) & (v <= i - 36 + kc)
    return m


def main():
    n, i = 1440, 720
    z = local_term(n, [i])
    full_h, full_c = optimise(n, z)
    print(f"unconstrained: slack {n / 12 - 2 - MARGIN - full_c:.5f}")
    for ke, kc in ((0, 0), (18, 18), (36, 36), (54, 54), (72, 72), (100, 100), (144, 144),
                   (36, 72), (72, 36), (18, 72), (72, 18)):
        h, c = optimise(n, z, mask=mask_for(n, i, ke, kc), h0=np.full(n + SPAN, 6.0))
        print(f"KE={ke:3d} KC={kc:3d}: slack {n / 12 - 2 - MARGIN - c:+.5f}")
    sys.stdout.flush()


if __name__ == "__main__":
    sys.exit(main())
