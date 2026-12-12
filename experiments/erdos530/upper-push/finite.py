"""Explicit packing, transcript and tail budgets at sqrt(M) >= 2^512."""

from fractions import Fraction as F

from marginals import retention_factor


def check_finite():
    bits, A = 512, 24
    w = F(2**(bits//16))  # all normalized errors decrease for m >= 2^bits
    m = w**16
    log_m = F(7, 10)*bits
    log_M = 2*log_m
    assert bits % 16 == 0 and 1 + F(".7") + F(".7")**2/2 + F(".7")**3/6 > 2

    # The first two reductions of upper-slope §1, at seed density .10.
    assert 2/w**2 <= F(".10") and F(".10") + 1/m <= 1
    assert 2/w**4 + 1/w**18 + 4*log_M/w**14 <= 2
    assert 72/w**2 <= F(".005") and 92 <= w**4
    assert 4*w**8 <= 6*w**18 and 39*6**3*2 <= 160**2
    # If there are 22m outsiders, take ceil(22m) <= 23m, with a genuine Sidon seed.
    outer_discard = (16*23**2/w**4 + 46*(601/w**12 + 8/w**2)
                     + 48*160/w**3 + 100*48/w**2)
    assert 22*F(".095") > 2 + outer_discard and 22 + 1 <= A

    # Uniform in every independent set and every terminal graph on <= A m sites.
    # Q4 <= 8 A w^22, P <= 1040 w^25, J <= 12 w^4, H = w^12, V <= 4 Q4.
    assert 78*A**3 <= 1040**2 and 4*w**4 <= A*m and 24*A <= w**4
    discard = (96*A**3/w**4 + 2*A*(1/w**14 + 3600/w**10 + 8/w**2)
               + 48*1040/w**7 + 800*A/w**10)
    error = F(1, 10**8)
    assert A/m + 64*A/w**10 + discard < error**2

    # Outer seed, first record, final record, graph queries and exact host size.
    record = 12*A/w**2
    log_cost = ((74 + 12*A + (F(81, 4) + F(3*A, 2))*log_m)/w**2
                + (4/m + 4*log_M/w**12)*log_M)
    gap = F(1, 4000000)
    assert log_cost < F(12, 10**16) < F(52, 10**16) < 2*gap**2/A
    print("Finite normalized log cost < 1.2e-15 and tail rate > 5.2e-15.")
    for q, target, coefficient, cutoff_bits in (
        (F(1, 2), F(".595122"), "0.84163", 1023),
        (F(1, 64), F(".10206249"), "0.81650", 1018),
    ):
        assert target >= F(".10") and target - record - gap > 0
        assert (1 + error)**2*retention_factor(q) < (target - record - gap)**2
        assert target**2 < q*F(coefficient)**2 and q*m*m == 2**cutoff_bits
        print(f"At q = {q}, N >= 2^{cutoff_bits} gives coefficient < "
              f"{coefficient} in [1, {1//q}N].")
