"""Hermetic exact-arithmetic verification for the c = 3 block-gluing disproof."""

# Standard Library
from fractions import Fraction
from itertools import product
import math

# First Party
from ouropen_emit import Emitter


def admissible_y(w: str) -> bool:
    """Return True iff w avoids 00 and 111."""
    return '00' not in w and '111' not in w


def admissible_x3(w: str) -> bool:
    """Return True iff distinct ones in w have index gap > 3."""
    ones = [i for i, ch in enumerate(w) if ch == '1']
    return all(b - a > 3 for a, b in zip(ones, ones[1:]))


def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    """Exact integer matrix product."""
    n = len(a)
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_pow(m: list[list[int]], exp: int) -> list[list[int]]:
    """Exact integer matrix power."""
    n = len(m)
    out = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in m]
    e = exp
    while e > 0:
        if e & 1:
            out = mat_mul(out, base)
        base = mat_mul(base, base)
        e >>= 1
    return out


def bisect_root(poly, lo: Fraction, hi: Fraction, steps: int = 45) -> tuple[Fraction, Fraction]:
    """Exact rational bisection for a strictly increasing polynomial on [lo, hi]."""
    assert poly(lo) < 0 < poly(hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    """Multiply two polynomials given as ascending-degree integer lists."""
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def main() -> None:
    e = Emitter()

    # 1. Exact rational growth inequalities used in Proposition prop:bounds.
    a = Fraction(5, 4)
    b = Fraction(11, 8)
    e.check('witness_growth', 1 < a and a**3 < a + 1)
    e.check('spacing_growth', b**4 < b**3 + 1)
    a2 = a**2
    a3 = a**3
    ap1_num = (a + 1) * a3.denominator
    e.check('ap1_int', ap1_num.denominator == 1 and a3.numerator < ap1_num.numerator)
    b2 = b**2
    b3 = b**3
    b4 = b**4
    bp1_num = (b3 + 1) * b4.denominator
    e.check('bp1_int', bp1_num.denominator == 1 and b4.numerator < bp1_num.numerator)

    # 2. Bridge matrix verification across all admissible length <= 2 boundaries.
    bridges = {
        ('0', '0'): '101',
        ('0', '1'): '110',
        ('1', '0'): '011',
        ('1', '1'): '010',
    }
    shorts = ['', '0', '1', '01', '10', '11']
    for u in shorts:
        for v in shorts:
            a_choices = [u[-1]] if u else ['0', '1']
            b_choices = [v[0]] if v else ['0', '1']
            for a_bit in a_choices:
                for b_bit in b_choices:
                    w = bridges[(a_bit, b_bit)]
                    e.check(
                        f'bridge_{u or "eps"}_{a_bit}_{b_bit}_{v or "eps"}',
                        len(w) == 3 and admissible_y(u + w + v),
                    )
    # Verify exact minimal gluing distance c = 3: no length-2 bridge joins 11 to 11.
    e.check(
        'not_2_gluing_11_11',
        all(not admissible_y('11' + ''.join(w) + '11') for w in product('01', repeat=2)),
    )

    # Order-3 Rauzy graph G_3(Y) on vertices {01, 10, 11}: M^5 > 0, (M^4)[2][2] == 0.
    verts = ('01', '10', '11')
    adj = [
        [1 if (u[1] == v[0] and admissible_y(u + v[1])) else 0 for v in verts]
        for u in verts
    ]
    m4 = mat_pow(adj, 4)
    m5 = mat_pow(adj, 5)
    e.check('rauzy_m4_zero_11_11', m4[2][2] == 0)
    e.check('rauzy_m5_strictly_positive', all(val > 0 for row in m5 for val in row))

    # 3. Exact word counts for Y (D_n) and X_3 (A_n) up to n = 24.
    max_n = 24
    d_rec = [1, 2, 3, 4]
    while len(d_rec) <= max_n:
        d_rec.append(d_rec[-2] + d_rec[-3])
    a_rec = [1, 2, 3, 4]
    while len(a_rec) <= max_n:
        a_rec.append(a_rec[-1] + a_rec[-4])

    # Triple-update verification: 4 updates from (2, 3, 4) reach (65, 86, 114).
    triple = (2, 3, 4)
    for _ in range(4):
        x, y, z = triple
        triple = (x + y, y + z, x + y + z)
    # Derive the triple-update witness length n from the stopping rule.
    triple_counts = [2, 3, 4]
    while triple_counts[-1] * (b.denominator ** len(triple_counts)) >= (
        b.numerator ** len(triple_counts)
    ):
        for _ in range(3):
            triple_counts.append(triple_counts[-2] + triple_counts[-3])
    n = len(triple_counts)
    e.check('triple_counts_match_rec', triple_counts[-1] == d_rec[n])
    e.check('triple_update_15', triple == (d_rec[n - 2], d_rec[n - 1], d_rec[n]))

    # Iterative extension check against recurrence and exhaustive 2^n binary scan.
    y_words = ['']
    x3_words = ['']
    for k in range(1, n + 1):
        y_words = [
            w + ch
            for w in y_words
            for ch in '01'
            if admissible_y(w + ch)
        ]
        x3_words = [
            w + ch
            for w in x3_words
            for ch in '01'
            if admissible_x3(w + ch)
        ]
        e.check(f'rec_y_{k}', len(y_words) == d_rec[k])
        e.check(f'rec_x3_{k}', len(x3_words) == a_rec[k])

    exhaust_y = sum(admissible_y(''.join(w)) for w in product('01', repeat=n))
    exhaust_x3 = sum(admissible_x3(''.join(w)) for w in product('01', repeat=n))
    e.check('exhaustion_y_15', exhaust_y == len(y_words))
    e.check('exhaustion_x3_15', exhaust_x3 == len(x3_words))

    # OEIS A000931 (Padovan) and A003269 alignment checks.
    padovan = [1, 0, 0]
    while len(padovan) <= max_n + 8:
        padovan.append(padovan[-2] + padovan[-3])
    e.check('oeis_a000931_shift', all(d_rec[k] == padovan[k + 8] for k in range(1, max_n + 1)))

    a003269 = [0, 1, 1, 1]
    while len(a003269) <= max_n + 4:
        a003269.append(a003269[-1] + a003269[-4])
    e.check('oeis_a003269_shift', all(a_rec[k] == a003269[k + 4] for k in range(0, max_n + 1)))

    # First crossover length where D_k * 8^k < 11^k.
    first_cross_n = next(k for k in range(1, max_n + 1) if d_rec[k] * (8**k) < (11**k))
    e.check('first_cross_is_14', first_cross_n == 14)
    e.check('no_cross_at_13', d_rec[13] * (8**13) > (11**13))
    e.check('cross_at_15', d_rec[15] * (8**15) < (11**15))

    # Exact 4-block presentation of Y = SFT(00, 111) (scale n = c + 1 = 4).
    four_blocks = sorted(
        ''.join(w) for w in product('01', repeat=4) if admissible_y(''.join(w))
    )
    e.check('four_blocks_exact', four_blocks == ['0101', '0110', '1010', '1011', '1101'])

    # 4. Classical algebraic identity x^5 - x^4 - 1 = (x^2 - x + 1)(x^3 - x - 1) and Perron roots.
    lhs_poly = [-1, 0, 0, 0, -1, 1]
    rhs_poly = poly_mul([1, -1, 1], [-1, -1, 0, 1])
    e.check('x4_plastic_factorization', lhs_poly == rhs_poly)

    rho_lo, rho_hi = bisect_root(lambda x: x**3 - x - 1, Fraction(5, 4), Fraction(11, 8))
    lam3_lo, lam3_hi = bisect_root(lambda x: x**4 - x**3 - 1, Fraction(11, 8), Fraction(3, 2))
    e.check('root_ordering', a < rho_lo < rho_hi < b < lam3_lo < lam3_hi)

    def log_rat_bounds(x: Fraction, terms: int = 20) -> tuple[Fraction, Fraction]:
        """Rigorous rational lower and upper bounds on log(x) for rational x > 1."""
        t = (x - 1) / (x + 1)
        t2 = t * t
        s = Fraction(0)
        p = t
        for k in range(terms):
            s += p / (2 * k + 1)
            p *= t2
        lo = 2 * s
        rem = 2 * p / ((2 * terms + 1) * (1 - t2))
        return lo, lo + rem

    log_rho_lo, log_rho_hi = log_rat_bounds(rho_lo)[0], log_rat_bounds(rho_hi)[1]
    log_lam3_lo, log_lam3_hi = log_rat_bounds(lam3_lo)[0], log_rat_bounds(lam3_hi)[1]
    log_b_lo, log_b_hi = log_rat_bounds(b)
    log_2_lo, log_2_hi = log_rat_bounds(Fraction(2))

    # Outward-rounded 4-decimal enclosures verified in exact rational arithmetic.
    slack_lo = log_lam3_lo - log_b_hi
    slack_hi = log_lam3_hi - log_b_lo
    upper_slack_ceil_q = Fraction(math.ceil(slack_hi * 10000), 10000)
    e.check('upper_slack_outward', slack_lo < slack_hi < upper_slack_ceil_q)

    # Proposition 5 at k = c = 3. Bound log(4)/6 = log(2)/3
    # by the Taylor sum and its geometric tail, before rounding.
    ps_lo = log_2_lo / 3
    ps_hi = log_2_hi / 3
    scale = 10000
    floor_q = Fraction(math.floor(ps_lo * scale), scale)
    nearest_q = Fraction(round(ps_lo * scale), scale)
    e.check('ps_prop5_floor',
            floor_q < ps_lo < ps_hi < floor_q + Fraction(1, scale))
    e.check('ps_prop5_nearest',
            nearest_q - Fraction(1, 2 * scale) < ps_lo < ps_hi
            < nearest_q + Fraction(1, 2 * scale))

    h_y_ceil_q = Fraction(math.ceil(log_rho_hi * 10000), 10000)
    e.check('h_y_outward', log_rho_lo < log_rho_hi < h_y_ceil_q)

    rho = float((rho_lo + rho_hi) / 2)
    lam3 = float((lam3_lo + lam3_hi) / 2)
    h_y = math.log(rho)
    h_x3 = math.log(lam3)
    log_a = math.log(5 / 4)
    log_b = math.log(11 / 8)

    # 5. Emit core values used in abstract, main proof, and sharpness remarks.
    e.emit('length', n, note='Length used in the formal entropy upper bound')
    e.emit('count', d_rec[n], note='Exact number of admissible binary words of length 15 in Y')
    e.emit('base', b.numerator, note='Numerator of the separating ratio 11/8')
    e.emit('count_x3_15', a_rec[n], note='Exact number of admissible binary words of length 15 in X_3')
    e.emit('first_cross_n', first_cross_n, note='Smallest length where N_Y(n) < (11/8)^n')
    e.emit('first_cross_count', d_rec[first_cross_n], note='Admissible words of Y at length 14')
    e.emit('count_y_13', d_rec[13], note='Admissible words of Y at length 13')
    e.emit('lhs_15', d_rec[n] * (8**n), note='Exact integer left-hand side 114 * 8^15')
    e.emit('rhs_15', 11**n, note='Exact integer right-hand side 11^15')
    e.emit('rho_approx', round(rho, 4), fmt='.4f', note='Plastic constant root of x^3 - x - 1 = 0')
    e.emit('lam3_approx', round(lam3, 4), fmt='.4f', note='Perron root of x^4 - x^3 - 1 = 0')
    e.emit('h_y_approx', round(h_y, 4), fmt='.4f', note='Exact entropy h(Y) = log(rho)')
    e.emit('h_x3_approx', round(h_x3, 4), fmt='.4f', note='Exact entropy h(X_3) = log(lambda_3)')
    e.emit('log_low_approx', round(log_a, 4), fmt='.4f', note='Lower rational certificate log(5/4)')
    e.emit('log_mid_approx', round(log_b, 4), fmt='.4f', note='Separating rational certificate log(11/8)')
    e.emit('true_gap_approx', round(h_x3 - h_y, 4), fmt='.4f', note='True entropy gap h(X_3) - h(Y)')
    e.emit('upper_slack_approx', round(h_x3 - log_b, 4), fmt='.4f', note='Approximate gap h(X_3) - log(11/8)')
    e.emit('upper_slack_ceil', float(upper_slack_ceil_q), fmt='.4f', note='Outward upper bound on h(X_3) - log(11/8)')
    e.emit('ps_prop5_lower_approx', float(nearest_q), fmt='.4f',
           note='Puzynina and Sablik, Proposition 5 at k = c = 3')
    e.emit('ps_prop5_lower_floor', float(floor_q), fmt='.4f',
           note='Outward lower bound on log(4)/6')
    e.emit('h_y_ceil', float(h_y_ceil_q), fmt='.4f', note='Outward upper bound on log(rho)')
    e.emit('quot_y_15', round(math.log(d_rec[15]) / 15, 4), fmt='.4f', note='Finite quotient log(114)/15')
    e.emit('a2_num', a2.numerator, note='Numerator of (5/4)^2')
    e.emit('a2_den', a2.denominator, note='Denominator of (5/4)^2')
    e.emit('a3_num', a3.numerator, note='Numerator of (5/4)^3')
    e.emit('a3_den', a3.denominator, note='Denominator of (5/4)^3')
    e.emit('ap1_num', int(ap1_num), note='Numerator of (5/4 + 1) over 64')
    e.emit('b2_num', b2.numerator, note='Numerator of (11/8)^2')
    e.emit('b2_den', b2.denominator, note='Denominator of (11/8)^2')
    e.emit('b3_num', b3.numerator, note='Numerator of (11/8)^3')
    e.emit('b3_den', b3.denominator, note='Denominator of (11/8)^3')
    e.emit('b4_num', b4.numerator, note='Numerator of (11/8)^4')
    e.emit('b4_den', b4.denominator, note='Denominator of (11/8)^4')
    e.emit('bp1_num', int(bp1_num), note='Numerator of (11/8)^3 + 1 over 4096')
    for idx in (4, 5, 6, 7, 8, 9, 10, 11, 12):
        e.emit(f'd_{idx}', d_rec[idx], note=f'Exact count N_Y({idx})')

    # Emit compact exact milestone word-count table for Section 4.
    rows = []
    for k in (1, 3, 6, 9, 12, 13, 14, 15):
        qy = math.log(d_rec[k]) / k
        qx = math.log(a_rec[k]) / k
        cmp_sym = r'<' if d_rec[k] * (8**k) < (11**k) else r'>'
        rows.append(
            f'${k}$ & ${d_rec[k]}$ & ${a_rec[k]}$ & '
            f'${qy:.4f}$ & ${qx:.4f}$ & ${cmp_sym}$ \\\\'
        )
    e.emit_table('word_counts', '\n'.join(rows))

    e.save()


if __name__ == '__main__':
    main()
