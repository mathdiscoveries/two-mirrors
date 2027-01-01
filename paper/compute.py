"""Finite checks, log comparisons and Table 1 for the two-mirrors paper.

Orbit iteration and counts use integers. Normalized displays and the census
ranking by maximum over positive minimum use floating point. The script
checks involutions, fixed points and the mod-4 step on [0, 100000), runs
Box 1, checks the first seven gates, counts cycles meeting [0, 100000] for
A o D and A o B, and computes leak profiles through 100000 and 2000000.
The A o C and A o M_4 formula tests stop before 100000.

Table 1 uses periods and extrema from following the first 15 gate orbits.
For inputs/gate_orbits.out we compare levels through 26, periods through
15, the rounded extreme adjacent period ratios and the rounded final gap.
We test all 25 logged periods modulo four. We read the recorded excursion
columns without comparing them. The three decimal columns give the
distances to the minimum, maximum and next gate divided by floor(sqrt(g)),
despite the square-root labels. At g=8 the distances 6, 39 and 41 give
3.0, 19.5 and 20.5 in the log. Using sqrt(8) gives 2.1, 13.8 and 14.5.
The plot and Table 1 use the real square root. The source annotations
describe the original runs. The heading "Lemma 6" in the second log
refers to the four-cycles of Theorem 7.

For inputs/phase4_examples.out we compare the first six Pell 4-cycles and
the prefixes and digit counts of g_1000 and s_1000. We read the offsets,
reduction counts and period digit count and check the agreement messages.
CENSUS_N = 100_000 sets the local census limit. RV_K = 136 records the
reported induction limit. The paper quotes the larger census limit of
10^8. This script does not run that census or the induction, repeat the
distant reductions or count reductions in Lean certificates.

Run python3 compute.py to write numbers.json and print a check summary.
"""

# Standard Library
from math import floor
from math import isqrt
from math import log10
from math import sqrt
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
GATE_LOG = HERE / 'inputs' / 'gate_orbits.out'
MEANDER_LOG = HERE / 'inputs' / 'phase4_examples.out'
CENSUS_N = 100_000
LEAK_LONG_N = 2_000_000
GATE_KMAX = 15
LOG_KMAX = 25
FAR_K = 1000
RV_K = 136
NEXT_K = 26
FOUR_CYCLE_KMAX = 6
XCHK = 'Cross-check of a value printed verbatim in Proposition 12: '
GATE_CHECK_KMAX = 7

# ---------------------------------------------------------------------------
# The mirrors
# ---------------------------------------------------------------------------


def mirror_a(n):
    """Reverse the square block [s^2, (s+1)^2 - 1] containing n."""
    s = isqrt(n)
    return 2 * s * (s + 1) - n


def mirror_d(n):
    """Reverse the doubled-square block [2m^2, 2(m+1)^2 - 1] containing n."""
    m = isqrt(n // 2)
    return (2 * m + 1)**2 - n


def mirror_b(n):
    """Reverse the triangular block [T_t, T_{t+1} - 1] containing n."""
    t = (isqrt(8 * n + 1) - 1) // 2
    return t * (t + 1) // 2 + (t + 1) * (t + 2) // 2 - 1 - n


def mirror_c(n):
    """Reverse the pronic block [s(s+1), (s+1)(s+2) - 1] containing n."""
    s = (isqrt(4 * n + 1) - 1) // 2
    return s * (s + 1) + (s + 1) * (s + 2) - 1 - n


def mirror_4(n):
    """Reverse the quad-square block [4m^2, 4(m+1)^2 - 1] containing n."""
    m = isqrt(n // 4)
    return 4 * m * m + 4 * (m + 1)**2 - 1 - n


def f_step(n):
    """One step of the two-mirrors map f = A o D."""
    return mirror_a(mirror_d(n))


def f_inv(n):
    """One step of the inverse map D o A."""
    return mirror_d(mirror_a(n))


def is_pronic(n):
    """Return True when n = s(s+1) for some s >= 0."""
    s = (isqrt(4 * n + 1) - 1) // 2
    return s * (s + 1) == n


# ---------------------------------------------------------------------------
# Formatting helpers
# ---------------------------------------------------------------------------


def sci_tex(value, digits, floor_it=False):
    """Return `value` (> 0) as LaTeX `a.bc \\times 10^{e}`.

    Integers use their exact digit count for the exponent; the mantissa is
    rounded (or floored, for a strict lower bound) to `digits` decimals.
    """
    if isinstance(value, int):
        exp = len(str(value)) - 1
    else:
        exp = floor(log10(value))
    mant = value / 10**exp
    scale = 10**digits
    if floor_it:
        mant = floor(mant * scale) / scale
    return f'{mant:.{digits}f} \\times 10^{{{exp}}}'


def group_int(n):
    """Return n with LaTeX comma grouping for n >= 1000."""
    digits = str(n)
    if len(digits) <= 3:
        return digits
    parts = []
    while digits:
        parts.append(digits[-3:])
        digits = digits[:-3]
    return '{,}'.join(reversed(parts))


def group_decimal(x):
    """Return x rounded to one decimal with LaTeX grouping of the integer part."""
    whole, frac = f'{x:.1f}'.split('.')
    return f'{group_int(int(whole))}.{frac}'


# ---------------------------------------------------------------------------
# Section 1: involutions, fixed points, mod-4 step, small orbits
# ---------------------------------------------------------------------------


def orbit_list(n0, cap):
    """Return the f-cycle through n0 as a list starting at n0."""
    seq = [n0]
    x = f_step(n0)
    while x != n0:
        if len(seq) >= cap:
            raise RuntimeError(f'orbit from {n0} exceeded {cap}')
        seq.append(x)
        x = f_step(x)
    return seq


def run_basic(e, log):
    """Check the involution, fixed-point and mod-4 facts and small orbits."""
    bad = 0
    for n in range(CENSUS_N):
        a_n = mirror_a(n)
        bad += mirror_a(a_n) != n
        bad += mirror_d(mirror_d(n)) != n
        bad += (a_n == n) != is_pronic(n)
        bad += mirror_d(n) == n
        bad += (f_step(n) - n) % 4 != 3
    e.check('involutions_fixed_points_mod4', bad == 0, f'{bad} failures')
    log.append(f'involution/fixed-point/mod-4 failures on [0, {CENSUS_N}): '
               f'{bad}')

    cyc0 = orbit_list(0, 64)
    e.check('cycle_of_0', cyc0 == [0, 3, 6, 1], str(cyc0))
    e.emit('cyc0_len', len(cyc0), note='Length of the cycle of 0')
    e.emit('cyc0_b', cyc0[1], note='f(0)')
    e.emit('cyc0_c', cyc0[2], note='f^2(0)')
    e.emit('d_of_0', mirror_d(0), note='D(0)')

    cyc2 = orbit_list(2, 64)
    lo2, hi2 = min(cyc2), max(cyc2)
    partner = [p for p in cyc2[1:] if is_pronic(p)]
    e.check('cycle_of_2_pronics', len(partner) == 1, str(partner))
    e.emit('cyc2_len', len(cyc2), note='Length of the cycle of 2')
    e.emit('cyc2_min', lo2, note='Minimum of the cycle of 2')
    e.emit('cyc2_max', hi2, note='Maximum of the cycle of 2')
    e.emit('cyc2_partner', partner[0], note='Pronic partner of 2')
    e.emit('cyc2_partner_step', cyc2.index(partner[0]),
           note='Step at which the cycle of 2 meets its partner')
    e.check('partner_at_half_cycle', cyc2.index(partner[0]) == len(cyc2) // 2)
    log.append(f'cycle of 0: {cyc0}; cycle of 2: length {len(cyc2)}, '
               f'range [{lo2}, {hi2}], pronic partner {partner[0]}')

    pronics = [s * (s + 1) for s in range(5)]
    e.emit('pronic_list', ', '.join(str(p) for p in pronics),
           tex=', '.join(f'${p}$' for p in pronics),
           note='First five pronic numbers')


# ---------------------------------------------------------------------------
# Section 1: Box 1 (kept verbatim in the manuscript)
# ---------------------------------------------------------------------------


def run_box1(e, log):
    """Run the Box 1 snippet exactly as printed."""
    A = lambda n: 2*isqrt(n)*(isqrt(n)+1) - n
    D = lambda n: (2*isqrt(n//2)+1)**2 - n
    f = lambda n: A(D(n))
    x, seq = 8, []
    while x not in seq: seq.append(x); x = f(x)
    assert len(seq) == 28 and len(seq) % 4 == 0
    assert [n for n in range(8) if f(n) >= 8] == [5]
    assert [n for n in range(8, 200) if f(n) < 8] == [17]
    exits = [n for n in range(seq[0]) if f(n) >= seq[0]]
    enters = [n for n in range(seq[0], 25 * seq[0]) if f(n) < seq[0]]
    e.check('box1_gate_g2', exits == [5] and enters == [17])
    e.emit('g2_exit', exits[0], note='Unique exit below g_2')
    e.emit('g2_exit_d', D(exits[0]), note='D of the exit at g_2')
    e.emit('g2_entrance', enters[0], note='Unique entrance at g_2')
    e.emit('g2_entrance_d', D(enters[0]), note='D of the entrance at g_2')
    e.emit('g2_entrance_f', f(enters[0]), note='f of the entrance at g_2')
    log.append(f'Box 1: cycle length {len(seq)}, exit {exits}, '
               f'entrance {enters}')


# ---------------------------------------------------------------------------
# Sections 2 and 3: Pell levels and the gate lemma
# ---------------------------------------------------------------------------


def pell_levels(count):
    """Return (g_k, s_k, m_k) for k = 1, ..., count."""
    out = []
    s, m = 1, 1
    for _ in range(count):
        out.append((min(s * s, 2 * m * m), s, m))
        s, m = s + 2 * m, s + m
    return out


def run_pell(e, log):
    """Emit Pell levels and check the gate lemma directly for small k."""
    levels = pell_levels(FAR_K)
    for k, (g, s, m) in enumerate(levels[:NEXT_K], 1):
        e.check(f'pell_sign_{k}', s * s - 2 * m * m == (-1)**k)
    for k in range(1, GATE_CHECK_KMAX + 1):
        g = levels[k - 1][0]
        e.emit(f'pell_g{k}', g, tex=group_int(g), note=f'Pell level g_{k}',
               auxiliary=k > 5)
    e.emit('pell_list',
           ', '.join(str(g) for g, _, _ in levels[:6]),
           tex=', '.join(f'${group_int(g)}$' for g, _, _ in levels[:6]),
           note='Pell levels g_1, ..., g_6')
    g5, s5, m5 = levels[4]
    e.check('g5_is_square', g5 == s5 * s5 and s5 * s5 - 2 * m5 * m5 == -1)
    e.emit('pell_s5', s5, note='s_5')
    e.emit('pell_m5', m5, note='m_5')
    e.emit('pell_g15', levels[GATE_KMAX - 1][0], note='Pell level g_15')
    e.emit('pell_g25', levels[LOG_KMAX - 1][0], note='Pell level g_25')
    e.emit('gate_kmax', GATE_KMAX, note='input_param: gate orbits followed')
    e.emit('log_kmax', LOG_KMAX, note='input_param: gate orbits in the log')
    ratio = (1 + sqrt(2))**2
    lim = levels[NEXT_K - 1][0] / levels[NEXT_K - 2][0]
    e.check('pell_ratio_limit', abs(ratio - lim) < 1e-9)
    e.emit('pell_ratio', ratio, fmt='.6f', note='(1 + sqrt 2)^2')

    for k in range(1, GATE_CHECK_KMAX + 1):
        g, s, m = levels[k - 1]
        exits = [x for x in range(g) if f_step(x) >= g]
        hi = max(g + 20, 2 * (m + 1)**2 + 5)
        enters = [y for y in range(g, hi) if f_step(y) < g]
        e.check(f'gate_lemma_k{k}', len(exits) == 1 and len(enters) == 1)
    e.emit('gate_check_kmax', GATE_CHECK_KMAX,
           note='input_param: levels with a direct gate-lemma check',
           auxiliary=True)
    log.append(f'Pell gate lemma checked directly for k <= {GATE_CHECK_KMAX}')

    g_far, s_far, m_far = levels[FAR_K - 1]
    e.check('pell_far_sign', s_far * s_far - 2 * m_far * m_far == 1)
    e.emit('far_k', FAR_K, note='input_param: far Pell index')
    e.emit('g1000_digits', len(str(g_far)), note='Digits of g_1000')
    e.emit('g1000_sci', g_far, tex=sci_tex(g_far, 1), note='g_1000')
    e.emit('s1000_digits', len(str(s_far)), note='Digits of s_1000',
           auxiliary=True)
    e.emit('s1000_sci', s_far, tex=sci_tex(s_far, 2, floor_it=True),
           note='Lower bound for s_1000')
    g_rv = levels[RV_K - 1][0]
    e.emit('rv_k', RV_K, note='input_param: Rauzy-Veech range reported in the paper')
    e.emit('g136_sci', g_rv, tex=sci_tex(g_rv, 2), note='g_136')
    return levels


# ---------------------------------------------------------------------------
# Section 4: gate orbits g_1..g_15 and Table 1
# ---------------------------------------------------------------------------


def orbit_summary(n0):
    """Return (length, minimum, maximum) of the f-cycle through n0."""
    x = f_step(n0)
    steps, lo, hi = 1, min(n0, x), max(n0, x)
    while x != n0:
        x = f_step(x)
        steps += 1
        if x < lo:
            lo = x
        elif x > hi:
            hi = x
    return steps, lo, hi


def read_gate_log(path):
    """Parse the archived gate-orbit log into rows and summary lines."""
    with open(path, encoding='utf-8') as fh:
        text = fh.read()
    row_re = re.compile(
        r'^\s*(\d+)\s+(\d+)\s+(\d+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+\S',
        re.M)
    rows = {}
    for k, g, length, below, above, gap in row_re.findall(text):
        rows[int(k)] = (int(g), int(length), float(below), float(above),
                        float(gap))
    ratio = re.search(r'length ratio .*?: ([\d.]+) to ([\d.]+)', text)
    nxt = re.search(r'g_(\d+) = (\d+)', text)
    closes = f'every level 1..{LOG_KMAX} closes' in text
    return rows, (ratio.group(1), ratio.group(2)), nxt, closes


def run_gates(e, log, levels):
    """Follow every gate orbit g_1..g_15 and build Table 1."""
    rows = []
    total = 0
    for k in range(1, GATE_KMAX + 1):
        g = levels[k - 1][0]
        length, lo, hi = orbit_summary(g)
        e.check(f'gate_orbit_mod4_k{k}', length % 4 == 0)
        total += length
        root = sqrt(g)
        reach = max(g - lo, hi - g) / root
        gap = (levels[k][0] - g) / root
        rows.append((k, g, length, lo, hi, reach, gap))
        if k <= 5:
            e.emit(f'gate_len{k}', length, note=f'Cycle length at g_{k}')
    e.emit('gate_len15', rows[-1][2], note='Cycle length at g_15')
    e.emit('gate_steps_sci', total, tex=sci_tex(total, 2),
           note='Total steps over g_1..g_15')
    log.append(f'gate orbits g_1..g_{GATE_KMAX}: {total} steps in total')

    gate_rows, ratio_txt, nxt, closes = read_gate_log(GATE_LOG)
    e.check('gate_log_complete', sorted(gate_rows) == list(
        range(1, LOG_KMAX + 1)) and closes)
    for k, g, length, _, _, _, _ in rows:
        e.check(f'gate_log_row_{k}', gate_rows[k][:2] == (g, length))
    for k in range(1, LOG_KMAX + 1):
        e.check(f'gate_log_level_{k}', gate_rows[k][0] == levels[k - 1][0])
    e.check('gate_log_next_level',
            int(nxt.group(1)) == NEXT_K
            and int(nxt.group(2)) == levels[NEXT_K - 1][0])

    lengths = [gate_rows[k][1] for k in range(1, LOG_KMAX + 1)]
    for k, length in enumerate(lengths, 1):
        e.check(f'gate_log_mod4_{k}', length % 4 == 0)
    ratios = [b / a for a, b in zip(lengths, lengths[1:])]
    lo_r, hi_r = min(ratios), max(ratios)
    e.check('gate_log_ratio_line', (f'{lo_r:.3f}', f'{hi_r:.3f}') == ratio_txt)
    e.emit('len_ratio_lo', lo_r, fmt='.3f', note='Smallest adjacent ratio')
    e.emit('len_ratio_hi', hi_r, fmt='.3f', note='Largest adjacent ratio')
    # This macro reads the rounded integer-root columns. The archived
    # extrema in make_hero_two_mirrors.py give the same peak to one
    # decimal place with a real square root (121.20500774... at k=22).
    reach_max = max(max(r[2], r[3]) for r in gate_rows.values())
    e.emit('log_reach_max', reach_max, fmt='.1f',
           note='Largest logged excursion in integer-root units (one decimal)')
    e.emit('g25_len', gate_rows[LOG_KMAX][1], note='Cycle length at g_25')
    g25, g26 = levels[LOG_KMAX - 1][0], levels[NEXT_K - 1][0]
    gap25 = (g26 - g25) / sqrt(g25)
    e.check('g25_gap_matches_log',
            sci_tex(gap25, 2) == sci_tex(gate_rows[LOG_KMAX][4], 2))
    e.emit('g25_gap_sci', gap25, tex=sci_tex(gap25, 2),
           note='Gap to g_26 over sqrt(g_25), from the exact levels')
    e.emit('first_log_k', GATE_KMAX + 1,
           note='input_param: first period imported from the log')

    body = []
    for k, g, length, _, _, reach, gap in rows:
        body.append(f'{k} & ${group_int(g)}$ & ${group_int(length)}$ & '
                    f'${reach:.1f}$ & ${group_decimal(gap)}$ \\\\')
    e.emit_table('gates_table', '\n'.join(body))
    return rows


# ---------------------------------------------------------------------------
# Section 4: census and leak
# ---------------------------------------------------------------------------


def run_census(e, log):
    """Census every A o D cycle meeting [0, CENSUS_N]."""
    seen = bytearray(CENSUS_N + 1)
    cycles = []
    for n0 in range(CENSUS_N + 1):
        if seen[n0]:
            continue
        x, length, lo, hi = n0, 0, n0, n0
        while True:
            if x <= CENSUS_N:
                seen[x] = 1
            lo, hi = min(lo, x), max(hi, x)
            x = f_step(x)
            length += 1
            if x == n0:
                break
        cycles.append((lo, length, hi))
    e.check('census_mod4', all(c[1] % 4 == 0 for c in cycles))
    longest = max(cycles, key=lambda c: c[1])
    e.check('census_longest_unique',
            sum(c[1] == longest[1] for c in cycles) == 1)
    positive = [c for c in cycles if c[0] > 0]
    widest = max(positive, key=lambda c: c[2] / c[0])
    e.check('census_ratio_unique',
            sum(c[2] * widest[0] == widest[2] * c[0] for c in positive) == 1)
    e.emit('census_n', CENSUS_N, note='input_param: census and leak range')
    e.emit('census_cycles', len(cycles), note='A o D cycles meeting range')
    e.emit('longest_len', longest[1], tex=group_int(longest[1]),
           note=XCHK + 'longest cycle length', auxiliary=True)
    e.emit('longest_lo', longest[0], note=XCHK + 'minimum of the longest cycle',
           auxiliary=True)
    e.emit('longest_hi', longest[2], note=XCHK + 'maximum of the longest cycle',
           auxiliary=True)
    e.emit('widest_ratio', widest[2] / widest[0], fmt='.1f',
           note=XCHK + 'largest max/min ratio', auxiliary=True)
    e.check('widest_is_cycle_of_2', widest[0] == 2)
    log.append(f'A o D census on [0, {CENSUS_N}]: {len(cycles)} cycles, '
               f'longest {longest}, widest {widest}')


def leak_profile(n_max):
    """Return (max, argmax, positions with leak 1, zero count) on [1, n_max]."""
    cur = 0
    best, best_at, ones, zeros = 0, 0, [], 0
    for x in range(n_max):
        if f_step(x) > x:
            cur += 1
        if f_inv(x) < x:
            cur -= 1
        if cur > best:
            best, best_at = cur, x + 1
        if cur == 1:
            ones.append(x + 1)
        elif cur == 0:
            zeros += 1
    return best, best_at, ones, zeros


def run_leak(e, log, levels):
    """Exact leak profiles on [1, CENSUS_N] and [1, LEAK_LONG_N]."""
    best, best_at, ones, zeros = leak_profile(CENSUS_N)
    k_ones = len(ones) // 2
    expect = [v for g, _, _ in levels[:k_ones] for v in (g, g + 1)]
    e.check('leak_ones_are_gates', ones == expect and zeros == 0)
    e.emit('leak_max', best, note=XCHK + 'largest leak on [1, 100000]',
           auxiliary=True)
    e.emit('leak_max_at', best_at, tex=group_int(best_at),
           note=XCHK + 'position of the largest leak', auxiliary=True)
    e.emit('leak_ones', len(ones), note='Integers with leak 1')
    e.emit('leak_ones_k', k_ones, note='Pell levels below 100000')

    best2, best2_at, ones2, zeros2 = leak_profile(LEAK_LONG_N)
    k2 = len(ones2) // 2
    expect2 = [v for g, _, _ in levels[:k2] for v in (g, g + 1)]
    e.check('leak_long_ones_are_gates', ones2 == expect2 and zeros2 == 0)
    e.emit('leak_long_n', LEAK_LONG_N, note='input_param: long leak range')
    e.emit('leak_long_max', best2, tex=group_int(best2),
           note='Largest leak on [1, 2000000]')
    e.emit('leak_long_at', best2_at, note='Position of that leak')
    e.emit('leak_long_ones', len(ones2), note='Integers with leak 1')
    e.emit('leak_long_k', k2, note='Pell levels below 2000000')
    log.append(f'leak: max {best} at {best_at}, {len(ones)} ones; '
               f'long: max {best2} at {best2_at}, {len(ones2)} ones')


# ---------------------------------------------------------------------------
# Sections 1 and 4: Pell-level 4-cycles and the settled neighbours
# ---------------------------------------------------------------------------


def read_meander_log(path):
    """Parse the archived g_1000 meander reduction and 4-cycle log."""
    with open(path, encoding='utf-8') as fh:
        text = fh.read()
    both = re.search(
        r'both sides: q-s (\d+), p-s (-\d+), steps right (\d+), '
        r'steps left (\d+)', text)
    g_line = re.search(r'g_1000 = (\d+)\.\.\. \((\d+) digits\)', text)
    s_line = re.search(r's_1000 = (\d+)\.\.\. \((\d+) digits\)', text)
    cyc = re.search(r'length (\d+)\.\.\. \((\d+) digits\), a multiple of 4: '
                    r'True', text)
    agree = both is not None and (
        f'agree on q-s = {both.group(1)} and its step count: True' in text
        and f'agree on p-s = {both.group(2)} and its step count: True' in text)
    four = re.findall(r'f-cycle (\d+) -> (\d+) -> (\d+) -> (\d+) -> \1', text)
    return both, g_line, s_line, cyc, agree, four


def run_four_cycles(e, log, levels):
    """Check the Pell-level 4-cycles of Theorem 7 for k = 1..6."""
    _, g_line, s_line, _, _, four = read_meander_log(MEANDER_LOG)
    g_far, s_far, _ = levels[FAR_K - 1]
    e.check('meander_log_g1000',
            str(g_far).startswith(g_line.group(1))
            and len(str(g_far)) == int(g_line.group(2)))
    e.check('meander_log_s1000',
            str(s_far).startswith(s_line.group(1))
            and len(str(s_far)) == int(s_line.group(2)))
    live = []
    for g, _, _ in levels[:FOUR_CYCLE_KMAX]:
        p0 = (g - 1) * g
        x = mirror_d(p0)
        y = mirror_a(x)
        p1 = mirror_d(y)
        ok = (is_pronic(p0) and is_pronic(p1) and p1 == (g + 1) * (g + 2)
              and p0 < x < y < p1 and f_step(p0) == y and f_step(y) == p1
              and f_step(p1) == x and f_step(x) == p0)
        e.check(f'four_cycle_g{g}', ok)
        live.append((str(p0), str(y), str(p1), str(x)))
    e.check('four_cycles_match_log', live == four)
    p0, y, p1, x = (int(v) for v in live[1])
    e.emit('fc2_p0', p0, note='p_0 at g_2')
    e.emit('fc2_y', y, note='f(p_0) at g_2')
    e.emit('fc2_p1', p1, note='p_1 at g_2')
    e.emit('fc2_x', x, note='f(p_1) at g_2')
    e.emit('four_cycle_kmax', FOUR_CYCLE_KMAX,
           note='input_param: Pell-level 4-cycles checked',
           auxiliary=True)
    log.append(f'Pell-level 4-cycles k <= {FOUR_CYCLE_KMAX}: {live[1]}')


def run_meander(e, log):
    """Report the archived g_1000 meander reduction."""
    both, _, _, cyc, agree, _ = read_meander_log(MEANDER_LOG)
    e.check('meander_log_agree', agree)
    e.emit('far_q_off', int(both.group(1)), note='q - s_1000 at g_1000')
    e.emit('far_p_off', -int(both.group(2)), note='s_1000 - p at g_1000')
    e.emit('far_steps_left', int(both.group(4)), note='Reduced left steps')
    e.emit('far_steps_right', int(both.group(3)), note='Reduced right steps')
    e.emit('far_cycle_digits', int(cyc.group(2)), note='Digits of the cycle')
    log.append(f'g_1000 meander: q-s {both.group(1)}, p-s {both.group(2)}')


def run_neighbours(e, log, levels):
    """Count A o B through CENSUS_N. Test A o C and A o M_4 below it."""
    walls = []
    for g, s, m in levels[:5]:
        w = (s * m)**2
        t = (isqrt(8 * w + 1) - 1) // 2
        e.check(f'sq_tri_wall_{g}', t * (t + 1) // 2 == w == g * (g + 1) // 2)
        walls.append(w)
    for i, w in enumerate(walls, 1):
        e.emit(f'wall{i}', w, tex=group_int(w),
               note=f'Square-triangular wall {i}')

    seen = bytearray(CENSUS_N + 1)
    ab_cycles = 0
    for n0 in range(CENSUS_N + 1):
        if seen[n0]:
            continue
        x = n0
        while True:
            if x <= CENSUS_N:
                seen[x] = 1
            x = mirror_a(mirror_b(x))
            if x == n0:
                break
        ab_cycles += 1
    e.emit('ab_cycles', ab_cycles,
           note=XCHK + 'A o B cycles meeting [0, 100000]', auxiliary=True)

    bad = 0
    for n in range(CENSUS_N):
        s = isqrt(n)
        d = n - s * s
        y = mirror_a(mirror_c(n))
        want = (s + 1)**2 + d + 2 if d >= s else (s - 1)**2 + d
        s2 = isqrt(y)
        bad += y != want or (y - s2 * s2 - s2) != (d - s) + 1
        m = isqrt(n // 4)
        z = mirror_a(mirror_4(n))
        bad += not 4 * m * m <= z < 4 * (m + 1)**2
    e.check('neighbour_formulas', bad == 0, f'{bad} failures')
    orbit10 = [10]
    for _ in range(5):
        orbit10.append(mirror_a(mirror_c(orbit10[-1])))
    e.check('ac_orbit_of_10', orbit10 == [10, 5, 2, 7, 14, 23])
    log.append(f'A o B cycles {ab_cycles}; walls {walls}; A o C orbit '
               f'{orbit10}')


def main():
    """Run every check, emit every value and write numbers.json."""
    e = Emitter()
    log = []
    run_basic(e, log)
    run_box1(e, log)
    levels = run_pell(e, log)
    run_gates(e, log, levels)
    run_census(e, log)
    run_leak(e, log, levels)
    run_four_cycles(e, log, levels)
    run_meander(e, log)
    run_neighbours(e, log, levels)
    e.save()
    for line in log:
        print(line)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
