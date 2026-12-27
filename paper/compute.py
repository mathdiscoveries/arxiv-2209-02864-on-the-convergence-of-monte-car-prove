"""Exact finite checks for the MC-UCB examples. Standard library only.

The induction, probability-one claims and transcendence arguments are in
the mathematical proof. No numerical trace establishes those statements.
"""

# Standard Library
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def witness():
    # Rewards as coefficients of 1 and the real cube root of 2.
    zero, one = (0, 0), (1, 0)
    rows = {}

    def both(state, reward, *successors):
        for action in (0, 1):
            rows[state, action] = reward, successors

    both('s', zero, 'x1', 'x2')
    both('w', zero, 'w', 'end')
    for i, d in [('1', one), ('2', (0, 1))]:
        x, z, y, h = (name + i for name in 'xzyh')
        rows[x, 0] = one, (y,)
        rows[x, 1] = zero, (z,)
        both(z, one, y)
        rows[y, 0] = d, (h, 'w')
        rows[y, 1] = zero, ('w',)
        both(h, d, 'w')
    return rows


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def paths(rows, state, history=(), prob=F(1)):
    if state == 'w':
        yield history, prob
        return
    check(len(history) < 5, history)
    for a in (0, 1):
        reward, dest = rows[state, a]
        for nxt in dest:
            step = (state, a, reward)
            yield from paths(rows, nxt, history + (step,), prob / len(dest))


def check_paths():
    rows = witness()
    check(len(rows) == 20, 'state-action count')
    for a in (0, 1):
        check(rows['w', a] == ((0, 0), ('w', 'end')), 'tail')
        check(rows['s', a] == ((0, 0), ('x1', 'x2')), 'start')
    # Independent Bellman check in the two-dimensional reward span.
    val = {'w': (0, 0), 'end': (0, 0)}
    for i, d in [('1', (1, 0)), ('2', (0, 1))]:
        mu = tuple(F(3, 2) * c for c in d)
        val['h' + i] = d
        val['y' + i] = mu
        val['x' + i] = val['z' + i] = plus((1, 0), mu)
    val['s'] = (F(7, 4), F(3, 4))
    for (state, a), (reward, dest) in rows.items():
        future = tuple(F(sum(val[t][j] for t in dest), len(dest))
                       for j in (0, 1))
        bad = state.startswith('y') and a == 1
        expected = (0, 0) if bad else val[state]
        check(plus(reward, future) == expected, (state, a))
        if bad:
            check(sum(val[state]) > 0, 'strict gap')
    count = 0
    for history, prob in paths(rows, 's'):
        count += 1
        i = history[1][0][1]
        returns, actions = {}, {}
        total = (0, 0)
        for state, a, reward in reversed(history):
            check(state not in returns, 'prefix repeat')
            total = plus(reward, total)
            returns[state], actions[state] = total, a
        y = 'y' + i
        check(returns['x' + i] == plus((1, 0), returns[y]), history)
        if actions[y] == 1:
            check(returns[y] == (0, 0) and prob == F(1, 2), history)
            check(len(history) <= 4, 'no time left for w')
        else:
            d = val['h' + i]
            check(returns[y] in (d, plus(d, d)) and prob == F(1, 4),
                  history)
    check(count == 48, count)
    # Rational root test for the monic cubic of the squared scale.
    check(all(r**3 != 4 for r in (-4, -2, -1, 1, 2, 4)), 'cubic')
    return count


# Integer interval certificates for the indices. For 1 <= u/v <= 2,
# log(u/v) = 2 sum (p/q)^(2j+1)/(2j+1), p/q <= 1/3.
SCALE = 10**24
TERMS = 28


def scaled_log(u, v):
    check(v <= u <= 2 * v, (u, v))
    p, q = u - v, u + v
    a, b = p, q
    lo = 0
    for j in range(TERMS):
        lo += (2 * SCALE * a) // ((2 * j + 1) * b)
        a, b = a * p * p, b * q * q
    # The scaled tail is bounded by 2*SCALE*(1/3)^(2J+1)/(1-1/9).
    check(18 * SCALE < 8 * 3**(2 * TERMS + 1), 'tail bound')
    return lo, lo + TERMS + 1


LOG_TWO = scaled_log(2, 1)


@lru_cache(None)
def bonus(n, m):
    shift = n.bit_length() - 1
    lo, hi = scaled_log(n, 1 << shift)
    lo += shift * LOG_TWO[0]
    hi += shift * LOG_TWO[1]
    return isqrt(lo * SCALE // m), isqrt(hi * SCALE // m) + 1


def choose(counts, totals, scale, b, offset):
    # totals count reward units above the integer offset.
    if 0 in counts:
        return counts.index(0)
    n = sum(counts)
    bounds = []
    for m, total in zip(counts, totals):
        lo, hi = bonus(n, m)
        base = offset * SCALE
        bounds.append((base + total * scale[0] // m + b * lo,
                       base + total * scale[1] // m + 1 + b * hi))
    for a in (0, 1):
        if bounds[a][0] > bounds[1 - a][1]:
            return a
    raise ArithmeticError(('unresolved comparison', counts, bounds))


def trace(length, scale, b, initial, coins=None):
    cx, cy, sx, sy = [0, 0], [0, 0], [0, 0], [0, 0]
    swap = initial[0] ^ initial[1]
    for t in range(length):
        if t == 0:
            x, y = initial
        else:
            x = choose(cx, sx, scale, b, int(coins is not None))
            y = choose(cy, sy, scale, b, 0)
        check(x ^ y == swap, (t, cx, cy))
        units = 0 if y else 1 + (coins[t] if coins is not None else 0)
        cx[x] += 1
        cy[y] += 1
        sx[x] += units
        sy[y] += units
        check(sx[1 ^ swap] == 0 and cx[1 ^ swap] == cy[1], t)
    return cy[1]


def check_traces():
    root = 1259921049894873164767210
    check(root**3 < 2 * SCALE**3 < (root + 1)**3, 'cube root')
    scales = [(SCALE, SCALE), (root, root + 1)]
    total = 0
    for initial in product((0, 1), repeat=2):
        count = trace(8192, scales[0], 1, initial)
        check(count == 9, ('two-step count', count))
        for scale in scales:
            for coins in product((0, 1), repeat=10):
                trace(10, scale, 3, initial, coins)
                total += 1
    return total


def check_recovery_bounds():
    # Squared margins for the three ranges of m in the recovery proof.
    for k in range(2, 129):
        for m in range(1, 32 * k + 1):
            j = min(k, m) - int(m == k)
            check(4 * (4 * k - 1) * m >= (4 * j + 1)**2, (k, m))
    check(F(1, 3) < F(3, 4)**2, 'large count margin')


if __name__ == '__main__':
    from ouropen_emit import Emitter

    out = Emitter()
    out.emit('prefixes', check_paths(), note='Prefixes up to w')
    out.emit('traces', check_traces(), note='Two scales and four starts')
    rounds = out.emit('rounds', 8192, note='input_param: Unit two-step horizon')
    counts = {trace(rounds, (SCALE, SCALE), 1, x)
              for x in product((0, 1), repeat=2)}
    check(len(counts) == 1, counts)
    out.emit('zeros', counts.pop(), note='Zero returns for each start')
    check_recovery_bounds()
    out.check('margin', True, 'All integer recovery inequalities passed')
    out.save()
