import os
import sys
from math import gcd, isqrt

_SMALL_BASES = (2, 3, 5, 7)
_BASES64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def _make_small_primes(limit=1000):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * (((limit - i * i) // i) + 1)
    return tuple(i for i in range(2, limit + 1) if sieve[i])


_SMALL_PRIMES = _make_small_primes(1000)
_SMALL_PRIMORIAL = 1
for _p in _SMALL_PRIMES:
    _SMALL_PRIMORIAL *= _p

# Pollard p-1 stage-1 exponent: lcm(1..P1_LIMIT), and stage-2 prime list up to P2_LIMIT.
_P1_LIMIT = 2000
_P2_LIMIT = 30000
_P1_EXPONENT = 1
for _p in _make_small_primes(_P1_LIMIT):
    _pk = _p
    while _pk * _p <= _P1_LIMIT:
        _pk *= _p
    _P1_EXPONENT *= _pk
_P2_PRIMES = tuple(p for p in _make_small_primes(_P2_LIMIT) if p > _P1_LIMIT)
_P2_MAXGAP = max(b - a for a, b in zip(_P2_PRIMES, _P2_PRIMES[1:])) if len(_P2_PRIMES) > 1 else 1
_P2_GAPS = tuple(b - a for a, b in zip(_P2_PRIMES, _P2_PRIMES[1:]))
_P2_GAP_PAIRS = tuple(zip(_P2_GAPS[::2], _P2_GAPS[1::2]))
_P2_GAP_LAST = _P2_GAPS[-1] if len(_P2_GAPS) & 1 else 0
del _p, _pk


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if (n & 1) == 0:
        return False
    if n % 3 == 0:
        return n == 3

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    bases = _SMALL_BASES if n < 3215031751 else _BASES64
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho(n):
    # n is odd, composite, has no factor <= 1000, and is not a perfect square.
    c = 1
    gcd_ = gcd
    while True:
        y = (c * 2654435761 + 2) % n
        if y < 2:
            y += 2
        m = 128
        g = 1
        r = 1
        q = 1
        while g == 1:
            x = y
            full, rem = divmod(r, 4)
            for _ in range(full):
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
            for _ in range(rem):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = r - k
                if lim > m:
                    lim = m
                pairs = lim >> 1
                for _ in range(pairs):
                    y = (y * y + c) % n
                    d1 = x - y
                    y = (y * y + c) % n
                    d2 = x - y
                    q = q * d1 * d2 % n
                if lim & 1:
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd_(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd_(x - ys, n)
        if g != n:
            return g
        c += 1


def _fermat_close(n, limit=256):
    a = isqrt(n)
    if a * a == n:
        return a
    a += 1
    for _ in range(limit):
        b2 = a * a - n
        b = isqrt(b2)
        if b * b == b2:
            return a - b
        a += 1
    return 0


def _factor_into(n, out, hints):
    if n == 1:
        return
    if is_prime(n):
        out.append(n)
        return
    h = hints.get(n)
    if h is not None and 1 < h < n:
        _factor_into(h, out, hints)
        _factor_into(n // h, out, hints)
        return
    r = isqrt(n)
    if r * r == n:
        _factor_into(r, out, hints)
        _factor_into(r, out, hints)
        return
    d = _fermat_close(n)
    if d:
        _factor_into(d, out, hints)
        _factor_into(n // d, out, hints)
        return
    # Pollard p-1 stage 1 (one C-level modular exponentiation).
    a = pow(2, _P1_EXPONENT, n)
    g = gcd(a - 1, n)
    if 1 < g < n:
        _factor_into(g, out, hints)
        _factor_into(n // g, out, hints)
        return
    # Stage 2: catch p-1 = (P1-smooth) * q with prime q in (P1_LIMIT, P2_LIMIT].
    if g == 1:
        powers = [1] * (_P2_MAXGAP + 1)
        for i in range(1, _P2_MAXGAP + 1):
            powers[i] = powers[i - 1] * a % n
        primes2 = _P2_PRIMES
        first = primes2[0]
        c = pow(a, first, n)
        acc = c - 1
        for d1, d2 in _P2_GAP_PAIRS:
            c = c * powers[d1] % n
            t = c - 1
            c = c * powers[d2] % n
            acc = acc * t * (c - 1) % n
        if _P2_GAP_LAST:
            c = c * powers[_P2_GAP_LAST] % n
            acc = acc * (c - 1) % n
        g = gcd(acc, n)
        if 1 < g < n:
            _factor_into(g, out, hints)
            _factor_into(n // g, out, hints)
            return
    d = _rho(n)
    _factor_into(d, out, hints)
    _factor_into(n // d, out, hints)


def factor_number(n, hints):
    if n == 0:
        return [0]
    if n < 0:
        n = -n
    if n == 1:
        return []
    out = []
    g = gcd(n, _SMALL_PRIMORIAL)
    if g > 1:
        for p in _SMALL_PRIMES:
            if g % p == 0:
                while n % p == 0:
                    out.append(p)
                    n //= p
                g //= p
                if g == 1:
                    break
    _factor_into(n, out, hints)
    out.sort()
    return out


def _pair_hints(unique):
    hints = {}
    ln = len(unique)
    gcd_ = gcd
    for i in range(ln):
        a = unique[i]
        if a <= 1:
            continue
        for j in range(i + 1, ln):
            b = unique[j]
            if b <= 1:
                continue
            g = gcd_(a, b)
            if g == 1:
                continue
            if 1 < g < a:
                hints.setdefault(a, g)
            elif g == a and a < b:
                hints.setdefault(b, a)
            if 1 < g < b:
                hints.setdefault(b, g)
            elif g == b and b < a:
                hints.setdefault(a, b)
    return hints


def solve_text(text):
    data = text.split()
    if not data:
        return ""
    count = int(data[0])
    nums = [int(x) for x in data[1:count + 1]]
    unique = list(dict.fromkeys(nums))
    hints = _pair_hints(unique)
    cache = {}
    for n in unique:
        cache[n] = factor_number(n, hints)
    lines = [" ".join(map(str, cache[n])) for n in nums]
    return "\n".join(lines) + ("\n" if lines else "")


def _resolve_paths(argv):
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    if len(argv) >= 2:
        arg = argv[1]
        if len(argv) >= 3:
            return arg, argv[2]
        candidate = os.path.join(in_dir, arg + ".in")
        if os.path.exists(candidate):
            return candidate, os.path.join(out_dir, arg + ".out")
        if os.path.exists(arg):
            base = os.path.basename(arg)
            if base.endswith(".in"):
                base = base[:-3]
            return arg, os.path.join(out_dir, base + ".out")
        return candidate, os.path.join(out_dir, arg + ".out")
    return None, None


def main():
    in_path, out_path = _resolve_paths(sys.argv)
    if in_path is None:
        data = sys.stdin.buffer.read().decode()
        sys.stdout.buffer.write(solve_text(data).encode())
        return
    with open(in_path, "rb") as f:
        data = f.read().decode()
    result = solve_text(data)
    parent = os.path.dirname(out_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(result)


if __name__ == "__main__":
    main()