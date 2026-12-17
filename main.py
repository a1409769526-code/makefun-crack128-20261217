import os
import sys
from math import gcd

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
BASES = [2, 325, 9375, 28178, 450775, 9780504, 1795265022]


def is_prime(n):
    for p in SMALL:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in BASES:
        a %= n
        if a == 0:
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


def rho(n, seed=1):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    y = seed + 1
    c = seed
    m = 128
    g = 1
    r = 1
    q = 1
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r and g == 1:
            ys = y
            for _ in range(min(m, r - k)):
                y = (y * y + c) % n
                q = q * abs(x - y) % n
            g = gcd(q, n)
            k += m
        r <<= 1
    if g == n:
        g = 1
        while g == 1:
            ys = (ys * ys + c) % n
            g = gcd(abs(x - ys), n)
    if g == n:
        return rho(n, seed + 1)
    return g


def factor(n, out):
    if n == 1:
        return
    if is_prime(n):
        out.append(n)
        return
    d = rho(n)
    factor(d, out)
    factor(n // d, out)


def solve(text):
    nums = list(map(int, text.split()))
    if not nums:
        return ""
    count = nums[0]
    lines = []
    cache = {}
    for n in nums[1:1 + count]:
        if n in cache:
            lines.append(cache[n])
            continue
        rest = n
        fac = []
        for p in SMALL:
            while rest % p == 0:
                fac.append(p)
                rest //= p
        if rest > 1:
            factor(rest, fac)
        fac.sort()
        line = " ".join(map(str, fac))
        cache[n] = line
        lines.append(line)
    return "\n".join(lines) + "\n"


def main():
    path = None
    if os.path.isdir("/input"):
        for name in os.listdir("/input"):
            if name.endswith(".in"):
                path = name
                break
    if path:
        with open("/input/" + path) as f:
            data = f.read()
        os.makedirs("/output", exist_ok=True)
        with open("/output/" + path[:-3] + ".out", "w") as f:
            f.write(solve(data))
    else:
        sys.stdout.write(solve(sys.stdin.read()))


if __name__ == "__main__":
    main()
