"""Numerical checks for 'The alternating quadratic floor sum modulo 4' (exact integer arithmetic).

1. A(h/p) = (p-1) - 2h(p^2-1)/24 - (h/p) h(-p) [p = 3 mod 4]  (mod 4), all primes 3 < p < P, all 1 <= h < p.
2. A(2a/p) = (a/p)(2 - (2/p)) h(-p) for p = 3 mod 4 and 0 for p = 1 mod 4, exactly.
3. A(2/p) equals Jacobi's sum sum_{x<p/2} (x/p) (the classical identification, not formalized).
4. A(N) = (N-1)/2 - ((N^2-1)/12 - (N - s(N))/2 + T(N))  (mod 4) for odd N < NMAX, where T(N) is the sum of the weighted
   class numbers h*(-c) over the divisors c = 0, 3 (mod 4) of N (here N odd, so c = 3 mod 4), counted from reduced forms.
"""
from fractions import Fraction as Fr
import sys

def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def A(h, N):
    return sum(1 if (h * n * n // N) % 2 == 0 else -1 for n in range(1, (N - 1) // 2 + 1))

def leg(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def hstar(D):
    """weighted class number h*(-D) of positive definite forms of discriminant -D (D = 0, 3 mod 4), from reduced forms"""
    tot = Fr(0)
    a = 1
    while 3 * a * a <= D:
        for b in range(-a + 1, a + 1):
            if (b * b + D) % (4 * a) == 0:
                c = (b * b + D) // (4 * a)
                if c < a: continue
                if b < 0 and (a == c): continue
                from math import gcd
                if gcd(gcd(a, abs(b)), c) != 1:   # count only primitive forms for h; h* sums over all orders separately below
                    continue
                w = 1
                if a == b == c: w = 3
                elif b == 0 and a == c: w = 2
                tot += Fr(1, w)
        a += 1
    return tot

def Tsum(N):
    """sum over divisors c = 0,3 mod 4 of N of h*(-c), with h*(-c) counting primitive forms of discriminant -c"""
    return sum((hstar(c) for c in range(1, N + 1) if N % c == 0 and c % 4 in (0, 3)), Fr(0))

def s_of(N):
    return sum(1 for k in range(N) if (k * k) % N == 0)

if __name__ == "__main__":
    P = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
    bad = cnt = 0
    for p in primes(P):
        if p <= 3: continue
        hp = hstar(p) if p % 4 == 3 else 0
        J = sum(leg(x, p) for x in range(1, (p - 1) // 2 + 1))
        for h in range(1, p):
            rhs = (p - 1) - 2 * h * ((p * p - 1) // 24) - (leg(h, p) * hp if p % 4 == 3 else 0)
            if (A(h, p) - rhs) % 4: bad += 1
            cnt += 1
        for a in range(1, p):
            ex = leg(a, p) * (2 - leg(2, p)) * hp if p % 4 == 3 else 0
            if A(2 * a, p) != ex: bad += 1
        if A(2, p) != J: bad += 1
    print(f"1-3: primes 3 < p < {P}: {cnt} pairs (h, p) and all even numerators checked, mismatches: {bad}")
    bad = cnt = 0
    for N in range(1, NMAX, 2):
        val = Fr((N - 1) // 2) - (Fr(N * N - 1, 12) - Fr(N - s_of(N), 2) + Tsum(N))
        d = Fr(A(1, N)) - val
        if d.denominator != 1 or d.numerator % 4: bad += 1
        cnt += 1
    print(f"4: odd N < {NMAX}: {cnt} values checked, mismatches: {bad}")
