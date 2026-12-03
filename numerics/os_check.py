"""Numerical checks for 'Orbit sums of the alternating quadratic floor sum' (exact integer arithmetic; characters in
exact cyclotomic form via exponents).

For an odd prime p, F(a) = A(h/p) with h the odd lift of a, A(h/p) = sum_{n=1}^{(p-1)/2} (-1)^floor(h n^2/p).

1. Sign form: F(a) = sum_n (-1)^n (-1)^{(a n^2 mod p)}, all a, all primes 3 < p < P1.
2. F modulo 4: F(a) = 0 (mod 4) for p = 1 (mod 8), F(a) = 2 (mod 4) for p = 5 (mod 8), a != 0, same range.
3. Quartic orbit, p = 5 (mod 8): sum of F over the fourth powers equals 2 q Im S(psi), where q = sum_{n<=(p-1)/4} (n/p),
   S(psi) = sum_{n<=(p-1)/2} psi(n), psi(2) = i; and q Im S(psi) is odd. All primes p = 5 (mod 8) below P2.
4. Octic orbit, p = 1 (mod 8) (orders 8 with an odd character need p = 9 (mod 16)): 8 times the sum of F over the eighth
   powers equals 4 sum over odd j < 8 of chi^j(2) Q(chi^{2j}) S(chi^{-j}) (the orbit_odd formula), and the sum of F over
   the eighth powers is divisible by 4, so (p-1) A_8(p) is divisible by 32. All primes p = 1 (mod 8) below P2.
5. Class numbers (classical, quoted in the note, not formalized): q = h(-4p)/2 for p = 5 (mod 8), with h(-4p) counted from
   reduced forms.
"""
import cmath

P1, P2 = 600, 3000

def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def A(h, p):
    return sum(1 if (h * n * n // p) % 2 == 0 else -1 for n in range(1, (p - 1) // 2 + 1))

def oddlift(a, p):
    return a if a % 2 else a + p

def prim_root(p):
    fs = [q for q in primes(p) if (p - 1) % q == 0]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))

def hform(D):
    """h(-D): number of reduced primitive positive definite forms of discriminant -D"""
    h = 0; a = 1
    from math import gcd
    while 3 * a * a <= D:
        for b in range(-a + 1, a + 1):
            if (b * b + D) % (4 * a): continue
            c = (b * b + D) // (4 * a)
            if c < a or (c == a and b < 0): continue
            if gcd(gcd(a, abs(b)), c) == 1: h += 1
        a += 1
    return h

bad = {k: 0 for k in range(1, 6)}; cnt = {k: 0 for k in range(1, 6)}
for p in primes(P1):
    if p <= 3: continue
    M = (p - 1) // 2
    for a in range(1, p):
        F = A(oddlift(a, p), p)
        F2 = sum((-1) ** n * (-1) ** ((a * n * n) % p) for n in range(1, M + 1))
        cnt[1] += 1; bad[1] += F != F2
        if p % 8 in (1, 5):
            cnt[2] += 1; bad[2] += F % 4 != (0 if p % 8 == 1 else 2)

for p in primes(P2):
    if p % 8 not in (1, 5): continue
    g = prim_root(p); ind = {pow(g, e, p): e for e in range(p - 1)}
    M = (p - 1) // 2
    if p % 8 == 5:
        s = next(s for s in (1, 3) if (s * ind[2]) % 4 == 1)          # psi(g) = i^s, psi(2) = i
        psi = lambda n: 1j ** ((s * ind[n % p]) % 4)
        K = [pow(g, 4 * e, p) for e in range((p - 1) // 4)]
        T = sum(A(oddlift(a, p), p) for a in K)
        q = sum(1 if pow(n, M, p) == 1 else -1 for n in range(1, (p - 1) // 4 + 1))
        ImS = round(sum(psi(n) for n in range(1, M + 1)).imag)
        cnt[3] += 1; bad[3] += (T != 2 * q * ImS) or (q * ImS) % 2 != 1
        cnt[5] += 1; bad[5] += 2 * q != hform(4 * p)
    else:
        z = cmath.exp(2j * cmath.pi / 8)
        chi = lambda n, j: z ** ((j * ind[n % p]) % 8)                # chi(g) = z, an order-8 character
        K = [pow(g, 8 * e, p) for e in range((p - 1) // 8)]
        T = sum(A(oddlift(a, p), p) for a in K)
        rhs = 0
        for j in range(8):
            if abs(chi(p - 1, j) + 1) > 1e-9: continue                 # chi^j odd
            Qs = sum(chi(n, 2 * j) for n in range(1, (p - 1) // 4 + 1))
            Sm = sum(chi(n, -j) for n in range(1, M + 1))
            rhs += chi(2, j) * Qs * Sm
        cnt[4] += 1; bad[4] += abs(8 * T - 4 * rhs) > 1e-6 or T % 4 != 0

names = {1: "sign form", 2: "F mod 4", 3: "quartic orbit and oddness", 4: "octic orbit formula and 4 | sum",
         5: "q = h(-4p)/2"}
for k in range(1, 6):
    print(f"{k}. {names[k]}: {cnt[k]} cases, mismatches: {bad[k]}")
