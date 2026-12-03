# Numerical checks

Two scripts (Python 3, standard library only) check the statements of the note independently of the Lean development.
They are checks over a finite range, not proofs.

## `af_check.py` (Sections 2 to 4; output `af_check_out.txt`)

Exact integer and rational arithmetic.

1. The congruence `A(h/p) ≡ (p-1) - 2h(p²-1)/24 - (h/p) hB(p) (mod 4)` for all `164798` pairs `(h, p)` with `3 < p < 1500`,
   `1 ≤ h < p`.
2. `A(2a/p) = (a/p)(2 - (2/p)) hB(p)` exactly, for the same primes and all `a`.
3. `A(2/p)` equals Jacobi's sum `∑_{0<x<p/2} (x/p)` (classical; not formalized).
4. The congruence for `A(N)` modulo `4` for all odd `N < 4000`, with the weighted class numbers counted from reduced forms.

Result: 0 mismatches. Items 1, 2 and 4 are proved in the Lean development.

## `os_check.py` (Sections 5 to 8; output `os_check_out.txt`)

Integer quantities are computed exactly; the octic formula uses floating-point eighth roots of unity with tolerance `1e-6`.

1. The sign form of `F` for all `a` and all primes `3 < p < 600`.
2. `F(a) mod 4` for `p ≡ 1, 5 (mod 8)`, same range.
3. The quartic orbit `∑_{a ∈ K_4} F(a) = 2 q Im S(ψ)` and the oddness of `q Im S(ψ)`, all primes `p ≡ 5 (mod 8)` below 3000.
4. The octic formula (case `m = 8` of `orbit_odd`) and `4 ∣ ∑_{a ∈ K_8} F(a)`, all primes `p ≡ 1 (mod 8)` below 3000.
5. `q = h(-4p)/2` for `p ≡ 5 (mod 8)` (classical; not formalized), class numbers counted from reduced forms.

Result: 0 mismatches. Items 1 to 4 are proved in the Lean development.

```
python3 af_check.py > af_check_out.txt
python3 os_check.py > os_check_out.txt
```
