# Numerical checks

`af_check.py` (Python 3, standard library only, exact integer and rational arithmetic) checks the statements of the note
independently of the Lean development. Output: `af_check_out.txt`.

1. The congruence `A(h/p) ≡ (p-1) - 2h(p²-1)/24 - (h/p) hB(p) (mod 4)` for all `164798` pairs `(h, p)` with `3 < p < 1500`,
   `1 ≤ h < p`.
2. `A(2a/p) = (a/p)(2 - (2/p)) hB(p)` exactly, for the same primes and all `a`.
3. `A(2/p)` equals Jacobi's sum `∑_{0<x<p/2} (x/p)` (classical; not formalized).
4. The congruence for `A(N)` modulo `4` for all odd `N < 4000`, with the weighted class numbers counted from reduced forms.

Result: 0 mismatches. These are checks over a finite range, not proofs; items 1, 2 and 4 are proved in the Lean
development.

```
python3 af_check.py > af_check_out.txt
```
