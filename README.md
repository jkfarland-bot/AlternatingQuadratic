# AlternatingQuadratic

Lean 4 / Mathlib formalization accompanying J. S. Farland, *The alternating quadratic floor sum modulo 4: lattice counts,
class numbers, and even numerators* (preprint, Zenodo, 2026).

For odd `N` and an integer `h` let `A(h/N) = ∑_{n=1}^{(N-1)/2} (-1)^⌊hn²/N⌋` and `L(h/N) = ∑_{n=1}^{(N-1)/2} ⌊hn²/N⌋`.
The weight is the parity of a lattice count, so `A` is determined modulo `4` by `L`, and `L` is evaluated through the
Bernoulli form `hB(p) = -(1/p) ∑_{a<p} a (a/p)` of the class number.

## What is formalized

- `A_modEq`: `A(h/N) ≡ (N-1)/2 - 2 L(h/N) (mod 4)` for all `h`, `N`.
- `L_identity`: for an odd prime `p ∤ h`, `24p L(h/p) = hp(p²-1) - 6p(p-1) - 12 (h/p) S(p)`, where `S(p) = ∑_a a (a/p)`.
- `p_dvd_S`, `S_eq_zero`: `p ∣ S(p)` for `p > 3`, and `S(p) = 0` for `p ≡ 1 (mod 4)`.
- `two_L_exact`, `A_prime_modEq`: for a prime `p > 3`, `p ∤ h`,
  `2 L(h/p) = 2h (p²-1)/24 - (p-1)/2 + (h/p) hB(p)` and
  `A(h/p) ≡ (p-1) - 2h (p²-1)/24 - (h/p) hB(p) (mod 4)`.
- `A_one_mod_four`, `A_three_mod_four`: `A(p) ≡ (p-1)/2 (mod 4)` for `p ≡ 1 (mod 4)`; for `p ≡ 3 (mod 4)`, `hB(p)` is odd
  and `A(p) ≡ hB(p) - (p+1)/2 (mod 4)`.
- `A_even`: `A(2a/p) = (a/p)(2 - (2/p)) hB(p)` exactly.
- `L_one_eq`, `A_odd_modEq`: for every odd `N`, `24 L(1/N) = N² - 1 - 12 S_N` and
  `A(N) ≡ (N-1)/2 - ((N²-1)/12 - (N - s(N))/2 + ∑_{d∣N} G(d)) (mod 4)`, with `S_N`, `s`, `G` from
  [MeanResidue](https://github.com/jkfarland-bot/MeanResidue) (`v1.03`).
- `hB_eq_meanResidue`: `hB(p)` agrees with MeanResidue's Bernoulli form written with the Jacobi symbol.

`Challenge.lean` restates the definitions and the statements; `Solution.lean` imports the proofs in `AlternatingQuadratic/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only.

Not formalized: Dirichlet's class number formula (`hB(p) = h(-p)` for `p ≡ 3 (mod 4)`) and the conductor formula, which are
quoted in the note and in MeanResidue to interpret `hB` and `G` as class numbers; and the identification of `A(2/p)` with
Jacobi's sum `∑_{0<x<p/2} (x/p)`, which is checked numerically in [`numerics/`](numerics/).

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
