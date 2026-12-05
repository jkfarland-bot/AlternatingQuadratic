# AlternatingQuadratic

Lean 4 / Mathlib formalization accompanying J. S. Farland, *The alternating quadratic floor sum: congruences modulo 4,
class numbers, and orbit sums over subgroups* (preprint, Zenodo, 2026,
[doi:10.5281/zenodo.24796053](https://doi.org/10.5281/zenodo.24796053)).

Software DOI (all versions): [10.5281/zenodo.24795415](https://doi.org/10.5281/zenodo.24795415); v1.0.0:
[10.5281/zenodo.24795416](https://doi.org/10.5281/zenodo.24795416).

For odd `N` and a numerator `h` let `A(h/N) = ∑_{n=1}^{(N-1)/2} (-1)^⌊hn²/N⌋` and `L(h/N) = ∑_{n=1}^{(N-1)/2} ⌊hn²/N⌋`.
The weight is the parity of a lattice count, so `A` is determined modulo `4` by `L`, and `L` is evaluated through the
Bernoulli form `hB(p) = -(1/p) ∑_{a<p} a (a/p)` of the class number. The note allows integer numerators; the Lean
statements below take every numerator (`h`, and `a` in `A(2a/p)`) to be a natural number. For a prime `p` the function
`F(a) = A(h/p)`, `h` the odd representative of `a` in `[1, 2p)`, is then studied on `(Z/p)^×`: its Fourier coefficients
and its sums over subgroups.

## What is formalized

Congruences (namespace `AlternatingQuadratic`, Sections 2 to 4 of the note):

- `A_modEq`: `A(h/N) ≡ K - 2 L(h/N) (mod 4)` for all natural numbers `h`, `N`, where `K = ⌊(N-1)/2⌋` is the number
  of summands (natural-number subtraction and division, so `K = 0` for `N ≤ 2`).
- `L_identity`: for an odd prime `p` and a natural number `h` with `p ∤ h`,
  `24p L(h/p) = hp(p²-1) - 6p(p-1) - 12 (h/p) S(p)`, where `S(p) = ∑_a a (a/p)`.
- `p_dvd_S`, `S_eq_zero`: `p ∣ S(p)` for `p > 3`, and `S(p) = 0` for `p ≡ 1 (mod 4)`.
- `two_L_exact`, `A_prime_modEq`: for a prime `p > 3` and a natural number `h` with `p ∤ h`, with
  `hB(p) = -S(p)/p` (an integer by `p_dvd_S`), `2 L(h/p) = 2h (p²-1)/24 - (p-1)/2 + (h/p) hB(p)` and
  `A(h/p) ≡ (p-1) - 2h (p²-1)/24 - (h/p) hB(p) (mod 4)`.
- `A_one_mod_four`, `A_three_mod_four`: for a prime `p > 3`, `A(1/p) ≡ (p-1)/2 (mod 4)` if `p ≡ 1 (mod 4)`; if
  `p ≡ 3 (mod 4)`, `hB(p)` is odd and `A(1/p) ≡ hB(p) - (p+1)/2 (mod 4)`.
- `A_even`: for a prime `p > 3` and a natural number `a` with `p ∤ a`, `A(2a/p) = (a/p)(2 - (2/p)) hB(p)` exactly.
- `L_one_eq`, `A_odd_modEq`: for every odd `N`, `24 L(1/N) = N² - 1 - 12 S_N`, and there is an integer `m` with
  `A(1/N) = (N-1)/2 - ((N²-1)/12 - (N - s(N))/2 + ∑_{d∣N} G(d)) + 4m` in `ℚ`, with `S_N`, `s`, `G` from
  [MeanResidue](https://github.com/jkfarland-bot/MeanResidue) (`v1.03`). So the bracket is an integer and determines
  `A(1/N)` modulo 4; that `G(d)` is a weighted class number is quoted (see below).
- `hB_eq_meanResidue`: for a prime `p > 3`, `hB(p)` agrees with MeanResidue's Bernoulli form written with the Jacobi
  symbol.

Orbit sums (namespace `OrbitSums`, Sections 5 to 8), for an odd prime `p` and `F(a) = A(h/p)` with `h` the odd
representative of `a` in `[1, 2p)`, with `ε(x) = (-1)^⟨x⟩`, `G(η) = ∑_x ε(x) η(x)`,
`H(η) = ∑_{n≤(p-1)/2} (-1)^n η(n)`, `S(η) = ∑_{n≤(p-1)/2} η(n)` and `Q(η) = ∑_{n≤(p-1)/4} η(n)`:

- `F_eq`: the sign form `F(a) = ∑_{n≤(p-1)/2} (-1)^n ε(an²)`, for every residue `a`.
- `G_eq`, `H_eq`, `G_even`, `S_even`: the half-sum identities `G(η) = 2η(2) S(η) - ∑_x η(x)` and
  `H(η) = 2η(2) Q(η) - S(η)`; `G(η) = 0` for every even `η`, and `S(η) = 0` for every even `η ≠ 1`.
- `fhat_eq`: `∑_a F(a) χ̄(a) = H(χ²) G(χ̄)`.
- `orbit_general`: for `χ^m = 1` and any function `f` on `ℤ/p`, `m ∑_{χ(a)=1} f(a) = ∑_{j<m} ∑_a f(a) χ̄^j(a)`.
- `orbit`: for `χ^m = 1`, `m ∑_{χ(a)=1} F(a) = ∑_{j<m} H(χ^{2j}) G(χ̄^j)`.
- `orbit_odd`: for `p ≡ 1 (mod 4)` and `χ^m = 1`,
  `m ∑_{χ(a)=1} F(a) = 4 ∑_{j<m, χ^j(-1)=-1} χ^j(2) Q(χ^{2j}) S(χ̄^j)`; the sum runs over the indices `j < m` with
  `χ^j(-1) = -1`, not over odd `j`.
- `quartic_card`, `quartic`: for `ψ^4 = 1`, `ψ(2) = i`, the kernel has `(p-1)/4` elements and
  `∑_{ψ(a)=1} F(a) = 2 Q(ψ²) Im S(ψ)`.
- `F_mod_four_one`, `F_mod_four_five`: for `a ≢ 0 (mod p)`, `F(a) ≡ 0 (mod 4)` if `p ≡ 1 (mod 8)` and `F(a) ≡ 2 (mod 4)`
  if `p ≡ 5 (mod 8)`.
- `quartic_odd`: for `p ≡ 5 (mod 8)` and `ψ` with `ψ^4 = 1`, `ψ(2) = i`, `Q(ψ²) Im S(ψ)` is an odd integer; with
  `quartic`, the kernel sum `∑_{ψ(a)=1} F(a)` is twice an odd integer, so it is `2` modulo `4`.
- `orbit_dvd_four`: for `p ≡ 1 (mod 8)` and every character `χ`, `4 ∣ ∑_{χ(a)=1} F(a)`. The consequence
  `32 ∣ (p-1) A_8(p)` for the octic mean is drawn in the note; `A_8` is not defined in Lean. The note's explicit octic
  formula (Corollary 8.3) also uses a step not formalized: `orbit_odd` with `m = 8` sums over the `j < 8` with
  `χ^j(-1) = -1`, and the note identifies these as `j = 1, 3, 5, 7` under its octic hypotheses.

The orbit part was first prepared as a separate repository, OrbitSums, and merged here before either was archived.

`AlternatingQuadratic/Challenge.lean` restates the definitions and the statements; `AlternatingQuadratic/Solution.lean`
imports the proofs in `AlternatingQuadratic/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only.

Not formalized: Dirichlet's class number formula (`hB(p) = h(-p)` for `p ≡ 3 (mod 4)`) and the conductor formula, which are
quoted in the note and in MeanResidue to interpret `hB` and `G` as class numbers; and the identification of `A(2/p)` with
Jacobi's sum `∑_{0<x<p/2} (x/p)`, which is checked numerically in [`numerics/`](numerics/); that the kernel of a
character of order `m` is the group of `m`-th powers, the existence of `ψ` exactly for `p ≡ 5 (mod 8)` and `ψ² = (·/p)`
(standard facts on the cyclic group); and the class number interpretations `q = h(-4p)/2` and `S(ψ) = -(2+i) B_{1,ψ}`
(quoted).

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

## AI assistance

The Lean code and the numerical scripts were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
