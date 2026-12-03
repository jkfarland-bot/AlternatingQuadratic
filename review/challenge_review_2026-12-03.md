_Independent review by Claude Sonnet (Anthropic), 3 December 2026, of Challenge.lean against the companion note. Written before the changes it prompted; the review notes in formalization.yaml say what was changed in response._

# Review of AlternatingQuadratic: Challenge.lean versus alternating_quadratic.tex and formalization.yaml

Scope: statements only. I read Challenge.lean, paper/alternating_quadratic.tex and formalization.yaml in full. As a sanity check on the definitions, I also evaluated the Challenge definitions literally in Python. This includes MeanResidue's `G`, `phi`, `cnt` and `Lam`, restated verbatim in Challenge.lean. I checked the following. (a) For all odd N < 200, `24 L(1/N) = N^2-1-12 S_N` and bracket = `2 L(1/N)`, where bracket = `(N^2-1)/12 - (N-s(N))/2 + sum_{d|N} G(d)`. (b) For all primes 5 <= p < 300 and all h in [1,3p) with p not dividing h: the `two_L_exact` and `A_prime_modEq` formulas, `A_even`, `A_one_mod_four`, `A_three_mod_four`, the equality `hB = -S/p` and `F mod 4` for p = 1, 5 (mod 8). (c) The quartic orbit identity and kernel count for p = 13, 29, 37, 53. No mismatches. This is evidence about the statements, not a proof.

## Table

| note result | Challenge theorem(s) | verdict | comment |
|---|---|---|---|
| Lemma 2.1 | `A_modEq` | MATCH WITH A HARMLESS DIFFERENCE | Lean quantifies over all `N : ℕ`, not just odd N, which is stronger and true (each `(-1)^f ≡ 1-2f` mod 4). `h` is `ℕ`; the note says "all h" (integer), but its proof assumes `f >= 0`, so nonnegative h is the intended range. `((N-1)/2 : ℕ)` is cast to ℤ at the leaf, so there is no truncation issue. |
| Theorem 2.2 | `L_identity` | MATCH | `12*p*(2*L) = h p (p^2-1) - 6p(p-1) - 12 chi(h) S p` is the note's `24pL = ...`. `hp2 : p ≠ 2` is "p odd prime". Casts are in ℤ. `chi(h)` is `quadraticChar (ZMod p) (h : ZMod p)`. |
| Cor 2.3, `p ∣ S(p)` | `p_dvd_S` (3 < p) | MATCH | |
| Cor 2.3, `S(p)=0` for p ≡ 1 (4) | `S_eq_zero` (`p % 4 = 1`) | MATCH | p ≡ 1 (4) with p prime forces p >= 5. |
| Cor 2.3, `24 ∣ p^2-1` | none | not a Challenge theorem, not in yaml | The yaml does not list it. It is implicit in the exactness of the ℕ division `(p^2-1)/24` in `two_L_exact`. Not an overstatement. |
| Theorem 3.1, exact formula | `two_L_exact` | MATCH | `2*h*((p^2-1)/24 : ℕ) = h(p^2-1)/12` because 24 ∣ p^2-1 for p > 3 (checked numerically as well). `M` is `((p-1)/2 : ℕ)`. Sign of `chi(h) hB` matches. |
| Theorem 3.1, congruence | `A_prime_modEq` | MATCH | `(p-1) - 2h((p^2-1)/24) - chi(h) hB` mod 4 equals the note's `(p-1) - h(p^2-1)/12 - chi(h) hB`. |
| Cor 3.2(1) | `A_one_mod_four` | MATCH WITH A GAP | The congruence matches. The clause "In particular A(p) ≠ 0 for p ≡ 5 (8)" has no separate Lean theorem. It is an immediate corollary (A ≡ 2 mod 4) but is not stated. |
| Cor 3.2(2) | `A_three_mod_four` | MATCH | `Odd (hB p) ∧ A 1 p ≡ hB p - ((p+1)/2 : ℕ)`. |
| Theorem 3.3 | `A_even` | MATCH WITH A GAP | The main identity matches. `a : ℕ` (note: an integer) is harmless. "In particular A(2a/p)=0 for p ≡ 1 (4)" is not a separate theorem; it follows from `S_eq_zero` and `hB = -S/p`. |
| Theorem 4.1, lattice count | `L_one_eq` | MATCH | `MeanResidue.S N` is `(∑_{k<N} (k^2 % N))/N`, the note's `S_N`. N odd, N >= 1. Cast to ℚ is correct. |
| Theorem 4.1, congruence | `A_odd_modEq` | MATCH WITH A HARMLESS DIFFERENCE (disclosed) | The existential `∃ m:ℤ, A = (N-1)/2 - bracket + 4m` in ℚ is the congruence modulo 4, and it forces the bracket to be an integer. It does not literally assert "bracket = 2L(1/N)"; that follows from `L_one_eq` plus MeanResidue's main theorem, which is not restated here. `G` is MeanResidue's root-count `G` (`Lam d (phi d ·)`), not `h^*(-d)`. The identification with class numbers is the quoted part, correctly listed as not formalized. I verified numerically that bracket = 2L with this `G`. |
| "hB in Jacobi-symbol form" (Section 9) | `hB_eq_meanResidue` | MATCH | `(hB p : ℚ) = MeanResidue.hB p` for p > 3. Jacobi symbol at a prime equals Legendre, with value 0 at 0. The ℤ division in `hB p` is exact for p > 3 by `p_dvd_S`. |
| Lemma 5.1 | `F_eq` | MATCH WITH A HARMLESS DIFFERENCE | Lean states it for all `a : ZMod p` (including 0), not only units. This is stronger and true (both sides equal `∑(-1)^n` at a = 0). `hp2` is the standing "p odd". |
| Prop 5.2(1), G | `G_eq` | MATCH | `G η = 2 η(2) S η - ∑ η x`. |
| Prop 5.2(1), H | `H_eq` | MATCH | No `p ≠ 2` hypothesis, but the statement is still true at p = 2 (all sums empty). |
| Prop 5.2(2), G | `G_even` | MATCH | `η(-1)=1` means η even. |
| Prop 5.2(2), S | `S_even` | MATCH | `η(-1)=1`, `η ≠ 1`. |
| Theorem 5.3 | `fhat_eq` | MATCH | The sum runs over all of `ZMod p`. The a = 0 term vanishes because `χ⁻¹ 0 = 0` (also for trivial χ), as the note says. `χ⁻¹` is the conjugate on units. |
| Theorem 6.1, general f | `orbit_general` | MATCH | `m * ∑_{χ a = 1} f a = ∑_{j<m} ∑_a f a (χ^j)⁻¹ a`. The filter `χ a = 1` excludes a = 0 since `χ 0 = 0`. |
| Theorem 6.1, F | `orbit` | MATCH | `H(χ^{2j}) G((χ^j)⁻¹)`. |
| Theorem 6.2 | `orbit_odd` | MATCH | The note's `j<m, χ^j(-1)=-1` is the Lean filter `(χ^j)(-1) = -1`. Hypotheses `p % 4 = 1` and `hp2`. `Q p (χ^(2j))`, `S p (χ^j)⁻¹` match. |
| Theorem 7.1, kernel count | `quartic_card` | MATCH | `4 * #ker = p - 1` in ℕ, equivalent to `(p-1)/4` elements. Hypotheses `ψ^4=1`, `ψ 2 = I`. |
| Theorem 7.1, quartic orbit | `quartic` | MATCH | `∑_{ψ a=1} F = 2 Q(ψ^2) (Im S ψ)`. Verified numerically for p = 13, 29, 37, 53. The "so A_4(p) = 8/(p-1) ..." form is not stated; it is the quotient of the two formalized facts. Not claimed in the yaml. |
| Theorem 8.1 (p ≡ 1 mod 8) | `F_mod_four_one` | MATCH | `a ≠ 0`, `F p a ≡ 0 [ZMOD 4]`. |
| Theorem 8.1 (p ≡ 5 mod 8) | `F_mod_four_five` | MATCH | `≡ 2 [ZMOD 4]`. |
| Cor 8.2 | `quartic_odd` | MATCH | `∃ k:ℤ, Odd k ∧ Q(ψ^2) * Im S ψ = k`. The "in particular" non-vanishing claims are not stated; they are trivial consequences. |
| Cor 8.3, divisibility | `orbit_dvd_four` | MATCH | `4 ∣ ∑_{χ a=1} F` for p ≡ 1 (8), any character. The filter excludes a = 0, so the possibly non-divisible `F 0` is not included. |
| Cor 8.3, octic formula and `32 ∣ (p-1)A_8` | `orbit_odd` (m = 8) only | PARTIAL, disclosed | The formula needs "order 8, p ≡ 9 mod 16 implies χ odd and odd j are exactly {1,3,5,7}". That is not formalized, and `A_8(p)` is not defined in Lean. The note (Section 9) and the yaml say only that the divisibility and the m = 8 case of `orbit_odd` are formalized. This is accurate. |

## Challenge theorems with no note counterpart

None. Every Challenge theorem appears in the Section 9 table and in the yaml alignment list.

## Yaml results without a Challenge theorem

None. All 27 alignment entries have a Challenge theorem of that name.

## Overstatements

1. The note's abstract ends with "All results are formalized in Lean 4 with Mathlib". This is contradicted by the note's own Section 9 and the yaml's "Not formalized" lists. Those are: Dirichlet and conductor formulas, `A(2/p)` = Jacobi's sum, kernel = group of powers, existence of ψ and `ψ^2 = (./p)`, Remark 7.2, and the A_4/A_8 mean forms. The yaml itself is accurate. I recommend rewording the abstract to "The main results are formalized".
2. The yaml says Corollary 3.2 and Theorem 3.3 are formalized, but the clauses "A(p) ≠ 0 for p ≡ 5 (8)" and "A(2a/p) = 0 for p ≡ 1 (4)" have no stated theorem. This is minor; both follow in one line from the stated theorems.
3. The yaml `scope` and `note` list "Theorem 4.1" as formalized with `G` the weighted class number. The Lean `G` is the root-count form. The yaml's `fidelity` entry does say "G(d) taken from MeanResidue" and lists the Dirichlet and conductor formulas as quoted. The class-number reading of Theorem 4.1 is therefore only as formalized as MeanResidue's identification, which is stated.

## Definitions checked

- `A h N = ∑_{n ∈ Icc 1 ((N-1)/2)} (-1)^(h n^2 / N)`: MATCH (ℕ floor division, M = (N-1)/2 for odd N).
- `L h N = ∑ h n^2 / N` over the same range, in ℕ: MATCH.
- `neZero_of_fact_prime`: harmless infrastructure.
- `S p = ∑_{z : ZMod p} quadraticChar z * z.val` (ℤ): MATCH with `∑_{a=0}^{p-1} a (a/p)`. The value at 0 is 0.
- `hB p = -(S p / p)` (ℤ division): MATCH for p > 3 (exact division, by `p_dvd_S`). The theorems that use it all require p > 3.
- `eps x = (-1)^x.val`: MATCH with `ε(x) = (-1)^{<x>}`.
- `oddLift a = if a.val % 2 = 1 then a.val else a.val + p`: MATCH for a ≠ 0, p odd (gives the odd integer in [1,2p) congruent to a). For a = 0 it gives p, which is also odd and in range.
- `F a = A (oddLift a) p`: MATCH.
- `H η`, `G η`, `S η`, `Q η` (sum bounds `(p-1)/2` and `(p-1)/4`, signs `(-1)^n`, `eps`): MATCH.
- MeanResidue restatements (`S`, `s`, `hB`, `cnt`, `phi`, `Lam`, `G`): I judged only their meaning. `S`, `s` and `hB` match the note. `G` is the root-count divisor term; numerically bracket = 2L(1/N) holds for odd N < 200, so it satisfies the identity the note quotes. Comparator checks these against the source.
- Characters are `MulChar (ZMod p) ℂ`. Inverse is the conjugate on units, and every character vanishes at 0. The kernel is `{a | χ a = 1}`, which excludes 0, matching the note's kernel in `(Z/p)^×`.

## Discrepancies found: 0

Notes (non-blocking): the abstract's "All results are formalized" should be softened; the three small unstated "in particular" clauses above; the bracket = `2L(1/N)` statement in Theorem 4.1 is carried only implicitly by the existential, plus MeanResidue.

SIGN-OFF: APPROVED WITH NOTES
The 27 listed statements match the note with no real discrepancy; the notes concern an over-broad abstract sentence and a few unstated trivial "in particular" clauses.
