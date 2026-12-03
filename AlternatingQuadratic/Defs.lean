module

public import Mathlib

@[expose] public section

/-!
# Definitions

* `A h N = ∑_{n=1}^{(N-1)/2} (-1)^⌊hn²/N⌋`, the alternating quadratic floor sum; `A 1 N` is `A(N)`.
* `L h N = ∑_{n=1}^{(N-1)/2} ⌊hn²/N⌋`, the lattice count under the parabola.
* `S p = ∑_{z ∈ ZMod p} (z/p) z`, that is `∑_{0 ≤ a < p} a (a/p)`, for a prime `p`.
* `hB p = -S(p)/p`, the Bernoulli form of the class number `h(-p)` (Dirichlet's class number formula, quoted, not
  formalized, says `hB p = h(-p)` for primes `p ≡ 3 (mod 4)`, `p > 3`).
-/

open Finset

namespace AlternatingQuadratic

/-- `A(h/N) = ∑_{n=1}^{(N-1)/2} (-1)^⌊hn²/N⌋`. -/
def A (h N : ℕ) : ℤ := ∑ n ∈ Icc 1 ((N - 1) / 2), (-1 : ℤ) ^ (h * n ^ 2 / N)

/-- `L(h/N) = ∑_{n=1}^{(N-1)/2} ⌊hn²/N⌋`. -/
def L (h N : ℕ) : ℕ := ∑ n ∈ Icc 1 ((N - 1) / 2), h * n ^ 2 / N

/-- `NeZero p` from `Fact p.Prime`, named so that every definition summing over `ZMod p` uses this one constant
(see the Palomar template notes, rule 4). -/
instance neZero_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- `S(p) = ∑_{z ∈ ZMod p} χ(z) z`, i.e. `∑_{0 ≤ a < p} a (a/p)`. -/
noncomputable def S (p : ℕ) [Fact p.Prime] : ℤ := ∑ z : ZMod p, quadraticChar (ZMod p) z * (z.val : ℤ)

/-- The Bernoulli form of the class number: `hB(p) = -(1/p) ∑_{a<p} a (a/p)`. -/
noncomputable def hB (p : ℕ) [Fact p.Prime] : ℤ := -(S p / p)

end AlternatingQuadratic
