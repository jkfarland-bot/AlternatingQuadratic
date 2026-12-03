module

public import AlternatingQuadratic.Defs

@[expose] public section

/-!
# Definitions

For an odd prime `p`, `M = (p-1)/2`:

* `eps x = (-1)^x` for `x ∈ ZMod p`, with `x` read as its representative in `[0, p)`.
* `oddLift a` is the odd representative of `a ∈ ZMod p` in `[1, 2p)` (for `a ≠ 0`).
* `F a = A(h/p)` with `h = oddLift a`, the alternating quadratic floor sum at the odd lift of `a`.
* For a character `η` of `ZMod p` with values in `ℂ`:
  `H η = ∑_{n=1}^{M} (-1)^n η(n)`, `G η = ∑_{x ∈ ZMod p} (-1)^x η(x)`,
  `S η = ∑_{n=1}^{M} η(n)` (half sum) and `Q η = ∑_{n=1}^{(p-1)/4} η(n)` (quarter sum).
-/

open Finset

namespace OrbitSums

variable (p : ℕ) [Fact p.Prime]

/-- `eps x = (-1)^x`, `x` the representative of `x` in `[0, p)`. -/
def eps (x : ZMod p) : ℤ := (-1 : ℤ) ^ x.val

/-- The odd representative in `[1, 2p)` of a nonzero residue. -/
def oddLift (a : ZMod p) : ℕ := if a.val % 2 = 1 then a.val else a.val + p

/-- `F a = A(h/p)` at the odd lift `h` of `a`. -/
def F (a : ZMod p) : ℤ := AlternatingQuadratic.A (oddLift p a) p

/-- `H η = ∑_{n=1}^{(p-1)/2} (-1)^n η(n)`. -/
noncomputable def H (η : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ n ∈ Icc 1 ((p - 1) / 2), (-1 : ℂ) ^ n * η n

/-- `G η = ∑_{x ∈ ZMod p} (-1)^x η(x)`. -/
noncomputable def G (η : MulChar (ZMod p) ℂ) : ℂ := ∑ x : ZMod p, (eps p x : ℂ) * η x

/-- The half sum `S η = ∑_{n=1}^{(p-1)/2} η(n)`. -/
noncomputable def S (η : MulChar (ZMod p) ℂ) : ℂ := ∑ n ∈ Icc 1 ((p - 1) / 2), η n

/-- The quarter sum `Q η = ∑_{n=1}^{(p-1)/4} η(n)`. -/
noncomputable def Q (η : MulChar (ZMod p) ℂ) : ℂ := ∑ n ∈ Icc 1 ((p - 1) / 4), η n

end OrbitSums
