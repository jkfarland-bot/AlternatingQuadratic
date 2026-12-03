module

public import Mathlib
public import MeanResidue

@[expose] public section

/-!
# The alternating quadratic floor sum modulo 4 (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `AlternatingQuadratic/Defs.lean` and
states each result with `sorry`; `Solution.lean` proves every statement with the same name and type, using the
development in `AlternatingQuadratic/`. `MeanResidue` (the formalization of the Chamberland-Dilcher note) supplies the mean
quadratic residue `MeanResidue.S`, the root count `MeanResidue.s`, the divisor terms `MeanResidue.G` and the
Bernoulli form `MeanResidue.hB`.
-/

open Finset

namespace AlternatingQuadratic


/-- `A(h/N) = ∑_{n=1}^{(N-1)/2} (-1)^⌊hn²/N⌋`. -/
def A (h N : ℕ) : ℤ := ∑ n ∈ Icc 1 ((N - 1) / 2), (-1 : ℤ) ^ (h * n ^ 2 / N)

/-- `L(h/N) = ∑_{n=1}^{(N-1)/2} ⌊hn²/N⌋`. -/
def L (h N : ℕ) : ℕ := ∑ n ∈ Icc 1 ((N - 1) / 2), h * n ^ 2 / N

/-- `S(p) = ∑_{z ∈ ZMod p} χ(z) z`, i.e. `∑_{0 ≤ a < p} a (a/p)`. -/
noncomputable def S (p : ℕ) [Fact p.Prime] : ℤ := ∑ z : ZMod p, quadraticChar (ZMod p) z * (z.val : ℤ)

/-- The Bernoulli form of the class number: `hB(p) = -(1/p) ∑_{a<p} a (a/p)`. -/
noncomputable def hB (p : ℕ) [Fact p.Prime] : ℤ := -(S p / p)


theorem A_modEq (h N : ℕ) : A h N ≡ ((N - 1) / 2 : ℕ) - 2 * (L h N : ℤ) [ZMOD 4] := by
  sorry

theorem L_identity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h : ℕ) (hh : ¬ p ∣ h) :
    12 * (p : ℤ) * (2 * (L h p : ℤ)) =
      h * p * ((p : ℤ) ^ 2 - 1) - 6 * p * (p - 1) - 12 * quadraticChar (ZMod p) (h : ZMod p) * S p := by
  sorry

theorem p_dvd_S {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (p : ℤ) ∣ S p := by
  sorry

theorem S_eq_zero {p : ℕ} [Fact p.Prime] (h1 : p % 4 = 1) : S p = 0 := by
  sorry

theorem two_L_exact {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h : ℕ) (hh : ¬ p ∣ h) :
    2 * (L h p : ℤ) = 2 * h * ((p ^ 2 - 1) / 24 : ℕ) - (((p - 1) / 2 : ℕ) : ℤ)
      + quadraticChar (ZMod p) (h : ZMod p) * hB p := by
  sorry

theorem A_prime_modEq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h : ℕ) (hh : ¬ p ∣ h) :
    A h p ≡ ((p : ℤ) - 1) - 2 * h * ((p ^ 2 - 1) / 24 : ℕ) - quadraticChar (ZMod p) (h : ZMod p) * hB p
      [ZMOD 4] := by
  sorry

theorem A_one_mod_four {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h1 : p % 4 = 1) :
    A 1 p ≡ (((p - 1) / 2 : ℕ) : ℤ) [ZMOD 4] := by
  sorry

theorem A_three_mod_four {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Odd (hB p) ∧ A 1 p ≡ hB p - (((p + 1) / 2 : ℕ) : ℤ) [ZMOD 4] := by
  sorry

theorem A_even {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (a : ℕ) (ha : ¬ p ∣ a) :
    A (2 * a) p = quadraticChar (ZMod p) (a : ZMod p) * (2 - quadraticChar (ZMod p) 2) * hB p := by
  sorry

theorem L_one_eq (N : ℕ) (hN : N % 2 = 1) :
    24 * (L 1 N : ℚ) = (N : ℚ) ^ 2 - 1 - 12 * MeanResidue.S N := by
  sorry

theorem A_odd_modEq (N : ℕ) (hN : N % 2 = 1) :
    ∃ m : ℤ, (A 1 N : ℚ) = (((N - 1) / 2 : ℕ) : ℚ)
      - (((N : ℚ) ^ 2 - 1) / 12 - ((N : ℚ) - MeanResidue.s N) / 2 + ∑ d ∈ N.divisors, MeanResidue.G d)
      + 4 * m := by
  sorry

theorem hB_eq_meanResidue {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (hB p : ℚ) = MeanResidue.hB p := by
  sorry

end AlternatingQuadratic
