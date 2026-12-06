module

public import Mathlib

@[expose] public section

/-!
# The alternating quadratic floor sum modulo 4 (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `AlternatingQuadratic/Defs.lean` and
states each result with `sorry`; `AlternatingQuadratic/Solution.lean` proves every statement with the same name and type, using the
development in `AlternatingQuadratic/`. `MeanResidue` (the formalization of the Chamberland-Dilcher note) supplies the mean
quadratic residue `MeanResidue.S`, the root count `MeanResidue.s`, the divisor terms `MeanResidue.G` and the
Bernoulli form `MeanResidue.hB`; their definitions are restated below.
-/

open Finset

/-!
## Definitions of the dependency MeanResidue

Restated verbatim from MeanResidue (`MeanResidue/Defs.lean`, `Count.lean`, `Phi.lean`, `Lambda.lean`, tag `v1.03`), each
in the `open` context of its source file, so that this file imports only Mathlib; Comparator compares them with
MeanResidue's own definitions through the theorems listed in comparator.json whose statements use them.
-/

namespace MeanResidue

/-- The mean quadratic residue `S n = (1/n) ∑_{k<n} Rem(k² ÷ n)`. -/
def S (n : ℕ) : ℚ := (∑ k ∈ range n, ((k ^ 2 % n : ℕ) : ℚ)) / n

/-- `s n = #{k < n : n ∣ k²}`. -/
def s (n : ℕ) : ℕ := #{k ∈ range n | n ∣ k ^ 2}

/-- The Bernoulli form of the weighted class number of `-d`: `hB d = -(1/d) ∑_{a<d} a (a/d)`. -/
def hB (d : ℕ) : ℚ := -(∑ a ∈ range d, (a : ℚ) * jacobiSym a d) / d

section
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- The number of square roots of `a` modulo `n`. -/
noncomputable def cnt (n : ℕ) (a : ℤ) : ℕ := Nat.card {x : ZMod n // x ^ 2 = (a : ZMod n)}

/-- `cnt` as a multiplicative arithmetic function. -/
noncomputable def cntAF (a : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (cnt n a : ℤ), by simp⟩

end

section
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- `phi · b = μ * cnt(·, b)`. -/
noncomputable def phiAF (b : ℤ) : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ) * cntAF b

/-- `phi d b = ∑_{e ∣ d} μ(d/e) cnt(e, b)`. -/
noncomputable def phi (d : ℕ) (b : ℤ) : ℤ := phiAF b d

end

/-- The sawtooth functional `Lam d g = -(1/d) ∑_{0<b<d} g(b) (b - d/2)`. -/
def Lam (d : ℕ) (g : ℤ → ℚ) : ℚ := -(∑ b ∈ Ico 1 d, g b * ((b : ℚ) - d / 2)) / d

/-- The contribution of the divisor `d`: `G d = Lam d (phi d ·)`. -/
noncomputable def G (d : ℕ) : ℚ := Lam d (fun b => (phi d b : ℚ))

end MeanResidue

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

/-!
## Orbit sums (formerly the release `OrbitSums`)

The definitions of `AlternatingQuadratic/OrbitSums/Defs.lean` and the statements proved in `AlternatingQuadratic/OrbitSums/`.
They use the floor sum `AlternatingQuadratic.A` defined above.
-/

open Finset Complex

namespace OrbitSums

section defs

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

end defs

theorem F_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    F p a = ∑ n ∈ Icc 1 ((p - 1) / 2), (-1 : ℤ) ^ n * eps p (a * (n : ZMod p) ^ 2) := by
  sorry

theorem G_eq {p : ℕ} [hp : Fact p.Prime] (η : MulChar (ZMod p) ℂ) (hp2 : p ≠ 2) :
    G p η = 2 * η 2 * S p η - ∑ x : ZMod p, η x := by
  sorry

theorem H_eq {p : ℕ} [hp : Fact p.Prime] (η : MulChar (ZMod p) ℂ) : H p η = 2 * η 2 * Q p η - S p η := by
  sorry

theorem G_even {p : ℕ} [hp : Fact p.Prime] (η : MulChar (ZMod p) ℂ) (hp2 : p ≠ 2) (he : η (-1) = 1) : G p η = 0 := by
  sorry

theorem S_even {p : ℕ} [hp : Fact p.Prime] (η : MulChar (ZMod p) ℂ) (hp2 : p ≠ 2) (he : η (-1) = 1) (h1 : η ≠ 1) :
    S p η = 0 := by
  sorry

theorem fhat_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) :
    ∑ a : ZMod p, (F p a : ℂ) * χ⁻¹ a = H p (χ ^ 2) * G p χ⁻¹ := by
  sorry

theorem orbit_general {p : ℕ} [hp : Fact p.Prime] (χ : MulChar (ZMod p) ℂ) {m : ℕ} (hm : χ ^ m = 1) (f : ZMod p → ℂ) :
    (m : ℂ) * ∑ a ∈ univ.filter (fun a => χ a = 1), f a
      = ∑ j ∈ range m, ∑ a : ZMod p, f a * (χ ^ j)⁻¹ a := by
  sorry

theorem orbit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) {m : ℕ} (hm : χ ^ m = 1) :
    (m : ℂ) * ∑ a ∈ univ.filter (fun a => χ a = 1), (F p a : ℂ)
      = ∑ j ∈ range m, H p (χ ^ (2 * j)) * G p (χ ^ j)⁻¹ := by
  sorry

theorem orbit_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h4 : p % 4 = 1) (χ : MulChar (ZMod p) ℂ) {m : ℕ}
    (hm : χ ^ m = 1) :
    (m : ℂ) * ∑ a ∈ univ.filter (fun a => χ a = 1), (F p a : ℂ)
      = 4 * ∑ j ∈ (range m).filter (fun j => (χ ^ j) (-1) = -1),
          (χ ^ j) 2 * Q p (χ ^ (2 * j)) * S p (χ ^ j)⁻¹ := by
  sorry

theorem quartic_card {p : ℕ} [hp : Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) (h4 : ψ ^ 4 = 1) (h2 : ψ 2 = I) (hp2 : p ≠ 2) :
    4 * #(univ.filter fun a : ZMod p => ψ a = 1) = p - 1 := by
  sorry

theorem quartic {p : ℕ} [hp : Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) (h4 : ψ ^ 4 = 1) (h2 : ψ 2 = I) (hp2 : p ≠ 2) :
    ∑ a ∈ univ.filter (fun a => ψ a = 1), (F p a : ℂ) = 2 * Q p (ψ ^ 2) * ((S p ψ).im : ℂ) := by
  sorry

theorem F_mod_four_one {p : ℕ} [hp : Fact p.Prime] (h1 : p % 8 = 1) {a : ZMod p} (ha : a ≠ 0) : F p a ≡ 0 [ZMOD 4] := by
  sorry

theorem F_mod_four_five {p : ℕ} [hp : Fact p.Prime] (h5 : p % 8 = 5) {a : ZMod p} (ha : a ≠ 0) : F p a ≡ 2 [ZMOD 4] := by
  sorry

theorem orbit_dvd_four {p : ℕ} [hp : Fact p.Prime] (h1 : p % 8 = 1) (χ : MulChar (ZMod p) ℂ) :
    (4 : ℤ) ∣ ∑ a ∈ univ.filter (fun a => χ a = 1), F p a := by
  sorry

theorem quartic_odd {p : ℕ} [hp : Fact p.Prime] (h5 : p % 8 = 5) (ψ : MulChar (ZMod p) ℂ) (h4 : ψ ^ 4 = 1) (h2 : ψ 2 = I) :
    ∃ k : ℤ, Odd k ∧ Q p (ψ ^ 2) * ((S p ψ).im : ℂ) = k := by
  sorry

end OrbitSums
