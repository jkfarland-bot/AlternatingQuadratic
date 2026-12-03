module

public import AlternatingQuadratic.Prime
public import MeanResidue

public section

/-! # Every odd `N`, through the mean quadratic residue (MeanResidue) -/

open Finset

namespace AlternatingQuadratic

/-- For odd `N`, `24 L(1/N) = N² - 1 - 12 S_N`, where `S_N` is the mean quadratic residue. -/
theorem L_one_eq (N : ℕ) (hN : N % 2 = 1) :
    24 * (L 1 N : ℚ) = (N : ℚ) ^ 2 - 1 - 12 * MeanResidue.S N := by
  set M := (N - 1) / 2 with hM
  have hNM : N = 2 * M + 1 := by omega
  have hdiv : ∀ n, N * (1 * n ^ 2 / N) + (1 * n ^ 2) % N = 1 * n ^ 2 := fun n => Nat.div_add_mod _ _
  have hsum : N * L 1 N + ∑ n ∈ Icc 1 M, (1 * n ^ 2) % N = 1 * ∑ n ∈ Icc 1 M, n ^ 2 := by
    unfold L; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun n _ => hdiv n
  have h6 := six_sum_sq M
  have hpair := pairing hN 1
  rw [← hM] at hpair
  have hpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hS : MeanResidue.S N * N = 2 * (∑ n ∈ Icc 1 M, ((1 * n ^ 2 % N : ℕ) : ℚ)) := by
    unfold MeanResidue.S
    rw [div_mul_cancel₀ _ hpos.ne']
    have : (∑ k ∈ range N, ((k ^ 2 % N : ℕ) : ℚ)) = ((∑ k ∈ range N, (1 * k ^ 2 % N) : ℕ) : ℚ) := by
      push_cast; simp
    rw [this, hpair]; push_cast; ring
  have hsumQ : (N : ℚ) * L 1 N + (∑ n ∈ Icc 1 M, ((1 * n ^ 2 % N : ℕ) : ℚ)) = ∑ n ∈ Icc 1 M, ((n ^ 2 : ℕ) : ℚ) := by
    have := hsum; simp only [one_mul] at this ⊢; exact_mod_cast this
  have h6Q : 6 * (∑ n ∈ Icc 1 M, ((n ^ 2 : ℕ) : ℚ)) = M * (M + 1) * (2 * M + 1) := by exact_mod_cast h6
  have hNQ : (N : ℚ) = 2 * M + 1 := by exact_mod_cast hNM
  refine mul_left_cancel₀ hpos.ne' ?_
  rw [hNQ] at hS hsumQ ⊢
  linear_combination 24 * hsumQ + 4 * h6Q + 12 * hS

/-- **Every odd `N`.** `A(N) ≡ (N - 1)/2 - ((N² - 1)/12 - (N - s(N))/2 + ∑_{d ∣ N} G(d)) (mod 4)`, where `s(N)`
is the number of square roots of `0` modulo `N` and `G(d)` is MeanResidue's divisor term, the weighted class
number `h*(-d)` for `d ≡ 0, 3 (mod 4)` and `0` otherwise. -/
theorem A_odd_modEq (N : ℕ) (hN : N % 2 = 1) :
    ∃ m : ℤ, (A 1 N : ℚ) = (((N - 1) / 2 : ℕ) : ℚ)
      - (((N : ℚ) ^ 2 - 1) / 12 - ((N : ℚ) - MeanResidue.s N) / 2 + ∑ d ∈ N.divisors, MeanResidue.G d)
      + 4 * m := by
  obtain ⟨m, hm⟩ := (A_modEq 1 N).symm.dvd
  refine ⟨m, ?_⟩
  have hL := L_one_eq N hN
  have hD := MeanResidue.defect_eq_sum_G (show 0 < N by omega)
  unfold MeanResidue.defect at hD
  have hmQ : ((A 1 N : ℤ) : ℚ) - (((N - 1) / 2 : ℕ) : ℚ) + 2 * ((L 1 N : ℕ) : ℚ) = 4 * m := by
    have := congrArg (Int.cast : ℤ → ℚ) hm
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at this
    linarith
  rw [← hD]
  linear_combination hmQ - hL / 12
/-- `hB(p) = -S(p)/p` agrees with MeanResidue's Bernoulli form `-(1/p) ∑_{a<p} a (a/p)`. -/
theorem hB_eq_meanResidue {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (hB p : ℚ) = MeanResidue.hB p := by
  have hS : (S p : ℚ) = ∑ a ∈ range p, (a : ℚ) * jacobiSym a p := by
    unfold S
    rw [sum_zmod]
    push_cast
    refine sum_congr rfl fun a ha => ?_
    rw [ZMod.val_cast_of_lt (mem_range.1 ha), mul_comm]
    congr 1
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    unfold legendreSym; push_cast; rfl
  unfold MeanResidue.hB hB
  have hdvd := p_dvd_S hp3
  rw [Int.cast_neg, Int.cast_div hdvd (by exact_mod_cast (Fact.out : p.Prime).ne_zero), hS]
  push_cast; ring

end AlternatingQuadratic
