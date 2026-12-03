module

public import AlternatingQuadratic.Core

public section

/-! # Prime moduli: the exact formula for `L(h/p)`, the congruence modulo `4`, even numerators -/

open Finset

namespace AlternatingQuadratic

lemma six_sum_sq (m : ℕ) : 6 * ∑ n ∈ Icc 1 m, n ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma Icc_sum_eq_range (m : ℕ) (F : ℕ → ℕ) : ∑ n ∈ Icc 1 m, F n = ∑ x ∈ range m, F (x + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma pairing {p : ℕ} (hodd : p % 2 = 1) (h : ℕ) :
    ∑ x ∈ range p, (h * x ^ 2) % p = 2 * ∑ n ∈ Icc 1 ((p - 1) / 2), (h * n ^ 2) % p := by
  set M := (p - 1) / 2 with hM
  have hpM : p = (M + 1) + M := by omega
  set F : ℕ → ℕ := fun x => (h * x ^ 2) % p
  have hF : ∀ x < M, F (M + 1 + x) = F (M - x) := by
    intro x hx
    simp only [F]
    rw [← ZMod.val_natCast, ← ZMod.val_natCast]
    congr 1
    have : ((M + 1 + x : ℕ) : ZMod p) = -((M - x : ℕ) : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by omega⟩
    push_cast at this ⊢; rw [this]; ring
  rw [hpM, sum_range_add, Icc_sum_eq_range, sum_range_succ', two_mul]
  simp only [zero_pow two_ne_zero, mul_zero, Nat.zero_mod, add_zero]
  congr 1
  have h1 : ∑ x ∈ range M, F (M + 1 + x) = ∑ x ∈ range M, F (M - x) :=
    sum_congr rfl fun x hx => hF x (mem_range.1 hx)
  have h2 : ∑ x ∈ range M, F (M - x) = ∑ x ∈ range M, F (x + 1) := by
    rw [← sum_range_reflect (fun x => F (x + 1)) M]
    exact sum_congr rfl fun x hx => by congr 1; have := mem_range.1 hx; omega
  simpa [F] using h1.trans h2

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

lemma sum_val (p : ℕ) [NeZero p] : ∑ z : ZMod p, (z.val : ℤ) * 2 = p * (p - 1) := by
  rw [← sum_mul, sum_zmod]
  have : ∑ k ∈ range p, (((k : ZMod p).val : ℕ) : ℤ) = ∑ k ∈ range p, (k : ℤ) :=
    sum_congr rfl fun k hk => by rw [ZMod.val_cast_of_lt (mem_range.1 hk)]
  rw [this]
  have h2 := sum_range_id_mul_two p
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · simp [h0]
  · have : ((∑ i ∈ range p, i : ℕ) : ℤ) * 2 = ((p * (p - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at this
    simpa using this

lemma quadraticChar_inv_eq {a : ZMod p} (ha : a ≠ 0) : χ a⁻¹ = χ a := by
  have h1 : χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rcases quadraticChar_dichotomy ha with h | h <;> rw [h] at h1 ⊢ <;> linarith

theorem sum_mod_eq (hp2 : p ≠ 2) (h : ℕ) (hh : ¬ p ∣ h) :
    (∑ x ∈ range p, ((h * x ^ 2) % p : ℕ) : ℤ) * 2 = p * (p - 1) + 2 * χ (h : ZMod p) * S p := by
  have hh' : (h : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have e1 : (∑ x ∈ range p, ((h * x ^ 2) % p : ℕ) : ℤ)
      = ∑ z : ZMod p, ((((h : ZMod p) * z ^ 2)).val : ℤ) := by
    rw [sum_zmod (fun z : ZMod p => ((((h : ZMod p) * z ^ 2)).val : ℤ))]
    refine sum_congr rfl fun x _ => ?_
    have : ((h : ZMod p) * (x : ZMod p) ^ 2) = ((h * x ^ 2 : ℕ) : ZMod p) := by push_cast; ring
    rw [this, ZMod.val_natCast]
  rw [e1, sum_sq_fibre hp2 (fun y => ((((h : ZMod p) * y)).val : ℤ))]
  simp only [add_mul, one_mul, sum_add_distrib]
  have e2 : ∑ y : ZMod p, ((((h : ZMod p) * y)).val : ℤ) = ∑ z : ZMod p, (z.val : ℤ) :=
    Fintype.sum_bijective _ (mulLeft_bijective₀ _ hh') _ _ (fun _ => rfl)
  have e3 : ∑ y : ZMod p, χ y * ((((h : ZMod p) * y)).val : ℤ) = χ (h : ZMod p) * S p := by
    unfold S; rw [mul_sum]
    refine Fintype.sum_bijective (fun y => (h : ZMod p) * y) (mulLeft_bijective₀ _ hh') _ _ ?_
    intro y
    have hy : χ y = χ (h : ZMod p) * χ ((h : ZMod p) * y) := by
      rw [map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one hh', one_mul]
    rw [hy]; ring
  rw [e2, e3]
  have := sum_val p
  rw [← sum_mul] at this
  linear_combination this

theorem L_identity (hp2 : p ≠ 2) (h : ℕ) (hh : ¬ p ∣ h) :
  12 * (p : ℤ) * (2 * (L h p : ℤ)) =
    h * p * ((p : ℤ) ^ 2 - 1) - 6 * p * (p - 1) - 12 * χ (h : ZMod p) * S p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  set M := (p - 1) / 2 with hM
  have hpM : p = 2 * M + 1 := by omega
  have hdiv : ∀ n, p * (h * n ^ 2 / p) + (h * n ^ 2) % p = h * n ^ 2 := fun n => Nat.div_add_mod _ _
  have hsum : p * L h p + ∑ n ∈ Icc 1 M, (h * n ^ 2) % p = h * ∑ n ∈ Icc 1 M, n ^ 2 := by
    unfold L; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun n _ => hdiv n
  have h6 := six_sum_sq M
  have hpair := pairing hodd h
  have hmod := sum_mod_eq hp2 h hh
  rw [← hM] at hpair
  have hpairZ : (∑ x ∈ range p, ((h * x ^ 2 % p : ℕ) : ℤ)) = 2 * ∑ n ∈ Icc 1 M, ((h * n ^ 2 % p : ℕ) : ℤ) := by
    exact_mod_cast hpair
  have hsumZ : (p : ℤ) * L h p + (∑ n ∈ Icc 1 M, ((h * n ^ 2) % p : ℕ) : ℤ) = h * ∑ n ∈ Icc 1 M, ((n ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have h6Z : 6 * (∑ n ∈ Icc 1 M, ((n ^ 2 : ℕ) : ℤ)) = M * (M + 1) * (2 * M + 1) := by exact_mod_cast h6
  have hmodZ : ((∑ n ∈ Icc 1 M, ((h * n ^ 2) % p : ℕ) : ℕ) : ℤ) * 4 = p * (p - 1) + 2 * χ (h : ZMod p) * S p := by
    rw [hpairZ] at hmod; push_cast at hmod ⊢; linear_combination hmod
  push_cast at hmodZ hsumZ h6Z ⊢
  have hPM : (p : ℤ) = 2 * M + 1 := by exact_mod_cast hpM
  generalize (p : ℤ) = P at hmodZ hsumZ hPM ⊢
  subst hPM
  linear_combination 24 * hsumZ + 4 * (h : ℤ) * h6Z - 6 * hmodZ

lemma p_dvd_S (hp3 : 3 < p) : (p : ℤ) ∣ S p := by
  have hp2 : p ≠ 2 := by omega
  have hid := L_identity hp2 1 (fun h => by have := Nat.le_of_dvd one_pos h; omega)
  have h12 : (p : ℤ) ∣ 12 * S p := by
    have : 12 * S p = 1 * p * ((p : ℤ) ^ 2 - 1) - 6 * p * (p - 1) - 12 * (p : ℤ) * (2 * (L 1 p : ℤ)) := by
      rw [hid]; simp
    rw [this]
    exact ⟨((p : ℤ) ^ 2 - 1) - 6 * (p - 1) - 12 * (2 * (L 1 p : ℤ)), by ring⟩
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h12 with h | h
  · exfalso
    have : p ∣ 12 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by norm_num) this
    interval_cases p <;> first | omega | exact absurd hp.out (by norm_num)
  · exact h

lemma S_eq (hp3 : 3 < p) : S p = -(p * hB p) := by
  unfold hB; rw [mul_neg, neg_neg, Int.mul_ediv_cancel' (p_dvd_S hp3)]

lemma sq_mod_24 (hp3 : 3 < p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 (Nat.dvd_of_mod_eq_zero h); omega
  rw [Nat.pow_mod]
  have : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : p % 24 <;> omega

/-- `D = (p² - 1)/24`. -/
lemma D_eq (hp3 : 3 < p) : ((p : ℤ) ^ 2 - 1) = 24 * ((p ^ 2 - 1) / 24 : ℕ) := by
  have h := sq_mod_24 hp3
  have hge : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have : p ^ 2 - 1 = 24 * ((p ^ 2 - 1) / 24) := by omega
  have hc : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by push_cast [Nat.cast_sub hge]; ring
  rw [← hc]; exact_mod_cast this

lemma S_eq_zero (h1 : p % 4 = 1) : S p = 0 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg1 : χ (-1) = 1 := by
    rw [quadraticChar_neg_one hc, ZMod.card]; exact ZMod.χ₄_nat_one_mod_four h1
  have hsum0 : ∑ z : ZMod p, χ z = 0 := quadraticChar_sum_zero hc
  have hre : S p = ∑ w : ZMod p, χ w * ((p : ℤ) - w.val) := by
    unfold S
    refine Fintype.sum_bijective (fun z => -z) neg_bijective _ _ ?_
    intro z
    have hχ : χ (-z) = χ z := by rw [show -z = (-1) * z by ring, map_mul, hneg1, one_mul]
    rw [hχ]
    by_cases hz : z = 0
    · simp [hz]
    · have : NeZero z := ⟨hz⟩
      rw [ZMod.val_neg_of_ne_zero z]
      push_cast [Nat.cast_sub (ZMod.val_lt z).le]
      ring
  have h2 : ∑ w : ZMod p, χ w * ((p : ℤ) - w.val) = (p : ℤ) * ∑ w : ZMod p, χ w - S p := by
    unfold S; rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [hsum0, mul_zero, zero_sub] at h2
  linarith

/-- **Main theorem.** For a prime `p > 3` and `p ∤ h`,
`A(h/p) ≡ (p - 1) - 2h(p² - 1)/24 - (h/p) hB(p) (mod 4)`. -/
theorem A_prime_modEq (hp3 : 3 < p) (h : ℕ) (hh : ¬ p ∣ h) :
    A h p ≡ ((p : ℤ) - 1) - 2 * h * ((p ^ 2 - 1) / 24 : ℕ) - χ (h : ZMod p) * hB p [ZMOD 4] := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  have hid := L_identity hp2 h hh
  rw [S_eq hp3, D_eq hp3] at hid
  set D : ℕ := (p ^ 2 - 1) / 24
  have hne : (6 * (p : ℤ)) ≠ 0 := by have := hp.out.pos; positivity
  have h4L : 4 * (L h p : ℤ) = 4 * h * D - ((p : ℤ) - 1) + 2 * χ (h : ZMod p) * hB p := by
    refine mul_left_cancel₀ hne ?_
    linear_combination hid
  have hM : (((p - 1) / 2 : ℕ) : ℤ) * 2 + 1 = (p : ℤ) := by
    have : (p - 1) / 2 * 2 + 1 = p := by omega
    exact_mod_cast this
  have h2L : 2 * (L h p : ℤ) = 2 * h * D - (((p - 1) / 2 : ℕ) : ℤ) + χ (h : ZMod p) * hB p := by
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    linear_combination h4L + hM
  refine (A_modEq h p).trans (Int.modEq_of_dvd ⟨0, ?_⟩)
  linear_combination h2L - hM

lemma A_one_modEq (hp3 : 3 < p) :
    A 1 p ≡ ((p : ℤ) - 1) - 2 * ((p ^ 2 - 1) / 24 : ℕ) - hB p [ZMOD 4] := by
  have := A_prime_modEq hp3 1 (fun h => by have := Nat.le_of_dvd one_pos h; omega)
  simpa using this

/-- For a prime `p ≡ 1 (mod 4)`, `A(p) ≡ (p - 1)/2 (mod 4)`. -/
theorem A_one_mod_four (hp3 : 3 < p) (h1 : p % 4 = 1) : A 1 p ≡ (((p - 1) / 2 : ℕ) : ℤ) [ZMOD 4] := by
  have hm := A_one_modEq hp3
  have hB0 : hB p = 0 := by unfold hB; rw [S_eq_zero h1]; simp
  have hD := D_eq hp3
  set D : ℕ := (p ^ 2 - 1) / 24
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  have hM : ((p - 1) / 2 : ℕ) = 2 * k := by omega
  have hpZ : (p : ℤ) = 4 * k + 1 := by exact_mod_cast hk
  rw [hB0, hpZ] at hm; rw [hpZ] at hD; rw [hM]
  have h3 : (3 : ℤ) * D = 2 * ((k : ℤ) ^ 2) + k := by nlinarith [hD]
  generalize (k : ℤ) ^ 2 = K at h3
  unfold Int.ModEq at hm ⊢; push_cast at hm ⊢; omega

/-- For a prime `p ≡ 3 (mod 4)`, `p > 3`: `hB(p)` is odd and `A(p) ≡ hB(p) - (p + 1)/2 (mod 4)`. -/
theorem A_three_mod_four (hp3 : 3 < p) (h3 : p % 4 = 3) :
    Odd (hB p) ∧ A 1 p ≡ hB p - (((p + 1) / 2 : ℕ) : ℤ) [ZMOD 4] := by
  have hm := A_one_modEq hp3
  have hpar := A_modEq 1 p
  have hD := D_eq hp3
  set D : ℕ := (p ^ 2 - 1) / 24
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have hM : ((p - 1) / 2 : ℕ) = 2 * k + 1 := by omega
  have hM' : ((p + 1) / 2 : ℕ) = 2 * k + 2 := by omega
  have hpZ : (p : ℤ) = 4 * k + 3 := by exact_mod_cast hk
  rw [hpZ] at hm hD; rw [hM] at hpar; rw [hM']
  have h3' : (3 : ℤ) * D = 2 * ((k : ℤ) ^ 2) + 3 * k + 1 := by nlinarith [hD]
  generalize (k : ℤ) ^ 2 = K at h3'
  unfold Int.ModEq at hm hpar ⊢; push_cast at hm hpar ⊢
  refine ⟨?_, by omega⟩
  rw [Int.odd_iff]; omega

lemma two_L_exact (hp3 : 3 < p) (h : ℕ) (hh : ¬ p ∣ h) :
    2 * (L h p : ℤ) = 2 * h * ((p ^ 2 - 1) / 24 : ℕ) - (((p - 1) / 2 : ℕ) : ℤ) + χ (h : ZMod p) * hB p := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  have hid := L_identity hp2 h hh
  rw [S_eq hp3, D_eq hp3] at hid
  have hne : (6 * (p : ℤ)) ≠ 0 := by have := hp.out.pos; positivity
  have h4L : 4 * (L h p : ℤ) = 4 * h * ((p ^ 2 - 1) / 24 : ℕ) - ((p : ℤ) - 1) + 2 * χ (h : ZMod p) * hB p := by
    refine mul_left_cancel₀ hne ?_
    linear_combination hid
  have hM : (((p - 1) / 2 : ℕ) : ℤ) * 2 + 1 = (p : ℤ) := by
    have : (p - 1) / 2 * 2 + 1 = p := by omega
    exact_mod_cast this
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  linear_combination h4L + hM

lemma neg_one_pow_two_div (y p : ℕ) (hp : 0 < p) :
    (-1 : ℤ) ^ (2 * y / p) = 1 - 2 * ((2 * y / p : ℕ) - 2 * (y / p : ℕ) : ℤ) := by
  have h1 : 2 * y / p = 2 * (y / p) + 2 * (y % p) / p := by
    conv_lhs => rw [← Nat.div_add_mod y p]
    rw [mul_add, ← mul_assoc, mul_comm 2 p, mul_assoc, Nat.mul_add_div hp]
  have h2 : 2 * (y % p) / p < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]; have := Nat.mod_lt y hp; omega
  rw [h1]
  interval_cases h3 : 2 * (y % p) / p <;> simp [pow_add, pow_mul]

/-- **Even numerators.** For a prime `p > 3` and `p ∤ a`, `A(2a/p) = (a/p)(2 - (2/p)) hB(p)`. -/
theorem A_even (hp3 : 3 < p) (a : ℕ) (ha : ¬ p ∣ a) :
    A (2 * a) p = χ (a : ZMod p) * (2 - χ 2) * hB p := by
  have h2a : ¬ p ∣ 2 * a := by
    intro h; rcases (Nat.Prime.dvd_mul hp.out).1 h with h | h
    · have := Nat.le_of_dvd two_pos h; omega
    · exact ha h
  have hA : A (2 * a) p = (((p - 1) / 2 : ℕ) : ℤ) - 2 * ((L (2 * a) p : ℤ) - 2 * (L a p : ℤ)) := by
    have hterm : ∀ n, (-1 : ℤ) ^ (2 * a * n ^ 2 / p) =
        1 - 2 * (((2 * a * n ^ 2 / p : ℕ) : ℤ) - 2 * ((a * n ^ 2 / p : ℕ) : ℤ)) := by
      intro n; rw [show 2 * a * n ^ 2 = 2 * (a * n ^ 2) by ring]
      exact neg_one_pow_two_div _ _ hp.out.pos
    unfold A L
    rw [sum_congr rfl fun n _ => hterm n]
    simp only [Nat.cast_sum, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  rw [hA]
  have e1 := two_L_exact hp3 (2 * a) h2a
  have e2 := two_L_exact hp3 a ha
  simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul] at e1
  linear_combination -e1 + 2 * e2

end AlternatingQuadratic
