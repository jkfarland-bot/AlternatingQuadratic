module

public import AlternatingQuadratic.OrbitSums.Orbit
public import AlternatingQuadratic.Prime

public section

/-! # The quartic orbit, and `F` modulo `4` -/

open Finset Complex

namespace OrbitSums

variable {p : ℕ} [hp : Fact p.Prime]

lemma I_ne_one' : I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this

lemma ne_one_of_apply_two (hp2 : p ≠ 2) {η : MulChar (ZMod p) ℂ} (h : η 2 ≠ 1) : η ≠ 1 := by
  rintro rfl
  exact h (MulChar.one_apply (isUnit_iff_ne_zero.2 (two_ne_zero' hp2)))

section quartic

variable (ψ : MulChar (ZMod p) ℂ) (h4 : ψ ^ 4 = 1) (h2 : ψ 2 = I)
include h4 h2

omit h4 in
lemma inv_pow_ne_one (hp2 : p ≠ 2) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3) : (ψ ^ j)⁻¹ ≠ 1 := by
  apply ne_one_of_apply_two hp2
  rw [MulChar.inv_apply_eq_inv', MulChar.pow_apply' _ (by omega), h2]
  rcases hj with rfl | rfl | rfl
  · rw [pow_one, inv_I]; intro h; have := congrArg Complex.im h; simp at this
  · rw [I_sq]; norm_num
  · rw [I_pow_three, inv_neg, inv_I, neg_neg]; exact I_ne_one'

/-- The kernel of a quartic character with `ψ(2) = i` has `(p-1)/4` elements. -/
theorem quartic_card (hp2 : p ≠ 2) : 4 * #(univ.filter fun a : ZMod p => ψ a = 1) = p - 1 := by
  have h := orbit_general ψ h4 (fun _ => (1 : ℂ))
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
    MulChar.sum_eq_zero_of_ne_one (inv_pow_ne_one ψ h2 hp2 (Or.inl rfl)),
    MulChar.sum_eq_zero_of_ne_one (inv_pow_ne_one ψ h2 hp2 (Or.inr (Or.inl rfl))),
    MulChar.sum_eq_zero_of_ne_one (inv_pow_ne_one ψ h2 hp2 (Or.inr (Or.inr rfl))),
    pow_zero, inv_one, MulChar.sum_one_eq_card_units, ZMod.card_units] at h
  exact_mod_cast (by simpa using h : ((4 * #(univ.filter fun a : ZMod p => ψ a = 1) : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ))

/-- **The quartic orbit.** For a character `ψ` with `ψ⁴ = 1` and `ψ(2) = i`,
`∑_{ψ(a)=1} F(a) = 2 Q(ψ²) Im S(ψ)`, where `ψ²` is the Legendre symbol. -/
theorem quartic (hp2 : p ≠ 2) :
    ∑ a ∈ univ.filter (fun a => ψ a = 1), (F p a : ℂ) = 2 * Q p (ψ ^ 2) * ((S p ψ).im : ℂ) := by
  have horb := orbit hp2 ψ h4
  have hsq := char_neg_one_sq ψ
  have h6 : ψ ^ (2 * 3) = ψ ^ 2 := by
    rw [show 2 * 3 = 4 + 2 by rfl, pow_add, h4, one_mul]
  have h3 : (ψ ^ 3)⁻¹ = ψ := by
    rw [inv_eq_iff_eq_inv]; symm; apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', h4]
  have e0 : G p ((ψ ^ 0)⁻¹) = 0 := by
    rw [pow_zero, inv_one]; exact G_even _ hp2 (MulChar.one_apply isUnit_one.neg)
  have e2 : G p ((ψ ^ 2)⁻¹) = 0 := by
    apply G_even _ hp2
    rw [MulChar.inv_apply_eq_inv', MulChar.pow_apply' _ two_ne_zero, hsq, inv_one]
  have hψ2 : (ψ ^ 2) 2 = -1 := by rw [MulChar.pow_apply' _ two_ne_zero, h2, I_sq]
  have hev2 : (ψ ^ 2) (-1) = 1 := by rw [MulChar.pow_apply' _ two_ne_zero, hsq]
  have hn2 : ψ ^ 2 ≠ 1 := ne_one_of_apply_two hp2 (by rw [hψ2]; norm_num)
  have hn1 : ψ ≠ 1 := ne_one_of_apply_two hp2 (by rw [h2]; exact I_ne_one')
  have hni : ψ⁻¹ ≠ 1 := by simpa using inv_pow_ne_one ψ h2 hp2 (j := 1) (Or.inl rfl)
  have hH : H p (ψ ^ 2) = -2 * Q p (ψ ^ 2) := by
    rw [H_eq, hψ2, S_even _ hp2 hev2 hn2]; ring
  have hG : G p ψ = 2 * I * S p ψ := by
    rw [G_eq _ hp2, MulChar.sum_eq_zero_of_ne_one hn1, h2]; ring
  have hS' : S p ψ⁻¹ = (starRingEnd ℂ) (S p ψ) := by
    unfold S; rw [map_sum]; refine sum_congr rfl fun n _ => ?_
    rw [← MulChar.star_apply']; rfl
  have hGi : G p ψ⁻¹ = -2 * I * (starRingEnd ℂ) (S p ψ) := by
    rw [G_eq _ hp2, MulChar.sum_eq_zero_of_ne_one hni, MulChar.inv_apply_eq_inv', h2, inv_I, hS']; ring
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, e0, e2, h6, h3, pow_one,
    show 2 * 1 = 2 by rfl, hH, hG, hGi] at horb
  have hsub := Complex.sub_conj (S p ψ)
  push_cast at horb hsub ⊢
  linear_combination (1 / 4 : ℂ) * horb + (-I * Q p (ψ ^ 2)) * hsub
    + (-2 * Q p (ψ ^ 2) * ((S p ψ).im : ℂ)) * I_sq

end quartic

/-! ## `F` modulo `4` -/

lemma oddLift_not_dvd {a : ZMod p} (ha : a ≠ 0) : ¬ p ∣ oddLift p a := by
  intro h
  apply ha
  rw [← oddLift_cast (p := p) a]
  exact (ZMod.natCast_eq_zero_iff _ _).2 h

lemma F_modEq (hp3 : 3 < p) (h1 : p % 4 = 1) {a : ZMod p} (ha : a ≠ 0) :
    F p a ≡ ((p : ℤ) - 1) - 2 * (oddLift p a) * ((p ^ 2 - 1) / 24 : ℕ) [ZMOD 4] := by
  have := AlternatingQuadratic.A_prime_modEq hp3 (oddLift p a) (oddLift_not_dvd ha)
  have hB : AlternatingQuadratic.hB p = 0 := by
    unfold AlternatingQuadratic.hB; rw [AlternatingQuadratic.S_eq_zero h1]; simp
  rw [hB, mul_zero, sub_zero] at this
  exact this

/-- For `p ≡ 1 (mod 8)`, `F(a) ≡ 0 (mod 4)` for every `a ≠ 0`. -/
theorem F_mod_four_one (h1 : p % 8 = 1) {a : ZMod p} (ha : a ≠ 0) : F p a ≡ 0 [ZMOD 4] := by
  have hp3 : 3 < p := by
    have := hp.out.two_le
    rcases (show p = 1 ∨ 3 < p by omega) with h | h
    · exact absurd h (hp.out.ne_one)
    · exact h
  have hm := F_modEq hp3 (by omega) ha
  have hD := AlternatingQuadratic.D_eq hp3
  set D : ℕ := (p ^ 2 - 1) / 24
  set h := oddLift p a
  obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 1 := ⟨p / 8, by omega⟩
  have e : (24 : ℤ) * D = 64 * (j * j : ℕ) + 16 * j := by
    rw [← hD, hj]; push_cast; ring
  obtain ⟨E, hE⟩ : ∃ E, D = 2 * E := ⟨D / 2, by omega⟩
  have e2 : (2 : ℤ) * h * (D : ℕ) = 4 * ((h * E : ℕ) : ℤ) := by rw [hE]; push_cast; ring
  rw [e2] at hm
  unfold Int.ModEq at hm ⊢
  have : ((p : ℤ) - 1) = 8 * j := by rw [hj]; push_cast; ring
  rw [this] at hm
  omega

/-- For `p ≡ 5 (mod 8)`, `F(a) ≡ 2 (mod 4)` for every `a ≠ 0`. -/
theorem F_mod_four_five (h5 : p % 8 = 5) {a : ZMod p} (ha : a ≠ 0) : F p a ≡ 2 [ZMOD 4] := by
  have hp3 : 3 < p := by
    have := hp.out.two_le
    omega
  have hp2 : p ≠ 2 := by omega
  have hm := F_modEq hp3 (by omega) ha
  have hD := AlternatingQuadratic.D_eq hp3
  set D : ℕ := (p ^ 2 - 1) / 24
  have ho := oddLift_odd a hp2
  set h := oddLift p a
  obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 5 := ⟨p / 8, by omega⟩
  have e : (24 : ℤ) * D = 64 * (j * j : ℕ) + 80 * j + 24 := by
    rw [← hD, hj]; push_cast; ring
  obtain ⟨E, hE⟩ : ∃ E, D = 2 * E + 1 := ⟨D / 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, h = 2 * k + 1 := ⟨h / 2, by omega⟩
  have e2 : (2 : ℤ) * h * (D : ℕ) = 4 * ((2 * k * E + k + E : ℕ) : ℤ) + 2 := by
    rw [hE, hk]; push_cast; ring
  rw [e2] at hm
  unfold Int.ModEq at hm ⊢
  have : ((p : ℤ) - 1) = 8 * j + 4 := by rw [hj]; push_cast; ring
  rw [this] at hm
  omega

lemma ne_zero_of_char_eq_one {χ : MulChar (ZMod p) ℂ} {a : ZMod p} (h : χ a = 1) : a ≠ 0 := by
  rintro rfl; rw [MulChar.map_zero] at h; exact zero_ne_one h

/-- For `p ≡ 1 (mod 8)` and any character `χ`, `4 ∣ ∑_{χ(a)=1} F(a)`; with `χ` of order `8` this gives
`(p-1) A_8(p) ∈ 32ℤ`. -/
theorem orbit_dvd_four (h1 : p % 8 = 1) (χ : MulChar (ZMod p) ℂ) :
    (4 : ℤ) ∣ ∑ a ∈ univ.filter (fun a => χ a = 1), F p a := by
  apply Int.dvd_of_emod_eq_zero
  rw [Finset.sum_int_mod]
  rw [sum_congr rfl fun a ha => (F_mod_four_one h1 (ne_zero_of_char_eq_one (mem_filter.1 ha).2) :
    F p a % 4 = 0 % 4)]
  simp

/-- **Oddness of the quartic orbit.** For `p ≡ 5 (mod 8)` and `ψ` as above, `Q(ψ²) Im S(ψ)` is an odd integer;
in particular the quarter sum and the imaginary part of the quartic half sum are nonzero. -/
theorem quartic_odd (h5 : p % 8 = 5) (ψ : MulChar (ZMod p) ℂ) (h4 : ψ ^ 4 = 1) (h2 : ψ 2 = I) :
    ∃ k : ℤ, Odd k ∧ Q p (ψ ^ 2) * ((S p ψ).im : ℂ) = k := by
  have hp2 : p ≠ 2 := by omega
  have hc := quartic_card ψ h4 h2 hp2
  set K := univ.filter (fun a : ZMod p => ψ a = 1)
  set T := ∑ a ∈ K, F p a
  have hT : T % 4 = 2 := by
    simp only [T]
    rw [Finset.sum_int_mod]
    rw [sum_congr rfl fun a ha => (F_mod_four_five h5 (ne_zero_of_char_eq_one (mem_filter.1 ha).2) :
      F p a % 4 = 2 % 4)]
    simp only [sum_const, nsmul_eq_mul]
    have : #K % 2 = 1 := by omega
    obtain ⟨c, hc'⟩ : ∃ c, #K = 2 * c + 1 := ⟨#K / 2, by omega⟩
    rw [hc']; push_cast; omega
  refine ⟨T / 2, ?_, ?_⟩
  · rw [Int.odd_iff]; omega
  · have hq := quartic ψ h4 h2 hp2
    have h2T : T = 2 * (T / 2) := by omega
    have : ((T : ℤ) : ℂ) = 2 * Q p (ψ ^ 2) * ((S p ψ).im : ℂ) := by rw [← hq]; simp only [T, K, Int.cast_sum]
    rw [h2T] at this; push_cast at this
    linear_combination (-1 / 2 : ℂ) * this

end OrbitSums
