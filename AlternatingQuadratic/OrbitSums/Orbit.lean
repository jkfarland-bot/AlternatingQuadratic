module

public import AlternatingQuadratic.OrbitSums.Basic

public section

/-! # Fourier coefficients and orbit sums of `F` -/

open Finset Complex

namespace OrbitSums

variable {p : ℕ} [hp : Fact p.Prime]

lemma char_inv_apply (χ : MulChar (ZMod p) ℂ) {c : ZMod p} (hc : c ≠ 0) : χ c⁻¹ = (χ c)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, inv_mul_cancel₀ hc, map_one]

/-- **Factorization of the Fourier coefficient.** `∑_a F(a) χ̄(a) = H(χ²) G(χ̄)`. -/
theorem fhat_eq (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) :
    ∑ a : ZMod p, (F p a : ℂ) * χ⁻¹ a = H p (χ ^ 2) * G p χ⁻¹ := by
  have hF : ∀ a : ZMod p, (F p a : ℂ) =
      ∑ n ∈ Icc 1 ((p - 1) / 2), (-1 : ℂ) ^ n * (eps p (a * (n : ZMod p) ^ 2) : ℂ) := by
    intro a; rw [F_eq hp2 a]; push_cast; rfl
  simp_rw [hF, sum_mul]
  rw [sum_comm]
  unfold H G
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : ((n : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by simp at hn; omega) hd
    simp at hn; omega
  set c : ZMod p := (n : ZMod p) ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 hn0
  have key : ∑ a : ZMod p, (eps p (a * c) : ℂ) * χ⁻¹ a
      = (∑ x : ZMod p, (eps p x : ℂ) * χ⁻¹ x) * χ c := by
    have e := (mulRight_bijective₀ c hc).sum_comp (fun x => (eps p x : ℂ) * χ⁻¹ (x * c⁻¹))
    rw [sum_mul]
    have l : ∀ a : ZMod p, a * c * c⁻¹ = a := fun a => by field_simp
    simp_rw [l] at e
    rw [e]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv' χ c⁻¹, char_inv_apply χ hc, inv_inv]
    ring
  simp_rw [mul_assoc, ← mul_sum]
  rw [key, MulChar.pow_apply' χ two_ne_zero, ← map_pow]
  ring

/-- **Orbit sums are subgroup averages.** If `χ^m = 1`, then
`m ∑_{χ(a)=1} f(a) = ∑_{j<m} ∑_a f(a) χ̄^j(a)`. -/
theorem orbit_general (χ : MulChar (ZMod p) ℂ) {m : ℕ} (hm : χ ^ m = 1) (f : ZMod p → ℂ) :
    (m : ℂ) * ∑ a ∈ univ.filter (fun a => χ a = 1), f a
      = ∑ j ∈ range m, ∑ a : ZMod p, f a * (χ ^ j)⁻¹ a := by
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hz : ∀ j, (χ ^ j)⁻¹ (u : ZMod p) = ((χ u)⁻¹) ^ j := fun j => by
      rw [MulChar.inv_apply_eq_inv', MulChar.pow_apply_coe, inv_pow]
    simp_rw [hz]
    have hzm : (χ u) ^ m = 1 := by rw [← MulChar.pow_apply_coe, hm, MulChar.one_apply_coe]
    split_ifs with h1
    · rw [h1]; simp; ring
    · have hne : (χ u)⁻¹ ≠ 1 := by intro h; exact h1 (inv_eq_one.mp h)
      rw [geom_sum_eq hne, inv_pow, hzm]; simp
  · have h0 : ∀ j, (χ ^ j)⁻¹ a = 0 := fun j => MulChar.map_nonunit _ ha
    simp [h0, MulChar.map_nonunit χ ha]

/-- The orbit sum of `F` through the factorization. -/
theorem orbit (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) {m : ℕ} (hm : χ ^ m = 1) :
    (m : ℂ) * ∑ a ∈ univ.filter (fun a => χ a = 1), (F p a : ℂ)
      = ∑ j ∈ range m, H p (χ ^ (2 * j)) * G p (χ ^ j)⁻¹ := by
  rw [orbit_general χ hm]
  refine sum_congr rfl fun j _ => ?_
  rw [fhat_eq hp2, ← pow_mul, mul_comm j 2]

lemma two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

lemma char_neg_one_sq (η : MulChar (ZMod p) ℂ) : η (-1) ^ 2 = 1 := by
  rw [← map_pow]; simp

/-- **The odd orbit formula.** For `p ≡ 1 (mod 4)` and `χ^m = 1`,
`m ∑_{χ(a)=1} F(a) = 4 ∑_{j<m, χ^j odd} χ^j(2) Q(χ^{2j}) S(χ̄^j)`. -/
theorem orbit_odd (hp2 : p ≠ 2) (h4 : p % 4 = 1) (χ : MulChar (ZMod p) ℂ) {m : ℕ} (hm : χ ^ m = 1) :
    (m : ℂ) * ∑ a ∈ univ.filter (fun a => χ a = 1), (F p a : ℂ)
      = 4 * ∑ j ∈ (range m).filter (fun j => (χ ^ j) (-1) = -1),
          (χ ^ j) 2 * Q p (χ ^ (2 * j)) * S p (χ ^ j)⁻¹ := by
  rw [orbit hp2 χ hm, mul_sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  set η := χ ^ j
  have hη2 : χ ^ (2 * j) = η ^ 2 := by rw [mul_comm, pow_mul]
  rw [hη2]
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have hsq := char_neg_one_sq η
  split_ifs with hodd
  · -- odd
    have hinv1 : η⁻¹ (-1) = -1 := by rw [MulChar.inv_apply_eq_inv', hodd]; norm_num
    have hn1 : η⁻¹ ≠ 1 := by
      intro h; rw [h, MulChar.one_apply (isUnit_one.neg)] at hinv1; norm_num at hinv1
    have he2 : (η ^ 2) (-1) = 1 := by rw [MulChar.pow_apply' _ two_ne_zero, hsq]
    have hn2 : η ^ 2 ≠ 1 := by
      intro h
      have hu : IsUnit i := by
        rw [isUnit_iff_ne_zero]; rintro rfl; simp at hi
      have : (η ^ 2) i = 1 := by rw [h, MulChar.one_apply hu]
      rw [MulChar.pow_apply' _ two_ne_zero, ← map_pow, sq, ← hi, hodd] at this
      norm_num at this
    rw [H_eq, G_eq _ hp2, S_even _ hp2 he2 hn2, MulChar.sum_eq_zero_of_ne_one hn1,
      MulChar.inv_apply_eq_inv', MulChar.pow_apply' _ two_ne_zero]
    have h20 : η 2 ≠ 0 := by
      have := map_mul η 2 2⁻¹
      rw [mul_inv_cancel₀ (two_ne_zero' hp2), map_one] at this
      exact left_ne_zero_of_mul_eq_one this.symm
    field_simp
    ring
  · -- even
    have hev : η (-1) = 1 := by
      rcases sq_eq_one_iff.1 hsq with h | h
      · exact h
      · exact absurd h hodd
    have : η⁻¹ (-1) = 1 := by rw [MulChar.inv_apply_eq_inv', hev, inv_one]
    rw [G_even _ hp2 this, mul_zero]

end OrbitSums
