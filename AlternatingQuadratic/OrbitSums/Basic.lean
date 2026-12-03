module

public import AlternatingQuadratic.OrbitSums.Defs

public section

/-! # The sign form of `F`, and the sums `G`, `H`, `S`, `Q` -/

open Finset

namespace OrbitSums

variable {p : ℕ} [hp : Fact p.Prime]

lemma p_odd (hp2 : p ≠ 2) : p % 2 = 1 := (hp.out.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h =>
  by rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
     · exact absurd (hp.out.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
     · omega)

lemma oddLift_odd (a : ZMod p) (hp2 : p ≠ 2) : oddLift p a % 2 = 1 := by
  have := p_odd hp2
  unfold oddLift; split_ifs with h <;> omega

lemma oddLift_cast (a : ZMod p) : ((oddLift p a : ℕ) : ZMod p) = a := by
  unfold oddLift; split_ifs <;> simp

/-- **The sign form.** For `p` odd, `F a = ∑_{n=1}^{M} (-1)^n eps(a n²)`. -/
theorem F_eq (hp2 : p ≠ 2) (a : ZMod p) :
    F p a = ∑ n ∈ Icc 1 ((p - 1) / 2), (-1 : ℤ) ^ n * eps p (a * (n : ZMod p) ^ 2) := by
  unfold F AlternatingQuadratic.A
  refine sum_congr rfl fun n _ => ?_
  set h := oddLift p a
  have hodd := oddLift_odd a hp2
  have hpo := p_odd hp2
  have hv : (a * (n : ZMod p) ^ 2).val = h * n ^ 2 % p := by
    rw [← oddLift_cast (p := p) a, ← ZMod.val_natCast]; push_cast; rfl
  unfold eps; rw [hv, ← pow_add]
  rw [neg_one_pow_eq_pow_mod_two (n := h * n ^ 2 / p), neg_one_pow_eq_pow_mod_two (n := n + _)]
  congr 1
  have e1 := Nat.div_add_mod (h * n ^ 2) p
  have e2 : (h * n ^ 2) % 2 = n % 2 := by
    rw [Nat.mul_mod, hodd, Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0]
  have e3 : (p * (h * n ^ 2 / p)) % 2 = (h * n ^ 2 / p) % 2 := by rw [Nat.mul_mod, hpo]; simp
  generalize h * n ^ 2 / p = q at *
  generalize h * n ^ 2 % p = r at *
  generalize h * n ^ 2 = X at *
  generalize p * q = Y at *
  omega

lemma eps_neg (hp2 : p ≠ 2) {x : ZMod p} (hx : x ≠ 0) : eps p (-x) = -eps p x := by
  unfold eps
  rw [ZMod.neg_val]; simp only [hx, ↓reduceIte]
  have hv : x.val ≤ p := (ZMod.val_lt x).le
  have hpo := p_odd hp2
  have : (-1 : ℤ) ^ (p - x.val) * (-1) ^ x.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hv, neg_one_pow_eq_pow_mod_two, hpo]; simp
  have h2 : ((-1 : ℤ) ^ x.val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1 : ℤ) ^ x.val * this - (-1 : ℤ) ^ (p - x.val) * h2

/-! ## Alternating sums over a range -/

lemma alt_even (g : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ range (2 * K + 1), (-1 : ℂ) ^ k * g k
      = 2 * ∑ y ∈ range (K + 1), g (2 * y) - ∑ k ∈ range (2 * K + 1), g k ∧
    ∑ k ∈ range (2 * K + 2), (-1 : ℂ) ^ k * g k
      = 2 * ∑ y ∈ range (K + 1), g (2 * y) - ∑ k ∈ range (2 * K + 2), g k := by
  induction K with
  | zero => simp [sum_range_succ]; constructor <;> ring
  | succ K ih =>
    obtain ⟨_, ih2⟩ := ih
    have a1 : 2 * (K + 1) + 1 = (2 * K + 2) + 1 := by ring
    have a2 : 2 * (K + 1) + 2 = (2 * K + 2) + 1 + 1 := by ring
    have hev : (-1 : ℂ) ^ (2 * K + 2) = 1 := by rw [pow_add, pow_mul]; simp
    have hod : (-1 : ℂ) ^ (2 * K + 2 + 1) = -1 := by rw [pow_succ, hev]; simp
    have c1 : ∑ k ∈ range ((2 * K + 2) + 1), (-1 : ℂ) ^ k * g k
        = 2 * ∑ y ∈ range (K + 1 + 1), g (2 * y) - ∑ k ∈ range ((2 * K + 2) + 1), g k := by
      rw [sum_range_succ (fun k => (-1 : ℂ) ^ k * g k) (2 * K + 2), ih2,
        sum_range_succ (fun y => g (2 * y)) (K + 1), sum_range_succ (fun k => g k) (2 * K + 2), hev,
        show 2 * (K + 1) = 2 * K + 2 by ring]
      ring
    refine ⟨by rw [a1]; exact c1, ?_⟩
    rw [a2, sum_range_succ (fun k => (-1 : ℂ) ^ k * g k) (2 * K + 2 + 1), c1,
      sum_range_succ (fun k => g k) (2 * K + 2 + 1), hod]
    ring

lemma alt_sum (g : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (-1 : ℂ) ^ k * g k
      = 2 * ∑ y ∈ range (N / 2 + 1), g (2 * y) - ∑ k ∈ range (N + 1), g k := by
  rcases Nat.even_or_odd N with ⟨K, hK⟩ | ⟨K, hK⟩
  · have : N / 2 = K := by omega
    rw [this, show N = 2 * K by omega]; exact (alt_even g K).1
  · have : N / 2 = K := by omega
    rw [this, show N + 1 = 2 * K + 2 by omega]; exact (alt_even g K).2

lemma Icc_eq_range (N : ℕ) (g : ℕ → ℂ) (h0 : g 0 = 0) :
    ∑ n ∈ Icc 1 N, g n = ∑ k ∈ range (N + 1), g k := by
  induction N with
  | zero => simp [h0]
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (N + 1)]

lemma sum_zmod {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ z : ZMod p, f z = ∑ k ∈ range p, f (k : ZMod p) := by
  refine sum_bij' (fun z _ => z.val) (fun k _ => (k : ZMod p)) (fun z _ => mem_range.2 (ZMod.val_lt z))
    (fun _ _ => mem_univ _) (fun z _ => ZMod.natCast_zmod_val z)
    (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk)) (fun z _ => by rw [ZMod.natCast_zmod_val])

/-! ## The sums `G`, `H`, `S` -/

variable (η : MulChar (ZMod p) ℂ)

/-- `G η = 2 η(2) S η - ∑_x η(x)`. -/
theorem G_eq (hp2 : p ≠ 2) : G p η = 2 * η 2 * S p η - ∑ x : ZMod p, η x := by
  have hpo := p_odd hp2
  set M := (p - 1) / 2
  have hpM : p = 2 * M + 1 := by omega
  unfold G S
  rw [sum_zmod, sum_zmod (fun x => η x)]
  have h1 : ∑ k ∈ range p, ((eps p (k : ZMod p) : ℤ) : ℂ) * η k
      = ∑ k ∈ range p, (-1 : ℂ) ^ k * η k := by
    refine sum_congr rfl fun k hk => ?_
    unfold eps; rw [ZMod.val_cast_of_lt (mem_range.1 hk)]; push_cast; rfl
  have hr : range p = range (2 * M + 1) := by rw [← hpM]
  rw [h1, hr, alt_sum (fun k => η (k : ZMod p)) (2 * M), show 2 * M / 2 = M by omega]
  congr 1
  rw [Icc_eq_range M (fun n => η (n : ZMod p)) (by simp [MulChar.map_zero]), mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  push_cast; rw [map_mul]; ring

/-- `H η = 2 η(2) Q η - S η`. -/
theorem H_eq : H p η = 2 * η 2 * Q p η - S p η := by
  set M := (p - 1) / 2
  have hM : M / 2 = (p - 1) / 4 := by omega
  unfold H Q S
  rw [Icc_eq_range M (fun n => (-1 : ℂ) ^ n * η (n : ZMod p)) (by simp [MulChar.map_zero]),
    Icc_eq_range M (fun n => η (n : ZMod p)) (by simp [MulChar.map_zero]), ← hM,
    Icc_eq_range (M / 2) (fun n => η (n : ZMod p)) (by simp [MulChar.map_zero]),
    alt_sum (fun k => η (k : ZMod p)) M, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  push_cast; rw [map_mul]; ring

/-- `G η = 0` for an even character. -/
theorem G_even (hp2 : p ≠ 2) (he : η (-1) = 1) : G p η = 0 := by
  have key : G p η = -G p η := by
    unfold G
    have e := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => (eps p x : ℂ) * η x)
    simp only [Equiv.neg_apply] at e
    conv_lhs => rw [← e]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · subst hx; simp [MulChar.map_zero]
    · rw [eps_neg hp2 hx, show -x = -1 * x by ring, map_mul, he]; push_cast; ring
  have : (2 : ℂ) * G p η = 0 := by linear_combination key
  simpa using this

/-- The half sum of an even nontrivial character vanishes. -/
theorem S_even (hp2 : p ≠ 2) (he : η (-1) = 1) (h1 : η ≠ 1) : S p η = 0 := by
  have hpo := p_odd hp2
  set M := (p - 1) / 2
  have hpM : p = (M + 1) + M := by omega
  have hsum := MulChar.sum_eq_zero_of_ne_one h1
  have hr : range p = range ((M + 1) + M) := by rw [← hpM]
  rw [sum_zmod, hr, sum_range_add, sum_range_succ'] at hsum
  set g : ℕ → ℂ := fun k => η (k : ZMod p)
  have hr : ∀ x < M, g (M + 1 + x) = g (M - x) := by
    intro x hx
    simp only [g]
    have : (((M + 1 + x : ℕ)) : ZMod p) = -1 * ((M - x : ℕ) : ZMod p) := by
      rw [neg_one_mul, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact ⟨1, by omega⟩
    rw [this, map_mul, he, one_mul]
  have e1 : ∑ x ∈ range M, g (M + 1 + x) = ∑ x ∈ range M, g (x + 1) := by
    rw [sum_congr rfl fun x hx => hr x (mem_range.1 hx), ← sum_range_reflect (fun x => g (x + 1)) M]
    exact sum_congr rfl fun x hx => by congr 1; have := mem_range.1 hx; omega
  have hS : S p η = ∑ x ∈ range M, g (x + 1) := by
    have h0 : g 0 = 0 := by simp only [g, Nat.cast_zero]; exact MulChar.map_zero η
    unfold S
    rw [Icc_eq_range M g h0, sum_range_succ', h0, add_zero]
  have : (2 : ℂ) * S p η = 0 := by
    rw [hS]; simp only [g] at e1 hsum ⊢; rw [e1] at hsum
    simp only [Nat.cast_zero, MulChar.map_zero, add_zero] at hsum
    linear_combination hsum
  simpa using this

end OrbitSums
