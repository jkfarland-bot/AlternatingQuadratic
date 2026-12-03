module

public import AlternatingQuadratic.Defs

public section

/-! # The parity step, sums over `ZMod p`, the fibre count, the pairing -/

open Finset

namespace AlternatingQuadratic

/-! ## Parity step -/

lemma neg_one_pow_modEq (f : ℕ) : (-1 : ℤ) ^ f ≡ 1 - 2 * (f : ℤ) [ZMOD 4] := by
  rcases Nat.even_or_odd f with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul]; simp
    exact (Int.modEq_iff_dvd.2 ⟨-k, by push_cast; ring⟩)
  · rw [pow_succ, pow_mul]; simp
    exact (Int.modEq_iff_dvd.2 ⟨-(k:ℤ), by push_cast; ring⟩)

lemma sum_neg_one_pow_modEq (s : Finset ℕ) (g : ℕ → ℕ) :
    ∑ n ∈ s, (-1 : ℤ) ^ g n ≡ (s.card : ℤ) - 2 * ∑ n ∈ s, (g n : ℤ) [ZMOD 4] := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
    have := (neg_one_pow_modEq (g a)).add ih
    convert this using 1; push_cast; ring

theorem A_modEq (h N : ℕ) : A h N ≡ ((N - 1) / 2 : ℕ) - 2 * (L h N : ℤ) [ZMOD 4] := by
  have := sum_neg_one_pow_modEq (Icc 1 ((N - 1) / 2)) (fun n => h * n ^ 2 / N)
  simpa [A, L, Nat.card_Icc] using this

/-! ## Sums over `ZMod p` as sums over `range p` -/

lemma sum_zmod {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M] (F : ZMod p → M) :
    ∑ z : ZMod p, F z = ∑ k ∈ range p, F (k : ZMod p) := by
  refine sum_bij' (fun z _ => z.val) (fun k _ => (k : ZMod p)) (fun z _ => mem_range.2 (ZMod.val_lt z))
    (fun _ _ => mem_univ _) (fun z _ => ZMod.natCast_zmod_val z)
    (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk)) (fun z _ => by rw [ZMod.natCast_zmod_val])

/-! ## The fibre count -/

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

lemma sum_sq_fibre (hp2 : p ≠ 2) (G : ZMod p → ℤ) :
    ∑ z : ZMod p, G (z ^ 2) = ∑ y : ZMod p, (χ y + 1) * G y := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := fun z : ZMod p => z ^ 2)
    (fun _ _ => mem_univ _) G]
  refine sum_congr rfl fun y _ => ?_
  have hs : (univ.filter fun z : ZMod p => z ^ 2 = y) = {x : ZMod p | x ^ 2 = y}.toFinset := by
    ext z; simp
  rw [sum_const, nsmul_eq_mul, hs, quadraticChar_card_sqrts hc y]

end AlternatingQuadratic
