import OMAReductions.R_oeis_a225684_R1
import Mathlib

-- Step oeis-a225684.R1.H1. Credit: OEIS A225684; proof by claude-code (agent S4b).

/-!
Write `s n = ∑ d ∈ n.divisors, d`.
* *Parity.* For an odd prime `p`, `s (p^k) = ∑_{i ≤ k} p^i ≡ k + 1 (mod 2)`. Since `s` is
  multiplicative on coprime factors, `Nat.recOnPrimeCoprime` shows: if `s n` is odd, then `n` is
  a square or twice a square.
* *Twice a square.* If `n = 2 m²` with `m = 2^c d` and `d` odd, then
  `s n = s (2^(2c+1)) · s (d²) = (4^(c+1) - 1) · s (d²)`, which is divisible by `3`. But
  `2n + 1 = 4^(c+1) d² + 1 ≡ d² + 1 (mod 3)` is not.

Hence `s n = 2n + 1` (an odd number) forces `n` to be a square.
-/

namespace OMA.S4bA225684

theorem s_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
    ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem geom_mod2 (p : ℕ) (hp : p % 2 = 1) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, p ^ i) % 2 = k % 2
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, geom_mod2 p hp k, Nat.pow_mod, hp, one_pow]
    omega

theorem geom2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := geom2 n
    omega

/-- Square or twice a square. -/
def SqOrTwice (n : ℕ) : Prop := (∃ m, n = m * m) ∨ (∃ m, n = 2 * (m * m))

theorem sqOrTwice_pow2 (k : ℕ) : SqOrTwice (2 ^ k) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · left
    exact ⟨2 ^ j, by rw [← pow_add]⟩
  · right
    refine ⟨2 ^ j, ?_⟩
    rw [← pow_add, pow_succ]
    ring_nf

theorem sqOrTwice_mul {a b : ℕ} (ha : SqOrTwice a) (hb : SqOrTwice b) : SqOrTwice (a * b) := by
  rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hb with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨x * y, by ring⟩
  · exact Or.inr ⟨x * y, by ring⟩
  · exact Or.inr ⟨x * y, by ring⟩
  · exact Or.inl ⟨2 * x * y, by ring⟩

theorem odd_sigma (n : ℕ) : (∑ d ∈ n.divisors, d) % 2 = 1 → SqOrTwice n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro h; simp at h
  | prime_pow p k hp =>
    intro h
    rcases hp.eq_two_or_odd with h2 | hodd
    · rw [h2]
      exact sqOrTwice_pow2 k
    · rw [Nat.sum_divisors_prime_pow hp, geom_mod2 p hodd (k + 1)] at h
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      left
      exact ⟨p ^ j, by rw [← pow_add, two_mul]⟩
  | coprime a b _ _ hab iha ihb =>
    intro h
    rw [s_mul hab, Nat.mul_mod] at h
    have ha : (∑ d ∈ a.divisors, d) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (∑ d ∈ a.divisors, d) with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    have hb : (∑ d ∈ b.divisors, d) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (∑ d ∈ b.divisors, d) with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    exact sqOrTwice_mul (iha ha) (ihb hb)

theorem twice_sq (m : ℕ) : ∑ d ∈ (2 * (m * m)).divisors, d ≠ 2 * (2 * (m * m)) + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨c, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hn : 2 * (2 ^ c * d * (2 ^ c * d)) = 2 ^ (2 * c + 1) * (d * d) := by ring
  rw [hn]
  have hcop : Nat.Coprime (2 ^ (2 * c + 1)) (d * d) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hd.mul hd))
  rw [s_mul hcop, Nat.sum_divisors_prime_pow Nat.prime_two]
  intro h
  have hg := geom2 (2 * c + 1 + 1)
  have h4 : (2 ^ (2 * c + 1 + 1)) % 3 = 1 := by
    rw [show 2 * c + 1 + 1 = 2 * (c + 1) by ring, pow_mul, Nat.pow_mod]
    norm_num
  have h3 : (∑ i ∈ Finset.range (2 * c + 1 + 1), 2 ^ i) % 3 = 0 := by omega
  have hlhs : ((∑ i ∈ Finset.range (2 * c + 1 + 1), 2 ^ i) * ∑ x ∈ (d * d).divisors, x) % 3 = 0 := by
    rw [Nat.mul_mod, h3, zero_mul, Nat.zero_mod]
  rw [h] at hlhs
  have hrhs : (2 * (2 ^ (2 * c + 1) * (d * d)) + 1) = 2 ^ (2 * c + 1 + 1) * (d * d) + 1 := by
    ring
  rw [hrhs, Nat.add_mod, Nat.mul_mod, h4, one_mul, Nat.mod_mod] at hlhs
  have hd3 : (d * d) % 3 = 0 ∨ (d * d) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h <;> rw [h] <;> norm_num
  omega

end OMA.S4bA225684

open OMA.S4bA225684 in
theorem OMA.solution : OMA.R_oeis_a225684_R1.H1 := by
  intro n hns h
  have hodd : (∑ d ∈ n.divisors, d) % 2 = 1 := by rw [h]; omega
  rcases odd_sigma n hodd with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact hns ⟨m, rfl⟩
  · exact twice_sq m h

