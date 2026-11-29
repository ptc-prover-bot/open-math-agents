import OMAReductions.R_oeis_a247791_R1
import Mathlib

-- Step oeis-a247791.R1.H1. Credit: OEIS A247791; proof by claude-code (agent S4b).

/-!
Write `s n = ∑ d ∈ n.divisors, d`.
* *Parity* (as in the step for OEIS A225684). If `s n` is odd, then `n` is a square or twice a
  square: `s (p^k) ≡ k + 1 (mod 2)` for odd primes `p`, and `s` is multiplicative
  (`Nat.recOnPrimeCoprime`). So for odd non-square `n = 2q - 1`, `Y = s n` is even.
* *Prime `s Y`.* Write `Y = 2^e w` with `w` odd and `e ≥ 1`. Then `s Y = s (2^e) · s w` with
  `s (2^e) = 2^(e+1) - 1 ≥ 3`. If `w > 1`, then `s w ≥ 1 + w > 1` and `s Y` is not prime.
  Hence `w = 1` and `s Y = 2^(e+1) - 1`.
-/

namespace OMA.S4bA247791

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

theorem sum_ge (w : ℕ) (hw : 1 < w) : 1 + w ≤ ∑ d ∈ w.divisors, d := by
  have hsub : ({1, w} : Finset ℕ) ⊆ w.divisors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
  rw [Finset.sum_pair (by omega)] at this
  exact this

end OMA.S4bA247791

open OMA.S4bA247791 in
theorem OMA.solution : OMA.R_oeis_a247791_R1.H1 := by
  intro q hq hns hX
  have hq2 := hq.two_le
  set n := 2 * q - 1 with hn
  set Y := ∑ e ∈ n.divisors, e with hY
  -- `Y` is even
  have hYeven : Y % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one Y with h | h
    · exact h
    · exfalso
      rcases odd_sigma n h with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact hns ⟨m, hm⟩
      · omega
  have hYpos : 0 < Y := by
    rw [hY]
    exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
      ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  obtain ⟨e, w, hw, hYw⟩ := Nat.exists_eq_two_pow_mul_odd hYpos.ne'
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hYw
    rw [hYw] at hYeven
    exact absurd (Nat.odd_iff.mp hw) (by omega)
  have hcop : Nat.Coprime (2 ^ e) w := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hw)
  have hsplit : ∑ d ∈ Y.divisors, d = (2 ^ (e + 1) - 1) * ∑ d ∈ w.divisors, d := by
    rw [hYw, s_mul hcop, Nat.sum_divisors_prime_pow Nat.prime_two]
    have := geom2 (e + 1)
    congr 1
    omega
  rw [hsplit] at hX
  have hw1 : w = 1 := by
    by_contra hne
    have hw2 : 1 < w := by
      have := hw.pos
      omega
    have hge := sum_ge w hw2
    have h3 : 3 ≤ 2 ^ (e + 1) - 1 := by
      have : 2 ^ 2 ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      omega
    rcases Nat.prime_mul_iff.mp hX with ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · omega
  refine ⟨e + 1, ?_⟩
  rw [hsplit, hw1]
  simp

