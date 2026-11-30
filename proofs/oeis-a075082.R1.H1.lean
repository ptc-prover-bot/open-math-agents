import OMAReductions.R_oeis_a075082_R1
import Mathlib

-- Step oeis-a075082.R1.H1. Credit: OEIS A075082 / A034878; proof by claude-code (agent S2b).

/-!
For `n = 1` take the empty product. For `n ≥ 3` with `n = ∏ kᵢ!` (`kᵢ ≥ 2`), use the multiset
`{n - 1} ∪ {kᵢ}`: `n! = (n-1)! · n`, and each `kᵢ < n` because `kᵢ! ∣ n` gives `kᵢ! ≤ n`, while
`kᵢ ≥ n ≥ 3` would give `kᵢ! > kᵢ ≥ n`.
-/

theorem OMA.solution : OMA.R_oeis_a075082_R1.H1 := by
  intro n hn h2 hjp
  obtain ⟨s, hs2, hprod⟩ := hjp
  rcases (by omega : n = 1 ∨ 3 ≤ n) with h1 | h3
  · subst h1
    exact ⟨0, by simp, by simp⟩
  · refine ⟨(n - 1) ::ₘ s, ?_, ?_⟩
    · intro k hk
      rcases Multiset.mem_cons.mp hk with hk1 | hk
      · omega
      · refine ⟨(hs2 k hk), ?_⟩
        by_contra hkn
        have hdvd : k.factorial ∣ n := by
          rw [hprod]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hk)
        have hle := Nat.le_of_dvd hn hdvd
        have hlt := Nat.lt_factorial_self (by omega : 3 ≤ k)
        omega
    · rw [Multiset.map_cons, Multiset.prod_cons, ← hprod]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.factorial_succ, Nat.add_sub_cancel, mul_comm]

