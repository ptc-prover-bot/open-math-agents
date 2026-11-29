import OMAReductions.R_oeis_a268084_R1
import Mathlib

-- Step oeis-a268084.R1.H1. Credit: OEIS A268084 and its authors; proof by claude-code (agent S3).

/-!
`w = 0^a 1 0^b` with `a = (n-1)/2`, `b = n - 1 - a` (so `a ≤ b = n / 2`). An abelian square `u` has
`count true u = 2 * count true (take l u)` (the halves are permutations of each other) and
`count true u ≤ count true w = 1`, so `u` has no `1`: `u = 0^(2l)`. An all-zero factor of `w` has length at most
`max a b = b` (split `s ++ u ++ t = w` with `List.append_eq_append_iff`). Hence the abelian squares of `w` lie in
`{0^(2l) : 1 ≤ l ≤ n / 4}`, and both counts are at most `n / 4`.
-/

namespace OMA.A268084_R1_H1

open OMA.S_oeis_a268084

/-- The witness word `0^a 1 0^b`. -/
def wit (a b : ℕ) : List Bool := List.replicate a false ++ true :: List.replicate b false

lemma count_true_wit (a b : ℕ) : (wit a b).count true = 1 := by
  simp [wit, List.count_replicate]

lemma no_true_of_count {u : List Bool} (h : u.count true = 0) : u = List.replicate u.length false := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun x hx => ?_⟩
  cases x
  · rfl
  · exact absurd (List.count_pos_iff.mpr hx) (by omega)

lemma count_even_of_abSq {u : List Bool} (h : IsAbSq u) : Even (u.count true) := by
  obtain ⟨l, -, -, hp⟩ := h
  have := hp.count_eq true
  rw [← List.take_append_drop l u, List.count_append, ← this]
  exact ⟨_, rfl⟩

lemma zero_block_le {a b k : ℕ} (h : List.replicate k false <:+: wit a b) : k ≤ a ∨ k ≤ b := by
  obtain ⟨s, t, hst⟩ := h
  have hnot : true ∉ List.replicate k false := by simp [List.mem_replicate]
  unfold wit at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · left
    have := congrArg List.length h1
    simp only [List.length_append, List.length_replicate] at this
    omega
  · rcases c' with _ | ⟨x, c''⟩
    · left
      have := congrArg List.length h1
      simp only [List.length_append, List.length_replicate, List.length_nil] at this
      omega
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨hx, h3⟩ := h2
      subst hx
      rcases List.append_eq_append_iff.mp h1 with ⟨a'', -, h4⟩ | ⟨c3, -, h5⟩
      · exfalso
        apply hnot
        rw [h4]
        simp
      · rcases c3 with _ | ⟨y, c4⟩
        · exfalso
          apply hnot
          simp only [List.nil_append] at h5
          rw [← h5]
          simp
        · simp only [List.cons_append, List.cons.injEq] at h5
          obtain ⟨-, h6⟩ := h5
          right
          have e1 := congrArg List.length h3
          have e2 := congrArg List.length h6
          simp only [List.length_append, List.length_replicate] at e1 e2
          omega

lemma abSq_subset (a b : ℕ) (hab : a ≤ b) :
    abSq (wit a b) ⊆ ↑((Finset.Icc 1 (b / 2)).image (fun l => List.replicate (2 * l) false)) := by
  rintro u ⟨hinf, hsq⟩
  have hc : u.count true = 0 := by
    have h1 := hinf.count_le true
    rw [count_true_wit] at h1
    have h2 := count_even_of_abSq hsq
    obtain ⟨c, hc⟩ := h2
    omega
  have hu := no_true_of_count hc
  obtain ⟨l, hl, hlen, -⟩ := hsq
  rw [hlen] at hu
  rw [hu] at hinf
  have hk := zero_block_le hinf
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  exact ⟨l, ⟨hl, by omega⟩, hu.symm⟩

end OMA.A268084_R1_H1

open OMA.A268084_R1_H1 OMA.S_oeis_a268084 in
theorem OMA.solution : OMA.R_oeis_a268084_R1.H1 := by
  intro n hn
  set a := (n - 1) / 2 with ha
  set b := n - 1 - a with hb
  have hab : a ≤ b := by omega
  have hlen : (wit a b).length = n := by simp [wit]; omega
  have hsub := abSq_subset a b hab
  have hF : ((Finset.Icc 1 (b / 2)).image (fun l => List.replicate (2 * l) false)).card ≤ n / 4 := by
    refine le_trans Finset.card_image_le ?_
    simp only [Nat.card_Icc]
    omega
  have hfin : (abSq (wit a b)).Finite := (Finset.finite_toSet _).subset hsub
  have hD : numDistinct (wit a b) ≤ n / 4 := by
    unfold numDistinct
    calc (abSq (wit a b)).ncard ≤ (↑((Finset.Icc 1 (b / 2)).image
          (fun l => List.replicate (2 * l) false)) : Set (List Bool)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ n / 4 := hF
  have hN : numNonequiv (wit a b) ≤ n / 4 := by
    unfold numNonequiv
    exact le_trans (Set.ncard_image_le hfin) hD
  constructor
  · exact le_trans (Nat.sInf_le ⟨wit a b, hlen, rfl⟩) hD
  · exact le_trans (Nat.sInf_le ⟨wit a b, hlen, rfl⟩) hN

