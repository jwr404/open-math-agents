import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H1_R1

open Classical in
theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H1_R1.H1 := by
  intro S K
  constructor
  · induction K with
    | zero => simp
    | succ K ih =>
      have h1 : (1 : ℕ) ≤ 2 ^ K := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ K ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
      rw [← Finset.sum_Ico_consecutive (f := fun n : ℕ => (1 : ℚ) / n) h1 h2]
      have hshell : (∑ n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / n) ≤ 1 := by
        have hle :
            (∑ n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / n) ≤
              ∑ _n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / (2 ^ K : ℚ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem : 2 ^ K ≤ n := (Finset.mem_Ico.mp hn).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmem)
        have hcard : (Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1))).card = 2 ^ K := by
          rw [Nat.card_Ico, pow_succ]
          omega
        have hconst :
            (∑ _n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℚ) / (2 ^ K : ℚ)) = 1 := by
          have hne : (2 ^ K : ℚ) ≠ 0 := by positivity
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          exact mul_one_div_cancel hne
        exact hle.trans hconst.le
      push_cast
      linarith
  · induction K with
    | zero => simp
    | succ K ih =>
      have h1 : (1 : ℕ) ≤ 2 ^ K := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ K ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
      have hunion :
          (Finset.Ico (1 : ℕ) (2 ^ (K + 1))).filter S =
            (Finset.Ico (1 : ℕ) (2 ^ K)).filter S ∪
              (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter S := by
        rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union]
      have hdisj :
          Disjoint ((Finset.Ico (1 : ℕ) (2 ^ K)).filter S)
            ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter S) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        have ha := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn1).1).2
        have hb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn2).1).1
        omega
      let A := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m)
      let B := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter S
      have hAB : A ⊆ B := by
        intro m hm
        simp only [A, B, Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, hm.2.2⟩
      have hterm :
          (A.card : ℚ) / (2 ^ K : ℚ) ≤ 2 * ∑ n ∈ B, (1 : ℚ) / n := by
        have hlhs : (A.card : ℚ) / (2 ^ K : ℚ) = ∑ _n ∈ A, (1 : ℚ) / (2 ^ K : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div]
        have hpt : ∀ n ∈ A, (1 : ℚ) / (2 ^ K : ℚ) ≤ (2 : ℚ) * ((1 : ℚ) / n) := by
          intro n hn
          have hmem := (Finset.mem_filter.mp hn).1
          have hn_pos : 0 < (n : ℚ) := by
            have : 1 ≤ n := (Nat.one_le_two_pow (n := K)).trans (Finset.mem_Ico.mp hmem).1
            exact_mod_cast this
          have hn_ub : (n : ℚ) ≤ 2 * (2 ^ K : ℚ) := by
            have hlt := (Finset.mem_Ico.mp hmem).2
            have hlt' : n ≤ 2 * 2 ^ K := by
              rw [pow_succ'] at hlt
              exact hlt.le
            exact_mod_cast hlt'
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
          linarith
        have hsumA :
            (∑ _n ∈ A, (1 : ℚ) / (2 ^ K : ℚ)) ≤ (2 : ℚ) * ∑ n ∈ A, (1 : ℚ) / n := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hpt
        have hsumB : (∑ n ∈ A, (1 : ℚ) / n) ≤ ∑ n ∈ B, (1 : ℚ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hAB (fun _ _ _ => by positivity)
        rw [hlhs]
        linarith
      rw [Finset.sum_range_succ, hunion, Finset.sum_union hdisj]
      change (∑ j ∈ Finset.range K,
            (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
              (2 ^ j : ℚ)) + (A.card : ℚ) / (2 ^ K : ℚ) ≤
        2 * ((∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K)).filter S, (1 : ℚ) / n) + ∑ n ∈ B, (1 : ℚ) / n)
      linarith
