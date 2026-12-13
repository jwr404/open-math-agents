import OMAReductions.R_oeis_a365259_R2

namespace OeisA365259R2H1

open OMA.S_oeis_a365259

private def EligiblePref (n : ℕ) (prev : ∀ k < n, ℕ) (m : ℕ) : Prop :=
  0 < m ∧
  (∀ i (hi : i < n), 0 < i → prev i hi ≠ m) ∧
  (∀ h : n - 1 < n, 1 < Nat.gcd (prev (n - 1) h) m) ∧
  (∀ i (hi : i < n), 2 ≤ i → i + prev i hi = n → 1 < Nat.gcd (prev i hi) m)

private noncomputable def step (n : ℕ) (prev : ∀ k < n, ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then 2
  else sInf {m : ℕ | EligiblePref n prev m}

private noncomputable def seq : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix step

private lemma seq_eq (n : ℕ) : seq n = step n (fun k _ => seq k) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf step n

private lemma seq_one : seq 1 = 1 := by
  rw [seq_eq]
  simp [step]

private lemma seq_two : seq 2 = 2 := by
  rw [seq_eq]
  simp [step]

private lemma eligiblePref_iff {n m : ℕ} (hn : 3 ≤ n) :
    EligiblePref n (fun k _ => seq k) m ↔ Eligible seq n m := by
  simp only [EligiblePref, Eligible]
  constructor
  · rintro ⟨hm, h1, h2, h3⟩
    refine ⟨hm, fun i hi hin => h1 i hin hi, h2 (by omega), fun i hi hin hsum => h3 i hin hi hsum⟩
  · rintro ⟨hm, h1, h2, h3⟩
    refine ⟨hm, fun i hin hi => h1 i hi hin, fun _ => h2, fun i hin hi hsum => h3 i hi hin hsum⟩

private lemma seq_eq_sInf {n : ℕ} (hn : 3 ≤ n) :
    seq n = sInf {m : ℕ | Eligible seq n m} := by
  rw [seq_eq, step]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  rw [if_neg h0, if_neg h1, if_neg h2]
  congr 1
  ext m
  exact eligiblePref_iff hn

private lemma seq_inv (n : ℕ) :
    (2 ≤ n → 1 < seq n) ∧ (3 ≤ n → ({m : ℕ | Eligible seq n m}).Nonempty) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n < 2
    · exact ⟨fun h => by omega, fun h => by omega⟩
    · by_cases h2 : n = 2
      · subst h2
        exact ⟨fun _ => by rw [seq_two]; omega, fun h => by omega⟩
      · have hn3 : 3 ≤ n := by omega
        have hgt1 : ∀ i ∈ Finset.Ico 2 n, 1 < seq i := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          exact (ih i hi.2).1 hi.1
        let P : ℕ := ∏ i ∈ Finset.Ico 2 n, seq i
        have hPpos : 0 < P :=
          Finset.prod_pos fun i hi => lt_trans Nat.zero_lt_one (hgt1 i hi)
        have hPdvd : ∀ i ∈ Finset.Ico 2 n, seq i ∣ P :=
          fun i hi => Finset.dvd_prod_of_mem _ hi
        let M : ℕ := (Finset.range n).sup seq + 1
        have hMpos : 0 < M := Nat.succ_pos _
        have hltM : ∀ i < n, seq i < M := fun i hi =>
          Nat.lt_succ_of_le (Finset.le_sup (f := seq) (Finset.mem_range.mpr hi))
        let m : ℕ := M * P
        have hmpos : 0 < m := Nat.mul_pos hMpos hPpos
        have hmne : ∀ i, 0 < i → i < n → seq i ≠ m := by
          intro i _ hi hmeq
          have h1 : seq i < M := hltM i hi
          have h2 : M ≤ M * P := Nat.le_mul_of_pos_right M hPpos
          omega
        have hmgcd_prev : 1 < Nat.gcd (seq (n - 1)) m := by
          have hmem : n - 1 ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hdvd : seq (n - 1) ∣ m := dvd_mul_of_dvd_right (hPdvd (n - 1) hmem) M
          rw [Nat.gcd_eq_left hdvd]
          exact hgt1 (n - 1) hmem
        have hmgcd_queue : ∀ i, 2 ≤ i → i < n → i + seq i = n → 1 < Nat.gcd (seq i) m := by
          intro i hi2 hin _
          have hmem : i ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨hi2, hin⟩
          have hdvd : seq i ∣ m := dvd_mul_of_dvd_right (hPdvd i hmem) M
          rw [Nat.gcd_eq_left hdvd]
          exact hgt1 i hmem
        have hne : ({m : ℕ | Eligible seq n m}).Nonempty :=
          ⟨m, hmpos, hmne, hmgcd_prev, hmgcd_queue⟩
        have helig : Eligible seq n (seq n) := by
          rw [seq_eq_sInf hn3]
          exact Nat.sInf_mem hne
        have hseq_gt1 : 1 < seq n := by
          have hpos := helig.1
          have hne1 : seq 1 ≠ seq n := helig.2.1 1 (by omega) (by omega)
          rw [seq_one] at hne1
          omega
        exact ⟨fun _ => hseq_gt1, fun _ => hne⟩

end OeisA365259R2H1

theorem OMA.solution : OMA.R_oeis_a365259_R2.H1 := by
  refine ⟨OeisA365259R2H1.seq, OeisA365259R2H1.seq_one, OeisA365259R2H1.seq_two, ?_⟩
  intro n hn
  rw [OeisA365259R2H1.seq_eq_sInf hn]
  exact ⟨Nat.sInf_mem ((OeisA365259R2H1.seq_inv n).2 hn), fun m hm => Nat.sInf_le hm⟩
