import OMAReductions.R_mo_94765_R4

namespace OMA_mo_94765_R4_H1

open OMA.S_mo_94765

section DigitSumHelpers

lemma digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum]

lemma digitSum_of_lt {d : ℕ} (hd : d < 10) : digitSum d = d := by
  by_cases h0 : d = 0
  · subst h0; simp [digitSum]
  · simp [digitSum, Nat.digits_of_lt 10 d h0 hd]

lemma digitSum_add_ten_mul {d m : ℕ} (hd : d < 10) :
    digitSum (d + 10 * m) = d + digitSum m := by
  by_cases h0 : d = 0 ∧ m = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [digitSum]
  · have hdm : d ≠ 0 ∨ m ≠ 0 := not_and_or.mp h0
    simp only [digitSum, Nat.digits_add 10 (by omega) d m hd hdm, List.sum_cons]

lemma digitSum_add_pow_ten_mul {r m k : ℕ} (hr : r < 10 ^ k) :
    digitSum (r + 10 ^ k * m) = digitSum r + digitSum m := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hr
    subst hr
    simp [digitSum_zero]
  | succ k ih =>
    have hsplit_r : r = r % 10 + 10 * (r / 10) := by omega
    have hsplit : r + 10 ^ (k + 1) * m = r % 10 + 10 * (r / 10 + 10 ^ k * m) := by
      rw [pow_succ]
      conv_lhs => rw [hsplit_r]
      ring
    have hrdiv : r / 10 < 10 ^ k := by
      rw [pow_succ'] at hr
      omega
    rw [hsplit, digitSum_add_ten_mul (Nat.mod_lt r (by omega)), ih hrdiv,
      ← Nat.add_assoc, ← digitSum_add_ten_mul (Nat.mod_lt r (by omega)), ← hsplit_r]

lemma digitSum_mul_pow_ten (m k : ℕ) : digitSum (10 ^ k * m) = digitSum m := by
  have h := digitSum_add_pow_ten_mul (r := 0) (m := m) (k := k) (pow_pos (by omega) k)
  simpa [digitSum_zero] using h

lemma digitSum_complement {u v k : ℕ} (h : u + v = 10 ^ k - 1) :
    digitSum u + digitSum v = 9 * k := by
  induction k generalizing u v with
  | zero =>
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst hu hv
    simp [digitSum_zero]
  | succ k ih =>
    have hp10 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    have hmod_le : u % 10 + v % 10 ≤ 18 := by omega
    have hdecomp : (u % 10 + v % 10) + 10 * (u / 10 + v / 10) = 9 + 10 * (10 ^ k - 1) := by
      have hpow : 10 ^ (k + 1) - 1 = 9 + 10 * (10 ^ k - 1) := by
        rw [pow_succ']
        omega
      omega
    have hmod9 : u % 10 + v % 10 = 9 := by omega
    have hdiv : u / 10 + v / 10 = 10 ^ k - 1 := by omega
    have hu_eq : u = u % 10 + 10 * (u / 10) := by omega
    have hv_eq : v = v % 10 + 10 * (v / 10) := by omega
    rw [hu_eq, hv_eq, digitSum_add_ten_mul (Nat.mod_lt u (by omega)),
      digitSum_add_ten_mul (Nat.mod_lt v (by omega))]
    have hih := ih hdiv
    omega

lemma digitSum_pred_of_mod_ten_pos {m : ℕ} (h : 0 < m % 10) :
    digitSum (m - 1) + 1 = digitSum m := by
  have hm_eq : m = m % 10 + 10 * (m / 10) := by omega
  have hp_eq : m - 1 = (m % 10 - 1) + 10 * (m / 10) := by omega
  have hm10 : m % 10 < 10 := Nat.mod_lt m (by omega)
  conv_lhs => rw [hp_eq, digitSum_add_ten_mul (by omega : m % 10 - 1 < 10)]
  conv_rhs => rw [hm_eq, digitSum_add_ten_mul hm10]
  omega

end DigitSumHelpers

section CarryLemmas

lemma filter_range_succ_card (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (N + 1)).filter P).card =
      (if P 0 then 1 else 0) + ((Finset.range N).filter fun i => P (i + 1)).card := by
  induction N with
  | zero =>
    by_cases h : P 0 <;> simp [Finset.range_one, Finset.filter_singleton, h]
  | succ N ih =>
    conv_lhs => rw [Finset.range_add_one, Finset.filter_insert]
    conv_rhs => rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hP : P (N + 1)
    · rw [if_pos hP, if_pos hP, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · omega
      · simp
      · simp
    · rw [if_neg hP, if_neg hP, ih]

lemma digitSum_weighted_sum (N c : ℕ) (w : ℕ → ℕ)
    (hc : c ≤ 1) (hw : ∀ i < N, w i ≤ 8 ∨ (10 ≤ w i ∧ w i ≤ 18)) :
    digitSum (c + ∑ i ∈ Finset.range N, w i * 10 ^ i) +
        9 * ((Finset.range N).filter fun i => 10 ≤ w i).card =
      c + ∑ i ∈ Finset.range N, w i := by
  induction N generalizing c w with
  | zero =>
    simp [digitSum_of_lt (by omega : c < 10)]
  | succ N ih =>
    have hpow_sum : ∑ i ∈ Finset.range (N + 1), w i * 10 ^ i =
        w 0 + 10 * ∑ i ∈ Finset.range N, w (i + 1) * 10 ^ i := by
      rw [Finset.sum_range_succ', Nat.add_comm, pow_zero, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
      ring
    have hsum_val : ∑ i ∈ Finset.range (N + 1), w i = w 0 + ∑ i ∈ Finset.range N, w (i + 1) := by
      rw [Finset.sum_range_succ', Nat.add_comm]
    have hcard := filter_range_succ_card N (fun i => 10 ≤ w i)
    have hw_tail : ∀ i < N, w (i + 1) ≤ 8 ∨ (10 ≤ w (i + 1) ∧ w (i + 1) ≤ 18) :=
      fun i hi => hw (i + 1) (Nat.succ_lt_succ hi)
    rcases hw 0 (Nat.succ_pos N) with hw0 | ⟨hw0_lo, hw0_hi⟩
    · have hlt10 : c + w 0 < 10 := by omega
      have hnot : ¬ 10 ≤ w 0 := by omega
      have hih := ih 0 (fun i => w (i + 1)) (by omega) hw_tail
      rw [Nat.zero_add] at hih
      rw [hpow_sum, ← Nat.add_assoc, digitSum_add_ten_mul hlt10, hcard, if_neg hnot, Nat.zero_add,
        hsum_val]
      omega
    · have hlt10 : c + w 0 - 10 < 10 := by omega
      have hsplit : c + (w 0 + 10 * ∑ i ∈ Finset.range N, w (i + 1) * 10 ^ i) =
          (c + w 0 - 10) + 10 * (1 + ∑ i ∈ Finset.range N, w (i + 1) * 10 ^ i) := by
        omega
      have hih := ih 1 (fun i => w (i + 1)) le_rfl hw_tail
      rw [hpow_sum, hsplit, digitSum_add_ten_mul hlt10, hcard, if_pos hw0_lo, hsum_val]
      omega

private lemma sum_shift_helper {A : Finset ℕ} {M d N : ℕ}
    (hM : ∀ u ∈ A, u ≤ M) (hdN : M + d < N) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range N, (if d ≤ i ∧ i - d ∈ A then f i else 0) =
      ∑ u ∈ A, f (u + d) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i - d) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hi.2.2
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    omega
  · intro u hu
    refine ⟨u + d, ?_, Nat.add_sub_cancel u d⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (hM u hu) d) hdN, Nat.le_add_left d u,
      by simpa using hu⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [Nat.sub_add_cancel hi.2.1]

lemma digitSum_binSum {A : Finset ℕ} {M : ℕ} (hM : ∀ u ∈ A, u ≤ M) :
    digitSum (∑ u ∈ A, 10 ^ u) = A.card := by
  let w : ℕ → ℕ := fun i => if i ∈ A then 1 else 0
  have hw : ∀ i < M + 1, w i ≤ 8 ∨ (10 ≤ w i ∧ w i ≤ 18) := fun i _ => by
    left; by_cases hi : i ∈ A <;> simp [w, hi]
  have h1 := digitSum_weighted_sum (M + 1) 0 w (by omega) hw
  have hpow : ∑ i ∈ Finset.range (M + 1), w i * 10 ^ i = ∑ u ∈ A, 10 ^ u := by
    have hs := sum_shift_helper hM (show M + 0 < M + 1 by omega) (fun i => 10 ^ i)
    simp only [Nat.zero_le, Nat.sub_zero, true_and, Nat.add_zero] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [w, hi]
  have hcard : ∑ i ∈ Finset.range (M + 1), w i = A.card := by
    have hs := sum_shift_helper hM (show M + 0 < M + 1 by omega) (fun _ => 1)
    simp only [Nat.zero_le, Nat.sub_zero, true_and, Finset.sum_const, smul_eq_mul, mul_one] at hs
    rw [← hs]
  have hfilt : ((Finset.range (M + 1)).filter fun i => 10 ≤ w i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro _ hge
    by_cases hi : i ∈ A <;> simp [w, hi] at hge
  simp only [Nat.zero_add] at h1
  rw [hpow, hcard, hfilt, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at h1
  exact h1

lemma digitSum_pairShift {A : Finset ℕ} {M : ℕ} (hM : ∀ u ∈ A, u ≤ M) (k : ℕ) :
    digitSum ((5 + 5 * 10 ^ k) * ∑ u ∈ A, 10 ^ u) +
        9 * (A.filter fun u => u + k ∈ A).card =
      10 * A.card := by
  let N := M + k + 1
  let w : ℕ → ℕ := fun i => (if i ∈ A then 5 else 0) + (if k ≤ i ∧ i - k ∈ A then 5 else 0)
  have hw : ∀ i < N, w i ≤ 8 ∨ (10 ≤ w i ∧ w i ≤ 18) := fun i _ => by
    by_cases h1 : i ∈ A <;> by_cases h2 : k ≤ i ∧ i - k ∈ A <;> simp [w, h1, h2]
  have hmain := digitSum_weighted_sum N 0 w (by omega) hw
  have hpow : ∑ i ∈ Finset.range N, w i * 10 ^ i =
      (5 + 5 * 10 ^ k) * ∑ u ∈ A, 10 ^ u := by
    have hs0 := sum_shift_helper hM (show M + 0 < N by omega) (fun i => 5 * 10 ^ i)
    simp only [Nat.zero_le, Nat.sub_zero, true_and, Nat.add_zero] at hs0
    have hsk := sum_shift_helper hM (show M + k < N by omega) (fun i => 5 * 10 ^ i)
    have hrhs0 : ∑ u ∈ A, 5 * 10 ^ u = 5 * ∑ u ∈ A, 10 ^ u := (Finset.mul_sum A _ 5).symm
    have hrhsk : ∑ u ∈ A, 5 * 10 ^ (u + k) = 5 * 10 ^ k * ∑ u ∈ A, 10 ^ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_add, mul_comm (10 ^ u) (10 ^ k), mul_assoc]
    calc
      ∑ i ∈ Finset.range N, w i * 10 ^ i
          = (∑ i ∈ Finset.range N, (if i ∈ A then 5 * 10 ^ i else 0)) +
            (∑ i ∈ Finset.range N, (if k ≤ i ∧ i - k ∈ A then 5 * 10 ^ i else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : i ∈ A <;> by_cases h2 : k ≤ i ∧ i - k ∈ A <;>
              (simp [w, h1, h2]; try ring)
      _ = 5 * ∑ u ∈ A, 10 ^ u + 5 * 10 ^ k * ∑ u ∈ A, 10 ^ u := by rw [hs0, hsk, hrhs0, hrhsk]
      _ = (5 + 5 * 10 ^ k) * ∑ u ∈ A, 10 ^ u := by ring
  have hsum : ∑ i ∈ Finset.range N, w i = 10 * A.card := by
    have hs0 := sum_shift_helper hM (show M + 0 < N by omega) (fun _ => 5)
    simp only [Nat.zero_le, Nat.sub_zero, true_and] at hs0
    have hsk := sum_shift_helper hM (show M + k < N by omega) (fun _ => 5)
    calc
      ∑ i ∈ Finset.range N, w i
          = (∑ i ∈ Finset.range N, (if i ∈ A then 5 else 0)) +
            (∑ i ∈ Finset.range N, (if k ≤ i ∧ i - k ∈ A then 5 else 0)) := by
            rw [← Finset.sum_add_distrib]
      _ = 10 * A.card := by
            rw [hs0, hsk, Finset.sum_const, smul_eq_mul]
            omega
  have hcard : ((Finset.range N).filter fun i => 10 ≤ w i).card =
      (A.filter fun u => u + k ∈ A).card := by
    refine Finset.card_bij (fun i _ => i - k) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have h1 : i ∈ A := by
        by_contra h
        by_cases h2 : k ≤ i ∧ i - k ∈ A <;> simp [w, h, h2] at hi
      have h2 : k ≤ i ∧ i - k ∈ A := by
        by_contra h
        simp [w, h1, h] at hi
      exact ⟨h2.2, by simpa [Nat.sub_add_cancel h2.1] using h1⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have h1 : k ≤ i₁ := by
        by_contra hk1
        by_cases ha1 : i₁ ∈ A <;> simp [w, ha1, hk1] at hi₁
      have h2 : k ≤ i₂ := by
        by_contra hk2
        by_cases ha2 : i₂ ∈ A <;> simp [w, ha2, hk2] at hi₂
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨u + k, ⟨lt_of_le_of_lt (Nat.add_le_add_right (hM u hu.1) k) (by omega), ?_⟩,
        Nat.add_sub_cancel u k⟩
      simp [w, hu.2, Nat.le_add_left k u, hu.1]
  simp only [Nat.zero_add] at hmain
  rw [hpow, hsum, hcard] at hmain
  exact hmain

lemma digitSum_tripleShift {A : Finset ℕ} {M k ℓ : ℕ}
    (hM : ∀ u ∈ A, u ≤ M) (hk : 0 < k) (hkl : k < ℓ) :
    digitSum ((4 + 4 * 10 ^ k + 4 * 10 ^ ℓ) * ∑ u ∈ A, 10 ^ u) +
        9 * (A.filter fun u => u + (ℓ - k) ∈ A ∧ u + ℓ ∈ A).card =
      12 * A.card := by
  let N := M + ℓ + 1
  let w : ℕ → ℕ := fun i =>
    (if i ∈ A then 4 else 0) +
    (if k ≤ i ∧ i - k ∈ A then 4 else 0) +
    (if ℓ ≤ i ∧ i - ℓ ∈ A then 4 else 0)
  have hw : ∀ i < N, w i ≤ 8 ∨ (10 ≤ w i ∧ w i ≤ 18) := fun i _ => by
    by_cases h1 : i ∈ A <;>
    by_cases h2 : k ≤ i ∧ i - k ∈ A <;>
    by_cases h3 : ℓ ≤ i ∧ i - ℓ ∈ A <;>
    simp [w, h1, h2, h3]
  have hmain := digitSum_weighted_sum N 0 w (by omega) hw
  have hpow : ∑ i ∈ Finset.range N, w i * 10 ^ i =
      (4 + 4 * 10 ^ k + 4 * 10 ^ ℓ) * ∑ u ∈ A, 10 ^ u := by
    have hs0 := sum_shift_helper hM (show M + 0 < N by omega) (fun i => 4 * 10 ^ i)
    simp only [Nat.zero_le, Nat.sub_zero, true_and, Nat.add_zero] at hs0
    have hsk := sum_shift_helper hM (show M + k < N by omega) (fun i => 4 * 10 ^ i)
    have hsℓ := sum_shift_helper hM (show M + ℓ < N by omega) (fun i => 4 * 10 ^ i)
    have hr0 : ∑ u ∈ A, 4 * 10 ^ u = 4 * ∑ u ∈ A, 10 ^ u := (Finset.mul_sum A _ 4).symm
    have hrk : ∑ u ∈ A, 4 * 10 ^ (u + k) = 4 * 10 ^ k * ∑ u ∈ A, 10 ^ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_add, mul_comm (10 ^ u) (10 ^ k), mul_assoc]
    have hrℓ : ∑ u ∈ A, 4 * 10 ^ (u + ℓ) = 4 * 10 ^ ℓ * ∑ u ∈ A, 10 ^ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_add, mul_comm (10 ^ u) (10 ^ ℓ), mul_assoc]
    calc
      ∑ i ∈ Finset.range N, w i * 10 ^ i
          = (∑ i ∈ Finset.range N, (if i ∈ A then 4 * 10 ^ i else 0)) +
            (∑ i ∈ Finset.range N, (if k ≤ i ∧ i - k ∈ A then 4 * 10 ^ i else 0)) +
            (∑ i ∈ Finset.range N, (if ℓ ≤ i ∧ i - ℓ ∈ A then 4 * 10 ^ i else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : i ∈ A <;>
            by_cases h2 : k ≤ i ∧ i - k ∈ A <;>
            by_cases h3 : ℓ ≤ i ∧ i - ℓ ∈ A <;>
            (simp [w, h1, h2, h3]; try ring)
      _ = 4 * ∑ u ∈ A, 10 ^ u + 4 * 10 ^ k * ∑ u ∈ A, 10 ^ u + 4 * 10 ^ ℓ * ∑ u ∈ A, 10 ^ u := by
            rw [hs0, hsk, hsℓ, hr0, hrk, hrℓ]
      _ = (4 + 4 * 10 ^ k + 4 * 10 ^ ℓ) * ∑ u ∈ A, 10 ^ u := by ring
  have hsum : ∑ i ∈ Finset.range N, w i = 12 * A.card := by
    have hs0 := sum_shift_helper hM (show M + 0 < N by omega) (fun _ => 4)
    simp only [Nat.zero_le, Nat.sub_zero, true_and] at hs0
    have hsk := sum_shift_helper hM (show M + k < N by omega) (fun _ => 4)
    have hsℓ := sum_shift_helper hM (show M + ℓ < N by omega) (fun _ => 4)
    calc
      ∑ i ∈ Finset.range N, w i
          = (∑ i ∈ Finset.range N, (if i ∈ A then 4 else 0)) +
            (∑ i ∈ Finset.range N, (if k ≤ i ∧ i - k ∈ A then 4 else 0)) +
            (∑ i ∈ Finset.range N, (if ℓ ≤ i ∧ i - ℓ ∈ A then 4 else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = 12 * A.card := by
            rw [hs0, hsk, hsℓ, Finset.sum_const, smul_eq_mul]
            omega
  have hcard : ((Finset.range N).filter fun i => 10 ≤ w i).card =
      (A.filter fun u => u + (ℓ - k) ∈ A ∧ u + ℓ ∈ A).card := by
    refine Finset.card_bij (fun i _ => i - ℓ) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have h1 : i ∈ A := by
        by_contra h
        by_cases h2 : k ≤ i ∧ i - k ∈ A <;> by_cases h3 : ℓ ≤ i ∧ i - ℓ ∈ A <;>
          simp [w, h, h2, h3] at hi
      have h2 : k ≤ i ∧ i - k ∈ A := by
        by_contra h
        by_cases h3 : ℓ ≤ i ∧ i - ℓ ∈ A <;> simp [w, h1, h, h3] at hi
      have h3 : ℓ ≤ i ∧ i - ℓ ∈ A := by
        by_contra h
        simp [w, h1, h2, h] at hi
      have hsub : i - ℓ + (ℓ - k) = i - k := by omega
      have hadd : i - ℓ + ℓ = i := by omega
      exact ⟨h3.2, hsub ▸ h2.2, hadd.symm ▸ h1⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have h3₁ : ℓ ≤ i₁ := by
        by_contra h3
        by_cases h1 : i₁ ∈ A <;> by_cases h2 : k ≤ i₁ ∧ i₁ - k ∈ A <;> simp [w, h1, h2, h3] at hi₁
      have h3₂ : ℓ ≤ i₂ := by
        by_contra h3
        by_cases h1 : i₂ ∈ A <;> by_cases h2 : k ≤ i₂ ∧ i₂ - k ∈ A <;> simp [w, h1, h2, h3] at hi₂
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨u + ℓ, ⟨lt_of_le_of_lt (Nat.add_le_add_right (hM u hu.1) ℓ) (by omega), ?_⟩,
        Nat.add_sub_cancel u ℓ⟩
      have h1 : u + ℓ ∈ A := hu.2.2
      have h2k : k ≤ u + ℓ := by omega
      have h2m : u + ℓ - k ∈ A := by
        have : u + ℓ - k = u + (ℓ - k) := by omega
        rw [this]
        exact hu.2.1
      have h3l : ℓ ≤ u + ℓ := Nat.le_add_left ℓ u
      have h3m : u ∈ A := hu.1
      simp [w, h1, h2k, h2m, h3l, h3m]
  simp only [Nat.zero_add] at hmain
  rw [hpow, hsum, hcard] at hmain
  exact hmain

end CarryLemmas

section NineMultiplier

lemma nine_mul_sum_range_add_one (M : ℕ) :
    9 * ∑ i ∈ Finset.range M, 10 ^ i + 1 = 10 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    omega

lemma binSum_lt_pow_ten {A : Finset ℕ} {M : ℕ} (hA : ∀ i ∈ A, i < M) :
    ∑ i ∈ A, 10 ^ i < 10 ^ M := by
  have hsub : A ⊆ Finset.range M := fun i hi => Finset.mem_range.mpr (hA i hi)
  have hle : ∑ i ∈ A, 10 ^ i ≤ ∑ i ∈ Finset.range M, 10 ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have h9 := nine_mul_sum_range_add_one M
  omega

lemma digitSum_pow_sub_one_of_lt {x M : ℕ} (hx1 : 1 ≤ x) (hxM : x < 10 ^ M) :
    digitSum ((10 ^ M - 1) * x) = 9 * M := by
  have hid : (10 ^ M - 1) * x = (10 ^ M - x) + 10 ^ M * (x - 1) := by
    have hpow : 1 ≤ 10 ^ M := Nat.one_le_pow M 10 (by omega)
    zify [hpow, hx1, le_of_lt hxM]
    ring
  have hlt : 10 ^ M - x < 10 ^ M := by omega
  have hcomp : (10 ^ M - x) + (x - 1) = 10 ^ M - 1 := by omega
  rw [hid, digitSum_add_pow_ten_mul hlt, digitSum_complement hcomp]

lemma digitSum_pow_sub_one_of_mem_max {A : Finset ℕ} {M : ℕ}
    (hM : 1 ≤ M) (h0 : 0 ∈ A) (hM_mem : M ∈ A) (hle : ∀ i ∈ A, i ≤ M) :
    let hA'ne : (A.erase 0).Nonempty := ⟨M, Finset.mem_erase.mpr ⟨by omega, hM_mem⟩⟩
    digitSum ((10 ^ M - 1) * ∑ i ∈ A, 10 ^ i) = 9 * (M + (A.erase 0).min' hA'ne) := by
  intro hA'ne
  set s₁ := (A.erase 0).min' hA'ne
  have hs₁_mem' : s₁ ∈ A.erase 0 := Finset.min'_mem (A.erase 0) hA'ne
  have hs₁_ne0 : s₁ ≠ 0 := (Finset.mem_erase.mp hs₁_mem').1
  have hs₁_mem : s₁ ∈ A := (Finset.mem_erase.mp hs₁_mem').2
  have hs₁_pos : 1 ≤ s₁ := Nat.pos_of_ne_zero hs₁_ne0
  have hs₁_le : s₁ ≤ M := hle s₁ hs₁_mem
  let y := ∑ i ∈ A.erase M, 10 ^ i
  have hsplit_A : ∑ i ∈ A, 10 ^ i = 10 ^ M + y := by
    rw [← Finset.add_sum_erase A (fun i => 10 ^ i) hM_mem]
  have h0_mem_y : 0 ∈ A.erase M := Finset.mem_erase.mpr ⟨by omega, h0⟩
  have hy_ge1 : 1 ≤ y := by
    calc
      1 = 10 ^ 0 := by simp
      _ ≤ y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0_mem_y
  have hy_lt : y < 10 ^ M := by
    refine binSum_lt_pow_ten fun i hi => ?_
    obtain ⟨hne, hiA⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i hiA) hne
  by_cases hsM : s₁ = M
  · have hy_eq1 : y = 1 := by
      have hsub : A.erase M = {0} := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hiM, hiA⟩
          by_contra hi0
          have hiA' : i ∈ A.erase 0 := Finset.mem_erase.mpr ⟨hi0, hiA⟩
          have hle_s1 := Finset.min'_le (A.erase 0) i hiA'
          change s₁ ≤ i at hle_s1
          have := hle i hiA
          omega
        · rintro rfl
          exact ⟨by omega, h0⟩
      simp [y, hsub]
    have hmul : (10 ^ M - 1) * ∑ i ∈ A, 10 ^ i = 10 ^ (2 * M) - 1 := by
      rw [hsplit_A, hy_eq1]
      have hp : 1 ≤ 10 ^ M := Nat.one_le_pow M 10 (by omega)
      have h2p : 1 ≤ 10 ^ (2 * M) := Nat.one_le_pow (2 * M) 10 (by omega)
      zify [hp, h2p]
      rw [show 2 * M = M + M by omega, pow_add]
      ring
    have hcomp := digitSum_complement (u := 0) (v := 10 ^ (2 * M) - 1) (k := 2 * M) (by simp)
    rw [digitSum_zero, Nat.zero_add] at hcomp
    rw [hmul, hcomp]
    omega
  · have hs₁_lt : s₁ < M := lt_of_le_of_ne hs₁_le hsM
    let B := (A.erase M).erase 0
    let z := ∑ i ∈ B, 10 ^ (i - s₁)
    have hB_s1 : s₁ ∈ B := Finset.mem_erase.mpr ⟨hs₁_ne0, Finset.mem_erase.mpr ⟨hsM, hs₁_mem⟩⟩
    have hB_ge : ∀ i ∈ B, s₁ ≤ i := fun i hi => by
      have hi' : i ∈ A.erase 0 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2⟩
      exact Finset.min'_le (A.erase 0) i hi'
    have hy_decomp : y = 1 + 10 ^ s₁ * z := by
      have h0er : 0 ∈ A.erase M := h0_mem_y
      have hy0 : y = 1 + ∑ i ∈ B, 10 ^ i := by
        have h := (Finset.add_sum_erase (A.erase M) (fun i => 10 ^ i) h0er).symm
        simpa [y, B] using h
      rw [hy0]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← pow_add, Nat.add_sub_cancel' (hB_ge i hi)]
    have hz_mod : z % 10 = 1 := by
      have hzsplit : z = 10 ^ (s₁ - s₁) + ∑ i ∈ B.erase s₁, 10 ^ (i - s₁) :=
        (Finset.add_sum_erase B (fun i => 10 ^ (i - s₁)) hB_s1).symm
      rw [Nat.sub_self, pow_zero] at hzsplit
      have hdvd : 10 ∣ ∑ i ∈ B.erase s₁, 10 ^ (i - s₁) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hne : i ≠ s₁ := (Finset.mem_erase.mp hi).1
        have hge := hB_ge i (Finset.mem_erase.mp hi).2
        have hpos : 1 ≤ i - s₁ := by omega
        exact dvd_pow_self 10 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      rw [hzsplit, hq]
      omega
    have hz_pos : 1 ≤ z := by omega
    have hz_lt : z < 10 ^ (M - s₁) := by
      have h1 : 10 ^ s₁ * z < 10 ^ M := by omega
      have h2 : 10 ^ M = 10 ^ s₁ * 10 ^ (M - s₁) := by
        rw [← pow_add, Nat.add_sub_cancel' hs₁_le]
      rw [h2] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hmul_id : (10 ^ M - 1) * ∑ i ∈ A, 10 ^ i =
        (10 ^ (M + s₁) - y) + 10 ^ (M + s₁) * ((z - 1) + 10 ^ (M - s₁) * 1) := by
      rw [hsplit_A]
      have hpow_M : 1 ≤ 10 ^ M := Nat.one_le_pow M 10 (by omega)
      have hpow_Ms : 1 ≤ 10 ^ (M + s₁) := Nat.one_le_pow (M + s₁) 10 (by omega)
      have hy_le_Ms : y ≤ 10 ^ (M + s₁) := by
        have h1 : 10 ^ M ≤ 10 ^ (M + s₁) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      zify [hpow_M, hz_pos, hy_le_Ms]
      have hp2 : (10 : ℤ) ^ (M + s₁) = (10 : ℤ) ^ M * (10 : ℤ) ^ s₁ := pow_add 10 M s₁
      have hp1 : (10 : ℤ) ^ (M + s₁) * (10 : ℤ) ^ (M - s₁) = (10 : ℤ) ^ M * (10 : ℤ) ^ M := by
        rw [← pow_add, show M + s₁ + (M - s₁) = M + M by omega, pow_add]
      have hy_eq : (y : ℤ) = 1 + (10 : ℤ) ^ s₁ * (z : ℤ) := by
        zify at hy_decomp
        exact hy_decomp
      calc
        ((10 : ℤ) ^ M - 1) * ((10 : ℤ) ^ M + (y : ℤ))
            = (10 : ℤ) ^ M * (10 : ℤ) ^ M + (10 : ℤ) ^ M * (10 : ℤ) ^ s₁ * (z : ℤ) -
                (10 : ℤ) ^ s₁ * (z : ℤ) - 1 := by
              rw [hy_eq]
              ring
        _ = ((10 : ℤ) ^ (M + s₁) - (y : ℤ)) +
              (10 : ℤ) ^ (M + s₁) * (((z : ℤ) - 1) + (10 : ℤ) ^ (M - s₁) * 1) := by
              rw [mul_add, mul_one, hp1, hp2, hy_eq]
              ring
    have hy_lt_Ms : 10 ^ (M + s₁) - y < 10 ^ (M + s₁) := by
      have hp : 1 ≤ 10 ^ (M + s₁) := Nat.one_le_pow (M + s₁) 10 (by omega)
      omega
    have hz1_lt : z - 1 < 10 ^ (M - s₁) := by omega
    rw [hmul_id, digitSum_add_pow_ten_mul hy_lt_Ms, digitSum_add_pow_ten_mul hz1_lt,
      digitSum_of_lt (by omega : 1 < 10)]
    have hz_pred : digitSum (z - 1) + 1 = digitSum z :=
      digitSum_pred_of_mod_ten_pos (by omega)
    have hz_shift : digitSum z = digitSum (y - 1) := by
      have hy1 : y - 1 = 10 ^ s₁ * z := by omega
      rw [hy1, digitSum_mul_pow_ten]
    have hcomp_Ms : (10 ^ (M + s₁) - y) + (y - 1) = 10 ^ (M + s₁) - 1 := by
      have hy_le_Ms : y ≤ 10 ^ (M + s₁) := by
        have h1 : 10 ^ M ≤ 10 ^ (M + s₁) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    have hcomp := digitSum_complement hcomp_Ms
    omega

end NineMultiplier

section MainProof

theorem binary_distinguished (S T : Finset ℕ) (h0S : 0 ∈ S) (h0T : 0 ∈ T)
    (hab : (∑ i ∈ S, (10 : ℕ) ^ i) < ∑ i ∈ T, (10 : ℕ) ^ i) :
    ∃ n : ℕ, 0 < n ∧ n < ∑ i ∈ T, (10 : ℕ) ^ i ∧
      digitSum (n * ∑ i ∈ S, (10 : ℕ) ^ i) ≠ digitSum (n * ∑ i ∈ T, (10 : ℕ) ^ i) := by
  let a := ∑ i ∈ S, (10 : ℕ) ^ i
  let b := ∑ i ∈ T, (10 : ℕ) ^ i
  by_contra hcon
  push Not at hcon
  have ha_pos : 1 ≤ a := by
    calc
      1 = 10 ^ 0 := by simp
      _ ≤ a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0S
  have hb_ge2 : 2 ≤ b := by omega
  have hTne : T.Nonempty := ⟨0, h0T⟩
  let M := T.max' hTne
  have hM_memT : M ∈ T := Finset.max'_mem T hTne
  have hT_le : ∀ i ∈ T, i ≤ M := fun i hi => Finset.le_max' T i hi
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    have hM_eq0 : M = 0 := by omega
    have hTsub : T ⊆ {0} := fun i hi => by
      have := hT_le i hi
      rw [hM_eq0] at this
      simp only [Finset.mem_singleton]
      omega
    have hb_le1 : b ≤ 1 := by
      calc
        b ≤ ∑ i ∈ ({0} : Finset ℕ), 10 ^ i := Finset.sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => Nat.zero_le _
        _ = 1 := by simp
    omega
  have hb_gt_powM : 10 ^ M < b := by
    have hsub : {0, M} ⊆ T := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have hne : (0 : ℕ) ≠ M := by omega
    calc
      10 ^ M < 10 ^ 0 + 10 ^ M := by simp
      _ = ∑ i ∈ ({0, M} : Finset ℕ), 10 ^ i := by rw [Finset.sum_pair hne]
      _ ≤ b := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hb_lt_powM1 : b < 10 ^ (M + 1) := binSum_lt_pow_ten fun i hi => by
    have := hT_le i hi
    omega
  have hS_le : ∀ i ∈ S, i ≤ M := by
    intro i hiS
    by_contra hgt
    have hi_ge : M + 1 ≤ i := by omega
    have hpow_le : 10 ^ (M + 1) ≤ a := by
      calc
        10 ^ (M + 1) ≤ 10 ^ i := Nat.pow_le_pow_right (by omega) hi_ge
        _ ≤ a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS
    omega
  -- n = 1 gives S.card = T.card
  have hcard_eq : S.card = T.card := by
    have heq1 := hcon 1 (by omega) (by omega)
    simpa [one_mul, digitSum_binSum hS_le, digitSum_binSum hT_le] using heq1
  -- n = 10^M - 1 determines M ∈ S and the smallest positive elements s₁ = t₁
  have hT'ne : (T.erase 0).Nonempty := ⟨M, Finset.mem_erase.mpr ⟨by omega, hM_memT⟩⟩
  let t₁ := (T.erase 0).min' hT'ne
  have ht₁_pos : 1 ≤ t₁ := Nat.pos_of_ne_zero (Finset.mem_erase.mp (Finset.min'_mem _ hT'ne)).1
  have ht₁_le : t₁ ≤ M := hT_le t₁ (Finset.mem_erase.mp (Finset.min'_mem _ hT'ne)).2
  have hn_pow_pos : 0 < 10 ^ M - 1 := by
    have : 10 ^ 1 ≤ 10 ^ M := Nat.pow_le_pow_right (by omega) hM_pos
    omega
  have heq_pow := hcon (10 ^ M - 1) hn_pow_pos (by omega)
  have hT_pow : digitSum ((10 ^ M - 1) * b) = 9 * (M + t₁) :=
    digitSum_pow_sub_one_of_mem_max hM_pos h0T hM_memT hT_le
  have hM_memS : M ∈ S := by
    by_contra hM_notS
    have ha_lt : a < 10 ^ M := binSum_lt_pow_ten fun i hi =>
      lt_of_le_of_ne (hS_le i hi) (fun heq => hM_notS (heq ▸ hi))
    have hS_pow : digitSum ((10 ^ M - 1) * a) = 9 * M :=
      digitSum_pow_sub_one_of_lt ha_pos ha_lt
    rw [hS_pow, hT_pow] at heq_pow
    omega
  have hS'ne : (S.erase 0).Nonempty := ⟨M, Finset.mem_erase.mpr ⟨by omega, hM_memS⟩⟩
  let s₁ := (S.erase 0).min' hS'ne
  have hs₁_eq : s₁ = t₁ := by
    have hS_pow : digitSum ((10 ^ M - 1) * a) = 9 * (M + s₁) :=
      digitSum_pow_sub_one_of_mem_max hM_pos h0S hM_memS hS_le
    rw [hS_pow, hT_pow] at heq_pow
    omega
  have hs₁_lt_M : s₁ < M := by
    by_contra hge
    have hs₁_le : s₁ ≤ M := hS_le s₁ (Finset.mem_erase.mp (Finset.min'_mem _ hS'ne)).2
    have hsM : s₁ = M := by omega
    have htM : t₁ = M := by omega
    have hS0M : S = {0, M} := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hiS
        by_cases hi0 : i = 0
        · exact Or.inl hi0
        · have hi_ge := Finset.min'_le (S.erase 0) i (Finset.mem_erase.mpr ⟨hi0, hiS⟩)
          have hi_le := hS_le i hiS
          change s₁ ≤ i at hi_ge
          right; omega
      · rintro (rfl | rfl) <;> assumption
    have hT0M : T = {0, M} := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hiT
        by_cases hi0 : i = 0
        · exact Or.inl hi0
        · have hi_ge := Finset.min'_le (T.erase 0) i (Finset.mem_erase.mpr ⟨hi0, hiT⟩)
          have hi_le := hT_le i hiT
          change t₁ ≤ i at hi_ge
          right; omega
      · rintro (rfl | rfl) <;> assumption
    have hab_eq : a = b := by simp [a, b, hS0M, hT0M]
    omega
  let ℓ := M - s₁
  have hℓ_pos : 1 ≤ ℓ := by omega
  have hℓ_lt_M : ℓ < M := by omega
  -- Helper: any u in S or T with u + ℓ ≤ M must be 0 or s₁
  have hbound_S : ∀ u ∈ S, u + ℓ ∈ S → u = 0 ∨ u = s₁ := by
    intro u hu hℓu
    have hleM := hS_le (u + ℓ) hℓu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · have hu_ge : s₁ ≤ u := Finset.min'_le (S.erase 0) u (Finset.mem_erase.mpr ⟨hu0, hu⟩)
      right; omega
  have hbound_T : ∀ u ∈ T, u + ℓ ∈ T → u = 0 ∨ u = s₁ := by
    intro u hu hℓu
    have hleM := hT_le (u + ℓ) hℓu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · have hu_ge : t₁ ≤ u := Finset.min'_le (T.erase 0) u (Finset.mem_erase.mpr ⟨hu0, hu⟩)
      right; omega
  have hs₁_memS : s₁ ∈ S := (Finset.mem_erase.mp (Finset.min'_mem _ hS'ne)).2
  have hs₁_memT : s₁ ∈ T := hs₁_eq ▸ (Finset.mem_erase.mp (Finset.min'_mem _ hT'ne)).2
  -- Step 5: n = 5 + 5 * 10^ℓ gives ℓ ∈ S ↔ ℓ ∈ T
  have hℓ_iff : ℓ ∈ S ↔ ℓ ∈ T := by
    have hn_lt : 5 + 5 * 10 ^ ℓ < b := by
      have hpow_le : 10 ^ ℓ ≤ 10 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h10 : 10 ^ M = 10 * 10 ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hM_pos]
      have hltM : 5 + 5 * 10 ^ ℓ < 10 ^ M := by
        have hpos : 10 ≤ 10 ^ (M - 1) := by
          calc
            10 = 10 ^ 1 := by simp
            _ ≤ 10 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact lt_trans hltM hb_gt_powM
    have heq5 := hcon (5 + 5 * 10 ^ ℓ) (by positivity) hn_lt
    have hS5 := digitSum_pairShift hS_le ℓ
    have hT5 := digitSum_pairShift hT_le ℓ
    have hfilter_eq : (S.filter fun u => u + ℓ ∈ S).card = (T.filter fun u => u + ℓ ∈ T).card := by
      change digitSum ((5 + 5 * 10 ^ ℓ) * a) + _ = _ at hS5
      change digitSum ((5 + 5 * 10 ^ ℓ) * b) + _ = _ at hT5
      have hSa : digitSum ((5 + 5 * 10 ^ ℓ) * a) = digitSum ((5 + 5 * 10 ^ ℓ) * b) := heq5
      rw [hSa, hcard_eq] at hS5
      omega
    have hS_cnt : (S.filter fun u => u + ℓ ∈ S).card = 1 + (if ℓ ∈ S then 1 else 0) := by
      have hdisj : s₁ ∉ ({0} : Finset ℕ) := by simp [show s₁ ≠ 0 by omega]
      have hset : S.filter (fun u => u + ℓ ∈ S) = if ℓ ∈ S then insert s₁ {0} else {s₁} := by
        ext u
        simp only [Finset.mem_filter]
        by_cases hℓS : ℓ ∈ S
        · rw [if_pos hℓS]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨hu, huℓ⟩
            rcases hbound_S u hu huℓ with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨hs₁_memS, by simpa [Nat.add_sub_cancel' (le_of_lt hs₁_lt_M), ℓ] using hM_memS⟩
            · exact ⟨h0S, by simpa using hℓS⟩
        · rw [if_neg hℓS]
          simp only [Finset.mem_singleton]
          constructor
          · intro ⟨hu, huℓ⟩
            rcases hbound_S u hu huℓ with rfl | rfl
            · simp at huℓ; exact absurd huℓ hℓS
            · rfl
          · rintro rfl
            exact ⟨hs₁_memS, by simpa [Nat.add_sub_cancel' (le_of_lt hs₁_lt_M), ℓ] using hM_memS⟩
      rw [hset]
      by_cases hℓS : ℓ ∈ S
      · rw [if_pos hℓS, Finset.card_insert_of_notMem hdisj, Finset.card_singleton]; simp [hℓS]
      · rw [if_neg hℓS, Finset.card_singleton]; simp [hℓS]
    have hT_cnt : (T.filter fun u => u + ℓ ∈ T).card = 1 + (if ℓ ∈ T then 1 else 0) := by
      have hdisj : s₁ ∉ ({0} : Finset ℕ) := by simp [show s₁ ≠ 0 by omega]
      have hset : T.filter (fun u => u + ℓ ∈ T) = if ℓ ∈ T then insert s₁ {0} else {s₁} := by
        ext u
        simp only [Finset.mem_filter]
        by_cases hℓT : ℓ ∈ T
        · rw [if_pos hℓT]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨hu, huℓ⟩
            rcases hbound_T u hu huℓ with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨hs₁_memT, by simpa [Nat.add_sub_cancel' (le_of_lt hs₁_lt_M), ℓ] using hM_memT⟩
            · exact ⟨h0T, by simpa using hℓT⟩
        · rw [if_neg hℓT]
          simp only [Finset.mem_singleton]
          constructor
          · intro ⟨hu, huℓ⟩
            rcases hbound_T u hu huℓ with rfl | rfl
            · simp at huℓ; exact absurd huℓ hℓT
            · rfl
          · rintro rfl
            exact ⟨hs₁_memT, by simpa [Nat.add_sub_cancel' (le_of_lt hs₁_lt_M), ℓ] using hM_memT⟩
      rw [hset]
      by_cases hℓT : ℓ ∈ T
      · rw [if_pos hℓT, Finset.card_insert_of_notMem hdisj, Finset.card_singleton]; simp [hℓT]
      · rw [if_neg hℓT, Finset.card_singleton]; simp [hℓT]
    rw [hS_cnt, hT_cnt] at hfilter_eq
    by_cases hℓS : ℓ ∈ S <;> by_cases hℓT : ℓ ∈ T <;> simp_all
  -- Step 6: strong induction on x gives x ∈ S ↔ x ∈ T
  have hmem_eq : ∀ x : ℕ, x ∈ S ↔ x ∈ T := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx0 : x = 0
      · subst hx0; exact ⟨fun _ => h0T, fun _ => h0S⟩
      by_cases hx_lt_s1 : x < s₁
      · constructor
        · intro hxS
          have hge := Finset.min'_le (S.erase 0) x (Finset.mem_erase.mpr ⟨hx0, hxS⟩)
          change s₁ ≤ x at hge
          omega
        · intro hxT
          have hge := Finset.min'_le (T.erase 0) x (Finset.mem_erase.mpr ⟨hx0, hxT⟩)
          change t₁ ≤ x at hge
          omega
      by_cases hx_eq_s1 : x = s₁
      · subst hx_eq_s1; exact ⟨fun _ => hs₁_memT, fun _ => hs₁_memS⟩
      by_cases hx_gt_M : M < x
      · constructor
        · intro hxS; have := hS_le x hxS; omega
        · intro hxT; have := hT_le x hxT; omega
      by_cases hx_eq_M : x = M
      · subst hx_eq_M; exact ⟨fun _ => hM_memT, fun _ => hM_memS⟩
      -- Main case: s₁ < x < M
      have hx_s1_lt : s₁ < x := by omega
      have hx_lt_M : x < M := by omega
      let k := x - s₁
      let k' := ℓ - k
      have hk_pos : 0 < k := by omega
      have hk_lt_ℓ : k < ℓ := by omega
      have hk'_pos : 0 < k' := by omega
      have hk'_lt_ℓ : k' < ℓ := by omega
      have hℓ_sub_k' : ℓ - k' = k := by omega
      have hn4_lt : 4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ < b := by
        have hpow_k' : 10 ^ k' ≤ 10 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_ℓ : 10 ^ ℓ ≤ 10 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h10 : 10 ^ M = 10 * 10 ^ (M - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hM_pos]
        have hpos : 10 ≤ 10 ^ (M - 1) := by
          calc
            10 = 10 ^ 1 := by simp
            _ ≤ 10 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hltM : 4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ < 10 ^ M := by omega
        exact lt_trans hltM hb_gt_powM
      have heq4 := hcon (4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ) (by positivity) hn4_lt
      have hS4 := digitSum_tripleShift hS_le hk'_pos hk'_lt_ℓ
      have hT4 := digitSum_tripleShift hT_le hk'_pos hk'_lt_ℓ
      rw [hℓ_sub_k'] at hS4 hT4
      have hfilt_eq :
          (S.filter fun u => u + k ∈ S ∧ u + ℓ ∈ S).card =
            (T.filter fun u => u + k ∈ T ∧ u + ℓ ∈ T).card := by
        change digitSum ((4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ) * a) + _ = _ at hS4
        change digitSum ((4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ) * b) + _ = _ at hT4
        have hSa : digitSum ((4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ) * a) =
            digitSum ((4 + 4 * 10 ^ k' + 4 * 10 ^ ℓ) * b) := heq4
        rw [hSa, hcard_eq] at hS4
        omega
      have hk_lt_x : k < x := by omega
      have hk_iff : k ∈ S ↔ k ∈ T := ih k hk_lt_x
      have hs1_add_k : s₁ + k = x := by omega
      have hs1_add_ℓ : s₁ + ℓ = M := by omega
      have count_split (A : Finset ℕ) (h0A : 0 ∈ A) (hs1A : s₁ ∈ A) (hMA : M ∈ A)
          (hbd : ∀ u ∈ A, u + ℓ ∈ A → u = 0 ∨ u = s₁) :
          (A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A).card =
            (if x ∈ A then 1 else 0) + (if k ∈ A ∧ ℓ ∈ A then 1 else 0) := by
        have hdisj : (0 : ℕ) ∉ ({s₁} : Finset ℕ) := by simp [show (0 : ℕ) ≠ s₁ by omega]
        have hsum2 : (A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A).card =
            (if 0 ∈ A.filter (fun u => u + k ∈ A ∧ u + ℓ ∈ A) then 1 else 0) +
            (if s₁ ∈ A.filter (fun u => u + k ∈ A ∧ u + ℓ ∈ A) then 1 else 0) := by
          have hs_eq : (A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A) =
              ({0, s₁} : Finset ℕ).filter (fun u => u ∈ A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu; exact ⟨hbd u hu.1 hu.2.2, hu⟩
            · intro ⟨_, hu⟩; exact hu
          conv_lhs => rw [hs_eq, Finset.filter_insert, Finset.filter_singleton]
          by_cases h0f : 0 ∈ A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A <;>
          by_cases hs1f : s₁ ∈ A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A
          · simp [h0f, hs1f, Finset.card_insert_of_notMem hdisj]
          · simp [h0f, hs1f]
          · simp [h0f, hs1f]
          · simp [h0f, hs1f]
        rw [hsum2]
        have h0_mem_f : (0 ∈ A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A) ↔ (k ∈ A ∧ ℓ ∈ A) := by
          simp [Finset.mem_filter, h0A]
        have hs1_mem_f : (s₁ ∈ A.filter fun u => u + k ∈ A ∧ u + ℓ ∈ A) ↔ x ∈ A := by
          simp [Finset.mem_filter, hs1A, hs1_add_k, hs1_add_ℓ, hMA]
        simp only [h0_mem_f, hs1_mem_f]
        omega
      rw [count_split S h0S hs₁_memS hM_memS hbound_S,
          count_split T h0T hs₁_memT hM_memT hbound_T] at hfilt_eq
      have hkl_iff : (k ∈ S ∧ ℓ ∈ S) ↔ (k ∈ T ∧ ℓ ∈ T) := and_congr hk_iff hℓ_iff
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp_all
  have hST : S = T := Finset.ext hmem_eq
  have hab_eq : a = b := by simp [a, b, hST]
  omega

end MainProof

end OMA_mo_94765_R4_H1

theorem OMA.solution : OMA.R_mo_94765_R4.H1 := by
  intro S T h0S h0T hab
  exact OMA_mo_94765_R4_H1.binary_distinguished S T h0S h0T hab
