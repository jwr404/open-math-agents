import OMAReductions.R_oeis_a377175_R1

namespace OMA.P_oeis_a377175_R1_H2

open Filter

private lemma pow_card_primeFactors_le {m : ℕ} (hm : m ≠ 0) :
    2 ^ m.primeFactors.card ≤ m := by
  calc 2 ^ m.primeFactors.card
      = ∏ _p ∈ m.primeFactors, 2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private def diffNat (k : ℕ) : ℕ :=
  ((-5 : ℤ) ^ k - (2 : ℤ) ^ k).natAbs

private lemma diffNat_ne_zero {k : ℕ} (hk : 0 < k) : diffNat k ≠ 0 := by
  intro h
  have h1 : (-5 : ℤ) ^ k = (2 : ℤ) ^ k := sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)
  have h2 : ((-5 : ℤ) ^ k).natAbs = ((2 : ℤ) ^ k).natAbs := congrArg Int.natAbs h1
  simp only [Int.natAbs_pow] at h2
  have h5abs : ((-5 : ℤ).natAbs) = 5 := by decide
  have h2abs : ((2 : ℤ).natAbs) = 2 := by decide
  rw [h5abs, h2abs] at h2
  have hlt : 2 ^ k < 5 ^ k := Nat.pow_lt_pow_left (by decide : 2 < 5) hk.ne'
  omega

private lemma diffNat_le_pow (k : ℕ) : diffNat k ≤ 2 ^ (3 * k + 1) := by
  have h1 : diffNat k ≤ ((-5 : ℤ) ^ k).natAbs + ((2 : ℤ) ^ k).natAbs :=
    Int.natAbs_sub_le _ _
  simp only [Int.natAbs_pow] at h1
  have h5abs : ((-5 : ℤ).natAbs) = 5 := by decide
  have h2abs : ((2 : ℤ).natAbs) = 2 := by decide
  rw [h5abs, h2abs] at h1
  have h5 : 5 ^ k ≤ 2 ^ (3 * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 5 ≤ 2 ^ 3) k
  have h2 : 2 ^ k ≤ 2 ^ (3 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [pow_succ]
  omega

private lemma card_primeFactors_diffNat_le {k : ℕ} (hk : 0 < k) :
    (diffNat k).primeFactors.card ≤ 3 * k + 1 := by
  have hpow : 2 ^ (diffNat k).primeFactors.card ≤ 2 ^ (3 * k + 1) :=
    (pow_card_primeFactors_le (diffNat_ne_zero hk)).trans (diffNat_le_pow k)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

private lemma mem_primeFactors_diffNat {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hpow : (-5 : ZMod p) ^ k = 2 ^ k) : p ∈ (diffNat k).primeFactors := by
  let z : ℤ := (-5 : ℤ) ^ k - (2 : ℤ) ^ k
  have hz0 : (z : ZMod p) = 0 := by
    dsimp only [z]
    push_cast
    rw [hpow, sub_self]
  have hdvd_int : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz0
  have hdvd : p ∣ diffNat k := Int.natCast_dvd.mp hdvd_int
  exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, diffNat_ne_zero hk⟩

private lemma ncard_short_le (N : ℕ) :
    {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ (Nat.primeCounting N).sqrt.sqrt ∧
      (-5 : ZMod p) ^ k = 2 ^ k}.ncard ≤ 4 * (Nat.primeCounting N).sqrt := by
  let K : ℕ := (Nat.primeCounting N).sqrt.sqrt
  let S : Set ℕ := {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ K ∧
    (-5 : ZMod p) ^ k = 2 ^ k}
  let T : Finset ℕ := (Finset.Icc 1 K).biUnion (fun k => (diffNat k).primeFactors)
  have hsub : S ⊆ (T : Set ℕ) := by
    rintro p ⟨_, hp, k, hk0, hkK, hpow⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk0, hkK⟩,
        mem_primeFactors_diffNat hp hk0 hpow⟩)
  have hcard1 : S.ncard ≤ T.card := by
    calc S.ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
  have hcard2 : T.card ≤ 4 * (Nat.primeCounting N).sqrt := by
    calc T.card
        ≤ ∑ k ∈ Finset.Icc 1 K, (diffNat k).primeFactors.card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.Icc 1 K, (4 * K) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkK := (Finset.mem_Icc.mp hk).2
          exact (card_primeFactors_diffNat_le hk1).trans (by omega)
      _ = K * (4 * K) := by simp [Finset.sum_const, Nat.card_Icc]
      _ = 4 * (K * K) := by ring
      _ ≤ 4 * (Nat.primeCounting N).sqrt := Nat.mul_le_mul_left 4 (Nat.sqrt_le _)
  exact hcard1.trans hcard2

private lemma tendsto_primeCounting_atTop : Tendsto Nat.primeCounting atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro m
  refine ⟨Nat.nth Nat.Prime m, fun N hN => ?_⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsub : (Finset.range m).image (Nat.nth Nat.Prime) ⊆
      (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hmono hi).le.trans hN)), Nat.prime_nth_prime i⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range] at hle
  have hcnt : ((Finset.range (N + 1)).filter Nat.Prime).card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact hcnt ▸ hle

theorem main_aux : OMA.R_oeis_a377175_R1.H2 := by
  unfold OMA.R_oeis_a377175_R1.H2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : ℕ := Nat.ceil (4 / ε) + 1
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hBε : 4 < ε * (B : ℝ) := by
    have hlt : 4 / ε < (B : ℝ) := by
      have hceil : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil (4 / ε)
      dsimp [B]
      push_cast
      linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hlt
  filter_upwards [tendsto_primeCounting_atTop.eventually_ge_atTop (B ^ 2)] with N hP
  let P : ℕ := Nat.primeCounting N
  change B ^ 2 ≤ P at hP
  have hPpos : 0 < P := lt_of_lt_of_le (pow_pos (by omega : 0 < B) 2) hP
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hB_sqrt : B ≤ P.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hP)
  have hsqrt_B : P.sqrt * B ≤ P := (Nat.mul_le_mul_left P.sqrt hB_sqrt).trans (Nat.sqrt_le P)
  have hncard := ncard_short_le N
  have hmul_nat :
      {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ P.sqrt.sqrt ∧
        (-5 : ZMod p) ^ k = 2 ^ k}.ncard * B ≤ 4 * P := by
    calc {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ P.sqrt.sqrt ∧
          (-5 : ZMod p) ^ k = 2 ^ k}.ncard * B
        ≤ (4 * P.sqrt) * B := Nat.mul_le_mul_right B hncard
      _ = 4 * (P.sqrt * B) := by ring
      _ ≤ 4 * P := Nat.mul_le_mul_left 4 hsqrt_B
  have hratio_le :
      ({p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ P.sqrt.sqrt ∧
        (-5 : ZMod p) ^ k = 2 ^ k}.ncard : ℝ) / (P : ℝ) ≤ 4 / (B : ℝ) := by
    rw [div_le_div_iff₀ hPR hBpos]
    exact_mod_cast hmul_nat
  have hratio_lt :
      ({p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ P.sqrt.sqrt ∧
        (-5 : ZMod p) ^ k = 2 ^ k}.ncard : ℝ) / (P : ℝ) < ε :=
    lt_of_le_of_lt hratio_le ((div_lt_iff₀ hBpos).mpr hBε)
  have hratio_nn :
      0 ≤ ({p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ P.sqrt.sqrt ∧
        (-5 : ZMod p) ^ k = 2 ^ k}.ncard : ℝ) / (P : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
  exact hratio_lt

end OMA.P_oeis_a377175_R1_H2

theorem OMA.solution : OMA.R_oeis_a377175_R1.H2 :=
  OMA.P_oeis_a377175_R1_H2.main_aux
