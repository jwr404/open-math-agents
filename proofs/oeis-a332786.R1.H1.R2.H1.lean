import OMAReductions.R_oeis_a332786_R1_H1_R2

namespace OMA.P_oeis_a332786_R1_H1_R2_H1

open Finset

/-! ### Part A: `ValGe` toolkit on `ℚ` -/

private def ValGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

private lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 :=
  Or.inl rfl

private lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {x : ℚ} (h : k₁ ≤ k₂)
    (hx : ValGe p k₂ x) : ValGe p k₁ x := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (h.trans hx)

private lemma valGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : ValGe p k x) :
    ValGe p k (-x) := by
  rcases hx with rfl | hx
  · simp [ValGe]
  · right
    simpa [padicValRat.neg] using hx

private lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  right
  exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy)

private lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x - y) := by
  rw [sub_eq_add_neg]
  exact valGe_add hx (valGe_neg hy)

private lemma valGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    {k : ℤ} (g : ι → ℚ) (h : ∀ a ∈ s, ValGe p k (g a)) :
    ValGe p k (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ValGe]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valGe_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma valGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : ValGe p k₁ x) (hy : ValGe p k₂ y) : ValGe p (k₁ + k₂) (x * y) := by
  by_cases hxp : x = 0
  · simp [hxp, ValGe]
  by_cases hyp : y = 0
  · simp [hyp, ValGe]
  have hx' : k₁ ≤ padicValRat p x := hx.resolve_left hxp
  have hy' : k₂ ≤ padicValRat p y := hy.resolve_left hyp
  right
  rw [padicValRat.mul hxp hyp]
  omega

private lemma valGe_natCast {p : ℕ} [Fact p.Prime] (m : ℕ) : ValGe p 0 (m : ℚ) := by
  by_cases hm : m = 0
  · simp [hm, ValGe]
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

private lemma valGe_pow_natCast {p : ℕ} [Fact p.Prime] (m k : ℕ) :
    ValGe p 0 ((m : ℚ) ^ k) := by
  simpa using valGe_natCast (p := p) (m ^ k)

private lemma valGe_prime {p : ℕ} [hp : Fact p.Prime] : ValGe p 1 (p : ℚ) := by
  right
  rw [padicValRat.self hp.out.one_lt]

private lemma valGe_pow_prime {p : ℕ} [hp : Fact p.Prime] (e : ℕ) :
    ValGe p e ((p : ℚ) ^ e) := by
  right
  rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]

private lemma valGe_inv_nat_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : ¬ p ∣ m) : ValGe p 0 ((m : ℚ)⁻¹) := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hm]
  simp

private lemma valGe_div_nat_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ} {m : ℕ} {x : ℚ}
    (hm : ¬ p ∣ m) (hx : ValGe p k x) : ValGe p k (x / (m : ℚ)) := by
  rw [div_eq_mul_inv]
  simpa using valGe_mul hx (valGe_inv_nat_of_not_dvd hm)

private lemma valGe_of_mul_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ} {m : ℕ} {x : ℚ}
    (hm : ¬ p ∣ m) (hx : ValGe p k ((m : ℚ) * x)) : ValGe p k x := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have heq : x = (m : ℚ)⁻¹ * ((m : ℚ) * x) := by
    field_simp
  rw [heq]
  simpa using valGe_mul (valGe_inv_nat_of_not_dvd hm) hx

private lemma valGe_prod_sub_one_and_lin {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (g : ι → ℚ) {k : ℤ} (hk : 0 ≤ k)
    (hg : ∀ a ∈ s, ValGe p k (g a)) :
    ValGe p k ((∏ a ∈ s, (1 + g a)) - 1) ∧
      ValGe p (2 * k) ((∏ a ∈ s, (1 + g a)) - (1 + ∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ValGe]
  | insert x s hx ih =>
    have hx_val : ValGe p k (g x) := hg x (Finset.mem_insert_self x s)
    obtain ⟨ih1, ih2⟩ := ih (fun a ha => hg a (Finset.mem_insert_of_mem ha))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    set P : ℚ := ∏ a ∈ s, (1 + g a)
    set S : ℚ := ∑ a ∈ s, g a
    have hmul : ValGe p (2 * k) (g x * (P - 1)) := by
      have := valGe_mul hx_val ih1
      simpa [two_mul] using this
    have hmul_k : ValGe p k (g x * (P - 1)) := valGe_mono (by omega) hmul
    constructor
    · have hid1 : (1 + g x) * P - 1 = (P - 1) + g x + g x * (P - 1) := by ring
      rw [hid1]
      exact valGe_add (valGe_add ih1 hx_val) hmul_k
    · have hid2 : (1 + g x) * P - (1 + (g x + S)) = (P - (1 + S)) + g x * (P - 1) := by ring
      rw [hid2]
      exact valGe_add ih2 hmul

private lemma valGe_prod_approx {p : ℕ} [Fact p.Prime] {k : ℤ} {A A₀ B B₀ : ℚ}
    (hA : ValGe p 0 A) (hAA₀ : ValGe p k (A - A₀))
    (hBB₀ : ValGe p k (B - B₀)) (hB₀ : ValGe p 0 B₀) :
    ValGe p k (A * B - A₀ * B₀) := by
  have hid : A * B - A₀ * B₀ = A * (B - B₀) + (A - A₀) * B₀ := by ring
  rw [hid]
  exact valGe_add (by simpa using valGe_mul hA hBB₀) (by simpa using valGe_mul hAA₀ hB₀)

/-! ### Part B: Binomial and harmonic identities on `ℚ` -/

private lemma sum_choose_odd (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ (Finset.Icc 1 m).filter Odd, (m.choose k : ℚ) = (2 : ℚ) ^ (m - 1) := by
  have hplus : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) = (2 : ℚ) ^ m := by
    have h := add_pow (1 : ℚ) 1 m
    simpa [one_add_one_eq_two] using h.symm
  have hminus : ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * (m.choose k : ℚ) = 0 := by
    have h := add_pow (-1 : ℚ) 1 m
    have hm0 : m ≠ 0 := by omega
    rw [neg_add_cancel, zero_pow hm0] at h
    simpa [mul_comm] using h.symm
  have hdiff :
      ∑ k ∈ Finset.range (m + 1), (1 - (-1 : ℚ) ^ k) * (m.choose k : ℚ) = (2 : ℚ) ^ m := by
    calc
      ∑ k ∈ Finset.range (m + 1), (1 - (-1 : ℚ) ^ k) * (m.choose k : ℚ)
          = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℚ) - (-1 : ℚ) ^ k * (m.choose k : ℚ)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ)) -
            ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * (m.choose k : ℚ) := by
            rw [← Finset.sum_sub_distrib]
      _ = (2 : ℚ) ^ m := by rw [hplus, hminus, sub_zero]
  have hsub : ((Finset.Icc 1 m).filter Odd) ⊆ Finset.range (m + 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  have hfilt :
      ∑ k ∈ Finset.range (m + 1), (1 - (-1 : ℚ) ^ k) * (m.choose k : ℚ) =
        ∑ k ∈ (Finset.Icc 1 m).filter Odd, 2 * (m.choose k : ℚ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkodd : Odd k := (Finset.mem_filter.mp hk).2
      rw [hkodd.neg_one_pow]
      ring
    · intro k hk hnot
      rw [Finset.mem_range] at hk
      have hne : ¬ Odd k := by
        intro hodd
        apply hnot
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.pos_of_ne_zero (by rintro rfl; exact absurd hodd (by decide)), by omega⟩, hodd⟩
      have heven : Even k := Nat.not_odd_iff_even.mp hne
      rw [heven.neg_one_pow]
      ring
  rw [hfilt, ← Finset.mul_sum] at hdiff
  have h2m : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' =>
      simp [pow_succ']
  rw [h2m] at hdiff
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hdiff

private lemma sum_two_pow_div_eq_choose_odd (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (2 : ℚ) ^ (j - 1) / j =
      ∑ k ∈ (Finset.Icc 1 m).filter Odd, (m.choose k : ℚ) / k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have hsub : ((Finset.Icc 1 m).filter Odd) ⊆ (Finset.Icc 1 (m + 1)).filter Odd := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
    have hext :
        ∑ k ∈ (Finset.Icc 1 m).filter Odd, (m.choose k : ℚ) / k =
          ∑ k ∈ (Finset.Icc 1 (m + 1)).filter Odd, (m.choose k : ℚ) / k := by
      refine Finset.sum_subset hsub fun k hk hnot => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hkm : k = m + 1 := by
        by_contra hne
        apply hnot
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
      rw [hkm, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp
    have hdiff :
        ∑ k ∈ (Finset.Icc 1 (m + 1)).filter Odd, ((m + 1).choose k : ℚ) / k -
          ∑ k ∈ (Finset.Icc 1 (m + 1)).filter Odd, (m.choose k : ℚ) / k =
          (2 : ℚ) ^ m / (m + 1 : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm :
          ∑ k ∈ (Finset.Icc 1 (m + 1)).filter Odd,
              (((m + 1).choose k : ℚ) / k - (m.choose k : ℚ) / k) =
            ∑ k ∈ (Finset.Icc 1 (m + 1)).filter Odd,
              (((m + 1).choose k : ℚ) / (m + 1 : ℚ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hpascal : ((m + 1).choose (k' + 1) : ℚ) - (m.choose (k' + 1) : ℚ) =
            (m.choose k' : ℚ) := by
          have h := Nat.choose_succ_succ m k'
          have hq : ((m + 1).choose (k' + 1) : ℚ) = (m.choose k' : ℚ) + (m.choose (k' + 1) : ℚ) := by
            exact_mod_cast h
          linarith
        have habs : (m.choose k' : ℚ) * (m + 1 : ℚ) = ((m + 1).choose (k' + 1) : ℚ) * (k' + 1 : ℚ) := by
          have h := Nat.add_one_mul_choose_eq m k'
          have hq : (m + 1 : ℚ) * (m.choose k' : ℚ) = ((m + 1).choose (k' + 1) : ℚ) * (k' + 1 : ℚ) := by
            exact_mod_cast h
          linarith
        have hkpos : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hmpos : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [← sub_div, hpascal]
        push_cast
        field_simp
        linarith
      rw [hterm]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, sum_choose_odd (m + 1) (by omega)]
      simp
    rw [← hext] at hdiff
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hdiff ⊢
    linarith

private lemma f_eq_sum_odd_lt {m : ℕ} (hm : Odd m) :
    (m : ℚ) * ((-1 / m : ℚ) + ∑ j ∈ Finset.Icc 1 m, (2 : ℚ) ^ (j - 1) / j) =
      (m : ℚ) * ∑ k ∈ (Finset.Icc 1 (m - 1)).filter Odd, (m.choose k : ℚ) / k := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hm (by decide))
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_two_pow_div_eq_choose_odd]
  have hsplit : (Finset.Icc 1 m).filter Odd =
      insert m ((Finset.Icc 1 (m - 1)).filter Odd) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, by omega⟩, ho⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, ho⟩)
      · exact ⟨⟨hm1, le_rfl⟩, hm⟩
      · exact ⟨⟨h1, by omega⟩, ho⟩
  have hnot : m ∉ (Finset.Icc 1 (m - 1)).filter Odd := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnot, Nat.choose_self, Nat.cast_one]
  field_simp
  ring

private lemma diff_split {p n : ℕ} (hp : Odd p) (hn : Odd n) :
    (p * n : ℚ) * ((-1 / (p * n : ℚ) : ℚ) + ∑ j ∈ Finset.Icc 1 (p * n), (2 : ℚ) ^ (j - 1) / j) -
        (n : ℚ) * ((-1 / n : ℚ) + ∑ j ∈ Finset.Icc 1 n, (2 : ℚ) ^ (j - 1) / j) =
      (∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd,
        ((n : ℚ) / m) * (((p * n).choose (p * m) : ℚ) - (n.choose m : ℚ))) +
      (p * n : ℚ) * ∑ k ∈ ((Finset.Icc 1 (p * n - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
        ((p * n).choose k : ℚ) / k := by
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hp (by decide))
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hn (by decide))
  have hpn : Odd (p * n) := hp.mul hn
  have lhs1 := f_eq_sum_odd_lt hpn
  have lhs2 := f_eq_sum_odd_lt hn
  push_cast at lhs1
  rw [lhs1, lhs2]
  have hpart := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 (p * n - 1)).filter Odd)
    (fun k => p ∣ k) (fun k => ((p * n).choose k : ℚ) / k)).symm
  rw [hpart, mul_add]
  have hbij :
      (p * n : ℚ) * ∑ k ∈ ((Finset.Icc 1 (p * n - 1)).filter Odd).filter (fun k => p ∣ k),
          ((p * n).choose k : ℚ) / k =
        ∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd, ((n : ℚ) / m) * ((p * n).choose (p * m) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k => k / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      rcases hk with ⟨⟨⟨h1, h2⟩, hkodd⟩, ⟨m, rfl⟩⟩
      have hmpos : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      have hmle : m ≤ n - 1 := by
        by_contra hgt
        have hmn : n ≤ m := by omega
        have hpm : p * n ≤ p * m := Nat.mul_le_mul_left p hmn
        omega
      have hmodd : Odd m := by
        rcases Nat.even_or_odd m with hm_e | hm_o
        · exact absurd (hm_e.mul_left p) (Nat.not_even_iff_odd.mpr hkodd)
        · exact hm_o
      rw [Nat.mul_div_right m (by omega : 0 < p)]
      exact ⟨⟨hmpos, hmle⟩, hmodd⟩
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.mul_pos (by omega) hm.1.1, ?_⟩, hp.mul hm.2⟩, dvd_mul_right p m⟩
      have hle : p * m ≤ p * (n - 1) := Nat.mul_le_mul_left p hm.1.2
      have hpnn : p * (n - 1) ≤ p * n - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact (mul_comm p (k / p)).trans (Nat.div_mul_cancel hk.2)
    · intro m _
      exact Nat.mul_div_right m (by omega : 0 < p)
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk with ⟨⟨⟨h1, _⟩, _⟩, ⟨m, rfl⟩⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      rw [Nat.mul_div_right m (by omega : 0 < p)]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
  have hn_eq :
      (n : ℚ) * ∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd, (n.choose m : ℚ) / m =
        ∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd, ((n : ℚ) / m) * (n.choose m : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hbij, hn_eq]
  have hsub :
      (∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd, ((n : ℚ) / m) * ((p * n).choose (p * m) : ℚ)) -
        (∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd, ((n : ℚ) / m) * (n.choose m : ℚ)) =
      ∑ m ∈ (Finset.Icc 1 (n - 1)).filter Odd,
        ((n : ℚ) / m) * (((p * n).choose (p * m) : ℚ) - (n.choose m : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  linarith

private lemma choose_sub_one_eq_prod {n t : ℕ} (ht : t < n) :
    ((n - 1).choose t : ℚ) = ∏ r ∈ Finset.Icc 1 t, ((n : ℚ) - r) / r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t < n := by omega
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1), ← ih hlt]
    have hrec : ((n - 1).choose (t + 1) : ℚ) * (t + 1 : ℚ) =
        ((n - 1).choose t : ℚ) * ((n : ℚ) - (t + 1 : ℕ)) := by
      have h := Nat.choose_succ_right_eq (n - 1) t
      have hq : ((n - 1).choose (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) =
          ((n - 1).choose t : ℚ) * ((n - 1 - t : ℕ) : ℚ) := by
        exact_mod_cast h
      have hsub : ((n - 1 - t : ℕ) : ℚ) = (n : ℚ) - ((t + 1 : ℕ) : ℚ) := by
        have hle : t + 1 ≤ n := by omega
        have heq : n - 1 - t = n - (t + 1) := by omega
        rw [heq, Nat.cast_sub hle]
      push_cast at hq hsub
      rw [hsub] at hq
      simpa using hq
    have ht1 : (t : ℚ) + 1 ≠ 0 := by positivity
    rw [← eq_div_iff ht1] at hrec
    push_cast at hrec ⊢
    rw [hrec]
    ring

private lemma choose_mul_eq_choose_mul_prod {p n m : ℕ} (hp : Odd p)
    (h1 : 1 ≤ m) (hmn : m ≤ n) :
    ((p * n).choose (p * m) : ℚ) = (n.choose m : ℚ) *
      ∏ c ∈ Finset.range m, ∏ r ∈ Finset.Icc 1 (p - 1), (1 - (p * n : ℚ) / (c * p + r)) := by
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hp (by decide))
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpm1 : 1 ≤ p * m := Nat.mul_pos hp1 h1
  have hpn_lt : p * m - 1 < p * n := by
    have : p * m ≤ p * n := Nat.mul_le_mul_left p hmn
    omega
  have hm_lt : m - 1 < n := by omega
  have habs_pm : ((p * n).choose (p * m) : ℚ) =
      ((p * n : ℚ) / (p * m : ℚ)) * ((p * n - 1).choose (p * m - 1) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (p * n - 1) (p * m - 1)
    rw [Nat.sub_add_cancel (Nat.mul_pos hp1 (by omega : 0 < n)), Nat.sub_add_cancel hpm1] at h
    have hq : ((p * n : ℕ) : ℚ) * ((p * n - 1).choose (p * m - 1) : ℚ) =
        ((p * n).choose (p * m) : ℚ) * ((p * m : ℕ) : ℚ) := by
      exact_mod_cast h
    have hpm0 : (p : ℚ) * m ≠ 0 := by positivity
    push_cast at hq ⊢
    calc
      ((p * n).choose (p * m) : ℚ)
          = (((p * n).choose (p * m) : ℚ) * ((p : ℚ) * m)) / ((p : ℚ) * m) :=
            (mul_div_cancel_right₀ _ hpm0).symm
      _ = ((p : ℚ) * n * ((p * n - 1).choose (p * m - 1) : ℚ)) / ((p : ℚ) * m) := by
            congr 1
            exact hq.symm
      _ = (p : ℚ) * n / ((p : ℚ) * m) * ((p * n - 1).choose (p * m - 1) : ℚ) := by
            ring
  have habs_m : (n.choose m : ℚ) =
      ((n : ℚ) / (m : ℚ)) * ((n - 1).choose (m - 1) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel h1] at h
    have hq : (n : ℚ) * ((n - 1).choose (m - 1) : ℚ) = (n.choose m : ℚ) * (m : ℚ) := by
      exact_mod_cast h
    field_simp
    linarith
  rw [habs_pm, choose_sub_one_eq_prod hpn_lt,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * m - 1)) (fun s => p ∣ s)]
  have hdvd_part :
      ∏ s ∈ (Finset.Icc 1 (p * m - 1)).filter (fun s => p ∣ s),
          (((p * n : ℕ) : ℚ) - s) / s =
        ((n - 1).choose (m - 1) : ℚ) := by
    rw [choose_sub_one_eq_prod hm_lt]
    refine Finset.prod_nbij' (fun s => s / p) (fun t => p * t) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      rcases hs with ⟨⟨hs1, hs2⟩, ⟨t, rfl⟩⟩
      rw [Nat.mul_div_right t (by omega : 0 < p), Finset.mem_Icc]
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at hs1)
      have htle : t ≤ m - 1 := by
        by_contra hgt
        have htm : m ≤ t := by omega
        have hpt : p * m ≤ p * t := Nat.mul_le_mul_left p htm
        omega
      exact ⟨ht1, htle⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hp1 ht.1, ?_⟩, dvd_mul_right p t⟩
      have hpt : p * t ≤ p * (m - 1) := Nat.mul_le_mul_left p ht.2
      have hpm' : p * (m - 1) ≤ p * m - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      omega
    · intro s hs
      exact (mul_comm p (s / p)).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hs).2)
    · intro t _
      exact Nat.mul_div_right t (by omega : 0 < p)
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      rcases hs with ⟨⟨hs1, _⟩, ⟨t, rfl⟩⟩
      rw [Nat.mul_div_right t (by omega : 0 < p)]
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hs1)
      push_cast
      field_simp
  have hndvd_part :
      ∏ s ∈ (Finset.Icc 1 (p * m - 1)).filter (fun s => ¬ p ∣ s),
          (((p * n : ℕ) : ℚ) - s) / s =
        ∏ c ∈ Finset.range m, ∏ r ∈ Finset.Icc 1 (p - 1),
          (1 - (p * n : ℚ) / (c * p + r)) := by
    have hprod_bij :
        ∏ s ∈ (Finset.Icc 1 (p * m - 1)).filter (fun s => ¬ p ∣ s),
            (((p * n : ℕ) : ℚ) - s) / s =
          ∏ x ∈ Finset.range m ×ˢ Finset.Icc 1 (p - 1),
            (((p * n : ℕ) : ℚ) - ((x.1 * p + x.2 : ℕ) : ℚ)) / ((x.1 * p + x.2 : ℕ) : ℚ) := by
      refine Finset.prod_nbij' (fun s => (s / p, s % p)) (fun x => x.1 * p + x.2) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_Icc] at hs
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        have hs_lt : s < p * m := by omega
        refine ⟨Nat.div_lt_of_lt_mul hs_lt, ?_⟩
        have hmod0 : s % p ≠ 0 := fun h => hs.2 (Nat.dvd_of_mod_eq_zero h)
        have hmodlt : s % p < p := Nat.mod_lt s (by omega)
        omega
      · intro x hx
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have hx1 : x.1 ≤ m - 1 := by omega
          have h1' : (m - 1) * p + (p - 1) = p * m - 1 := by
            have hadd : (m - 1) * p + p = p * m := by
              calc
                (m - 1) * p + p = (m - 1 + 1) * p := by ring
                _ = m * p := by rw [Nat.sub_add_cancel h1]
                _ = p * m := mul_comm m p
            omega
          calc
            x.1 * p + x.2 ≤ (m - 1) * p + (p - 1) := by gcongr; exact hx.2.2
            _ = p * m - 1 := h1'
        · intro hdvd
          have hr : p ∣ x.2 := (Nat.dvd_add_right (dvd_mul_left p x.1)).mp hdvd
          exact Nat.not_dvd_of_pos_of_lt hx.2.1 (by omega : x.2 < p) hr
      · intro s _
        have h := Nat.div_add_mod s p
        rw [mul_comm] at h
        exact h
      · intro x hx
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
        have hrp : x.2 < p := by omega
        ext
        · dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt hrp, zero_add]
        · dsimp only
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
      · intro s _
        have h := Nat.div_add_mod s p
        rw [mul_comm] at h
        conv_rhs => rw [h]
    rw [hprod_bij, Finset.prod_product]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hsign :
        ∏ r ∈ Finset.Icc 1 (p - 1),
            (((p * n : ℕ) : ℚ) - ((c * p + r : ℕ) : ℚ)) / ((c * p + r : ℕ) : ℚ) =
          ∏ r ∈ Finset.Icc 1 (p - 1), -(1 - (p * n : ℚ) / (c * p + r)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      have hpos : ((c * p + r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sub_div, div_self hpos]
      push_cast
      ring
    rw [hsign, Finset.prod_neg]
    have heven : Even (Finset.Icc 1 (p - 1)).card := by
      rw [Nat.card_Icc]
      have h1' : p - 1 + 1 - 1 = p - 1 := by omega
      rw [h1']
      obtain ⟨k, hk⟩ := hp
      exact ⟨k, by omega⟩
    rw [heven.neg_one_pow, one_mul]
  rw [hdvd_part, hndvd_part]
  have hr : ((p * n : ℚ) / (p * m : ℚ)) * ((n - 1).choose (m - 1) : ℚ) = (n.choose m : ℚ) := by
    rw [habs_m]
    field_simp
  rw [← mul_assoc, hr]

/-! ### Part C: Elementary `p`-adic harmonic congruences -/

private lemma valGe_sum_inv_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ValGe p 1 (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let S2 : ℚ := ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2
  have hbij :
      S2 = ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (((2 * r) % p : ℕ) : ℚ) ^ 2 := by
    refine (Finset.sum_nbij' (fun r => (2 * r) % p)
        (fun r => if Even r then r / 2 else (r + p) / 2) ?_ ?_ ?_ ?_ ?_).symm
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      have hmod0 : (2 * r) % p ≠ 0 := by
        intro h0
        have hd : p ∣ 2 * r := Nat.dvd_of_mod_eq_zero h0
        rcases hp.dvd_mul.mp hd with h2 | hr'
        · have := Nat.le_of_dvd (by decide) h2; omega
        · exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega : r < p) hr'
      have hlt := Nat.mod_lt (2 * r) hp.pos
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      by_cases he : Even r
      · rw [if_pos he]
        obtain ⟨k, rfl⟩ := he
        omega
      · rw [if_neg he]
        have ho : Odd r := Nat.not_even_iff_odd.mp he
        have heven : Even (r + p) := ho.add_odd hp_odd
        obtain ⟨k, hk⟩ := heven
        omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      set q := (2 * r) / p
      set r' := (2 * r) % p
      have hdiv : q * p + r' = 2 * r := by
        have h := Nat.div_add_mod (2 * r) p
        rw [mul_comm] at h
        exact h
      have hq_lt : q < 2 := Nat.div_lt_of_lt_mul (by
        have hrp : r < p := by omega
        omega)
      have hq_cases : q = 0 ∨ q = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hlt | heq
        · exact Or.inl (Nat.lt_one_iff.mp hlt)
        · exact Or.inr heq
      rcases hq_cases with hq0 | hq1
      · simp only [hq0, zero_mul, zero_add] at hdiv
        have hr' : r' = 2 * r := hdiv
        have he : Even r' := ⟨r, by omega⟩
        rw [if_pos he, hr']
        omega
      · simp only [hq1, one_mul] at hdiv
        have hr' : r' + p = 2 * r := by omega
        have hne : ¬ Even r' := by
          intro ⟨k, hk⟩
          obtain ⟨m, hm⟩ := hp_odd
          omega
        rw [if_neg hne]
        omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      by_cases he : Even r
      · rw [if_pos he]
        obtain ⟨k, rfl⟩ := he
        have h2k : 2 * ((k + k) / 2) = k + k := by omega
        rw [h2k, Nat.mod_eq_of_lt (by omega : k + k < p)]
      · rw [if_neg he]
        have ho : Odd r := Nat.not_even_iff_odd.mp he
        have heven : Even (r + p) := ho.add_odd hp_odd
        obtain ⟨k, hk⟩ := heven
        have h2k : 2 * ((r + p) / 2) = r + p := by omega
        rw [h2k, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r < p)]
    · intro _ _
      rfl
  have hdiff : ValGe p 1 ((1 / 4 : ℚ) * S2 - S2) := by
    have heq : (1 / 4 : ℚ) * S2 - S2 =
        ∑ r ∈ Finset.Icc 1 (p - 1),
          ((1 : ℚ) / (2 * (r : ℚ)) ^ 2 - (1 : ℚ) / (((2 * r) % p : ℕ) : ℚ) ^ 2) := by
      calc
        (1 / 4 : ℚ) * S2 - S2
            = (1 / 4 : ℚ) * (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2) -
                ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (((2 * r) % p : ℕ) : ℚ) ^ 2 := by
              conv_lhs => rhs; rw [hbij]
        _ = (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (2 * (r : ℚ)) ^ 2) -
                ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (((2 * r) % p : ℕ) : ℚ) ^ 2 := by
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r ∈ Finset.Icc 1 (p - 1),
              ((1 : ℚ) / (2 * (r : ℚ)) ^ 2 - (1 : ℚ) / (((2 * r) % p : ℕ) : ℚ) ^ 2) := by
              rw [← Finset.sum_sub_distrib]
    rw [heq]
    refine valGe_sum _ _ fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    set q := (2 * r) / p
    set r' := (2 * r) % p
    have hdiv : q * p + r' = 2 * r := by
      have h := Nat.div_add_mod (2 * r) p
      rw [mul_comm] at h
      exact h
    have hr'_pos : 0 < r' := Nat.pos_of_ne_zero fun h0 => by
      have hd : p ∣ 2 * r := Nat.dvd_of_mod_eq_zero h0
      rcases hp.dvd_mul.mp hd with h2 | hr''
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega : r < p) hr''
    have hr'_lt : r' < p := Nat.mod_lt (2 * r) hp.pos
    have hid :
        (1 : ℚ) / (2 * (r : ℚ)) ^ 2 - (1 : ℚ) / (r' : ℚ) ^ 2 =
          ((p : ℚ) * (-(q : ℚ) * ((r' : ℚ) + 2 * (r : ℚ)))) / ((4 * r ^ 2 * r' ^ 2 : ℕ) : ℚ) := by
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr'0 : (r' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdivq : (q : ℚ) * (p : ℚ) + (r' : ℚ) = 2 * (r : ℚ) := by exact_mod_cast hdiv
      have hnum : (p : ℚ) * (-(q : ℚ) * ((r' : ℚ) + 2 * (r : ℚ))) =
          (r' : ℚ) ^ 2 - (2 * (r : ℚ)) ^ 2 := by
        linear_combination -((r' : ℚ) + 2 * (r : ℚ)) * hdivq
      rw [hnum]
      push_cast
      field_simp
      ring
    rw [hid]
    have hndvd : ¬ p ∣ 4 * r ^ 2 * r' ^ 2 := by
      intro hd
      rcases hp.dvd_mul.mp hd with h4r | hr'2
      · rcases hp.dvd_mul.mp h4r with h4 | hr2
        · have := Nat.le_of_dvd (by decide) h4; omega
        · exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega : r < p) (hp.dvd_of_dvd_pow hr2)
      · exact Nat.not_dvd_of_pos_of_lt hr'_pos hr'_lt (hp.dvd_of_dvd_pow hr'2)
    refine valGe_div_nat_of_not_dvd hndvd ?_
    simpa using valGe_mul valGe_prime
      (valGe_mul (valGe_neg (valGe_natCast q))
        (valGe_add (valGe_natCast r') (valGe_mul (valGe_natCast 2) (valGe_natCast r))))
  have hrew : (1 / 4 : ℚ) * S2 - S2 = -((3 : ℕ) * (S2 / 4)) := by push_cast; ring
  have h3 : ValGe p 1 ((3 : ℕ) * (S2 / 4)) := by
    have hneg := valGe_neg hdiff
    rw [hrew, neg_neg] at hneg
    exact hneg
  have hnd3 : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have h4 : ValGe p 1 (S2 / 4) := valGe_of_mul_not_dvd hnd3 h3
  have hS2 : S2 = (4 : ℚ) * (S2 / 4) := by ring
  show ValGe p 1 S2
  rw [hS2]
  simpa using valGe_mul (valGe_natCast 4) h4

private lemma valGe_sum_inv_sq_odd_even {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ValGe p 1 (∑ b ∈ (Finset.Icc 1 (p - 1)).filter Odd, (1 : ℚ) / (b : ℚ) ^ 2) ∧
      ValGe p 1 (∑ b ∈ (Finset.Icc 1 (p - 1)).filter Even, (1 : ℚ) / (b : ℚ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let S_odd : ℚ := ∑ b ∈ (Finset.Icc 1 (p - 1)).filter Odd, (1 : ℚ) / (b : ℚ) ^ 2
  let S_even : ℚ := ∑ b ∈ (Finset.Icc 1 (p - 1)).filter Even, (1 : ℚ) / (b : ℚ) ^ 2
  have htotal : S_odd + S_even = ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2 := by
    dsimp only [S_odd, S_even]
    have hfilt : (Finset.Icc 1 (p - 1)).filter Even =
        (Finset.Icc 1 (p - 1)).filter (fun r => ¬ Odd r) := by
      ext r
      simp [Nat.not_odd_iff_even]
    rw [hfilt]
    exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p - 1)) Odd
      (fun r : ℕ => (1 : ℚ) / (r : ℚ) ^ 2)
  have htot_val : ValGe p 1 (S_odd + S_even) := by
    rw [htotal]
    exact valGe_sum_inv_sq hp hp5
  have heven_bij :
      S_even = ∑ b ∈ (Finset.Icc 1 (p - 1)).filter Odd, (1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 2 := by
    refine (Finset.sum_nbij' (fun b => p - b) (fun b => p - b) ?_ ?_ ?_ ?_ ?_).symm
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hb.2
      exact ⟨k - m, by omega⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hb.2
      exact ⟨k - m, by omega⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      omega
    · intro _ _
      rfl
  have hdiff : ValGe p 1 (S_even - S_odd) := by
    rw [heven_bij, ← Finset.sum_sub_distrib]
    refine valGe_sum _ _ fun b hb => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    have hb_le : b ≤ p := by omega
    have hpb_pos : 0 < p - b := by omega
    have hid :
        (1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 2 - (1 : ℚ) / (b : ℚ) ^ 2 =
          ((p : ℚ) * (2 * (b : ℚ) - p)) / ((b ^ 2 * (p - b) ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hb_le]
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpb0 : (p : ℚ) - (b : ℚ) ≠ 0 := by
        rw [← Nat.cast_sub hb_le]
        exact Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    rw [hid]
    have hndvd : ¬ p ∣ b ^ 2 * (p - b) ^ 2 := by
      intro hd
      rcases hp.dvd_mul.mp hd with hb2 | hpb2
      · exact Nat.not_dvd_of_pos_of_lt hb.1.1 (by omega : b < p) (hp.dvd_of_dvd_pow hb2)
      · exact Nat.not_dvd_of_pos_of_lt hpb_pos (by omega : p - b < p) (hp.dvd_of_dvd_pow hpb2)
    refine valGe_div_nat_of_not_dvd hndvd ?_
    simpa using valGe_mul valGe_prime
      (valGe_sub (valGe_mul (valGe_natCast 2) (valGe_natCast b)) (valGe_natCast p))
  have h2odd : (2 : ℕ) * S_odd = (S_odd + S_even) - (S_even - S_odd) := by push_cast; ring
  have h2even : (2 : ℕ) * S_even = (S_odd + S_even) + (S_even - S_odd) := by push_cast; ring
  have hnd2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact ⟨valGe_of_mul_not_dvd hnd2 (h2odd ▸ valGe_sub htot_val hdiff),
         valGe_of_mul_not_dvd hnd2 (h2even ▸ valGe_add htot_val hdiff)⟩

private lemma valGe_sum_inv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ValGe p 2 (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  let S1 : ℚ := ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ)
  have hrev : S1 = ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p - r : ℕ) : ℚ) := by
    refine (Finset.sum_nbij' (fun r => p - r) (fun r => p - r) ?_ ?_ ?_ ?_ ?_).symm
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; rw [Finset.mem_Icc] at hr; omega
    · intro r hr; rw [Finset.mem_Icc] at hr; omega
    · intro _ _; rfl
  have h2S1 : (2 : ℕ) * S1 =
      (p : ℚ) * ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((r * (p - r) : ℕ) : ℚ) := by
    calc
      (2 : ℕ) * S1 = S1 + S1 := by push_cast; ring
      _ = (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ)) +
            ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p - r : ℕ) : ℚ) := by
          conv_lhs => rhs; rw [hrev]
      _ = ∑ r ∈ Finset.Icc 1 (p - 1), ((1 : ℚ) / (r : ℚ) + (1 : ℚ) / ((p - r : ℕ) : ℚ)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ r ∈ Finset.Icc 1 (p - 1), (p : ℚ) * ((1 : ℚ) / ((r * (p - r) : ℕ) : ℚ)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_Icc] at hr
          have hr_le : r ≤ p := by omega
          rw [Nat.cast_mul, Nat.cast_sub hr_le]
          have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpr0 : (p : ℚ) - (r : ℚ) ≠ 0 := by
            rw [← Nat.cast_sub hr_le]
            exact Nat.cast_ne_zero.mpr (by omega)
          field_simp
          ring
      _ = (p : ℚ) * ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((r * (p - r) : ℕ) : ℚ) :=
          (Finset.mul_sum _ _ _).symm
  have hpair_val : ValGe p 1 (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((r * (p - r) : ℕ) : ℚ)) := by
    have hsum_add :
        ValGe p 1 (∑ r ∈ Finset.Icc 1 (p - 1),
          ((1 : ℚ) / ((r * (p - r) : ℕ) : ℚ) + (1 : ℚ) / (r : ℚ) ^ 2)) := by
      refine valGe_sum _ _ fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      have hr_le : r ≤ p := by omega
      have hpr_pos : 0 < p - r := by omega
      have hid :
          (1 : ℚ) / ((r * (p - r) : ℕ) : ℚ) + (1 : ℚ) / (r : ℚ) ^ 2 =
            (p : ℚ) / ((r ^ 2 * (p - r) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hr_le]
        have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpr0 : (p : ℚ) - (r : ℚ) ≠ 0 := by
          rw [← Nat.cast_sub hr_le]
          exact Nat.cast_ne_zero.mpr (by omega)
        field_simp
        ring
      rw [hid]
      have hndvd : ¬ p ∣ r ^ 2 * (p - r) := by
        intro hd
        rcases hp.dvd_mul.mp hd with hr2 | hpr
        · exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega : r < p) (hp.dvd_of_dvd_pow hr2)
        · exact Nat.not_dvd_of_pos_of_lt hpr_pos (by omega : p - r < p) hpr
      exact valGe_div_nat_of_not_dvd hndvd valGe_prime
    rw [Finset.sum_add_distrib] at hsum_add
    simpa using valGe_sub hsum_add (valGe_sum_inv_sq hp hp5)
  have h2_val : ValGe p 2 ((2 : ℕ) * S1) := by
    rw [h2S1]
    simpa using valGe_mul valGe_prime hpair_val
  have hnd2 : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact valGe_of_mul_not_dvd hnd2 h2_val

private lemma valGe_block_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (c : ℕ) :
    ValGe p 2 (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((c * p + r : ℕ) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiff :
      ValGe p 2 (∑ r ∈ Finset.Icc 1 (p - 1),
        ((1 : ℚ) / ((c * p + r : ℕ) : ℚ) - ((1 : ℚ) / (r : ℚ) - (c : ℚ) * p / (r : ℚ) ^ 2))) := by
    refine valGe_sum _ _ fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hid :
        (1 : ℚ) / ((c * p + r : ℕ) : ℚ) - ((1 : ℚ) / (r : ℚ) - (c : ℚ) * p / (r : ℚ) ^ 2) =
          ((p : ℚ) ^ 2 * (c : ℚ) ^ 2) / ((r ^ 2 * (c * p + r) : ℕ) : ℚ) := by
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcpr0 : ((c * p + r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring
    rw [hid]
    have hndvd : ¬ p ∣ r ^ 2 * (c * p + r) := by
      intro hd
      rcases hp.dvd_mul.mp hd with hr2 | hcpr
      · exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega : r < p) (hp.dvd_of_dvd_pow hr2)
      · have hr' : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p c)).mp hcpr
        exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega : r < p) hr'
    refine valGe_div_nat_of_not_dvd hndvd ?_
    simpa using valGe_mul (valGe_pow_prime 2) (valGe_pow_natCast c 2)
  have hlin :
      ValGe p 2 (∑ r ∈ Finset.Icc 1 (p - 1), ((1 : ℚ) / (r : ℚ) - (c : ℚ) * p / (r : ℚ) ^ 2)) := by
    rw [Finset.sum_sub_distrib]
    have h2 :
        ∑ r ∈ Finset.Icc 1 (p - 1), (c : ℚ) * p / (r : ℚ) ^ 2 =
          ((c : ℚ) * p) * ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h2]
    refine valGe_sub (valGe_sum_inv hp hp5) ?_
    simpa using valGe_mul (valGe_mul (valGe_natCast c) valGe_prime) (valGe_sum_inv_sq hp hp5)
  rw [Finset.sum_sub_distrib] at hdiff
  simpa using valGe_add hdiff hlin

/-! ### Part D: Bounding Term A (`ValGe p 6`, all `i ≥ 1`) -/

private lemma valGe_termA {p i : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hi : 1 ≤ i) :
    ValGe p 6 (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter Odd,
      ((p ^ i : ℚ) / m) * (((p ^ (i + 1)).choose (p * m) : ℚ) - ((p ^ i).choose m : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  refine valGe_sum _ _ fun m hm => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  have hm1 : 1 ≤ m := hm.1.1
  have hm_lt : m < p ^ i := by
    have hpow : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
    omega
  have hm0 : m ≠ 0 := by omega
  have hvm_lt : padicValNat p m < i := by
    have hdvd : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
    have hle : p ^ padicValNat p m ≤ m := Nat.le_of_dvd (by omega) hdvd
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle hm_lt)
  have hcoef1 : ValGe p 1 ((p ^ i : ℚ) / m) := by
    right
    have hpq0 : (p : ℚ) ^ i ≠ 0 := pow_ne_zero i (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hmq0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [padicValRat.div hpq0 hmq0, padicValRat.pow, padicValRat.self hp.one_lt, mul_one,
      padicValRat.of_nat]
    omega
  have hchoose_m : ((p ^ i).choose m : ℚ) =
      ((p ^ i : ℚ) / m) * ((p ^ i - 1).choose (m - 1) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (p ^ i - 1) (m - 1)
    have hpow : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
    rw [Nat.sub_add_cancel hpow, Nat.sub_add_cancel hm1] at h
    have hq : (p ^ i : ℚ) * ((p ^ i - 1).choose (m - 1) : ℚ) = ((p ^ i).choose m : ℚ) * m := by
      exact_mod_cast h
    have hmq0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    field_simp
    linarith
  have hcoef2 : ValGe p 1 ((p ^ i).choose m : ℚ) := by
    rw [hchoose_m]
    simpa using valGe_mul hcoef1 (valGe_natCast ((p ^ i - 1).choose (m - 1)))
  have hmul_val : ValGe p 2 (((p ^ i : ℚ) / m) * ((p ^ i).choose m : ℚ)) :=
    valGe_mul hcoef1 hcoef2
  have hpi1 : p * p ^ i = p ^ (i + 1) := by ring
  have hcmul := choose_mul_eq_choose_mul_prod hp_odd hm1 (le_of_lt hm_lt) (n := p ^ i)
  rw [hpi1] at hcmul
  let g : ℕ × ℕ → ℚ := fun x => -(p ^ (i + 1) : ℚ) / ((x.1 * p + x.2 : ℕ) : ℚ)
  let s : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.Icc 1 (p - 1)
  have hprod_eq :
      ∏ c ∈ Finset.range m, ∏ r ∈ Finset.Icc 1 (p - 1),
          (1 - (p * (p ^ i : ℚ)) / (c * p + r)) =
        ∏ x ∈ s, (1 + g x) := by
    dsimp only [s]
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun r _ => ?_
    dsimp only [g]
    have hpq : (p : ℚ) * (p ^ i : ℚ) = (p ^ (i + 1) : ℚ) := by ring
    push_cast
    rw [hpq]
    ring
  have hg_val : ∀ x ∈ s, ValGe p 2 (g x) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
    dsimp only [g]
    have hndvd : ¬ p ∣ x.1 * p + x.2 := by
      intro hd
      have hr : p ∣ x.2 := (Nat.dvd_add_right (dvd_mul_left p x.1)).mp hd
      exact Nat.not_dvd_of_pos_of_lt hx.2.1 (by omega : x.2 < p) hr
    refine valGe_div_nat_of_not_dvd hndvd ?_
    exact valGe_mono (by omega : (2 : ℤ) ≤ (i + 1 : ℕ)) (valGe_neg (valGe_pow_prime (i + 1)))
  have hlin := (valGe_prod_sub_one_and_lin s g (by decide : (0 : ℤ) ≤ 2) hg_val).2
  have hsum_val : ValGe p 4 (∑ x ∈ s, g x) := by
    have hrew :
        ∑ x ∈ s, g x = -(p ^ (i + 1) : ℚ) *
          ∑ c ∈ Finset.range m, ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((c * p + r : ℕ) : ℚ) := by
      dsimp only [s]
      rw [Finset.sum_product]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
      dsimp only [g]
      ring
    rw [hrew]
    have hpow_ge : ValGe p 2 (-(p ^ (i + 1) : ℚ)) :=
      valGe_mono (by omega : (2 : ℤ) ≤ (i + 1 : ℕ)) (valGe_neg (valGe_pow_prime (i + 1)))
    have hblock_ge :
        ValGe p 2 (∑ c ∈ Finset.range m, ∑ r ∈ Finset.Icc 1 (p - 1),
          (1 : ℚ) / ((c * p + r : ℕ) : ℚ)) :=
      valGe_sum _ _ fun c _ => valGe_block_sum hp hp5 c
    simpa using valGe_mul hpow_ge hblock_ge
  have hpm1_val : ValGe p 4 ((∏ x ∈ s, (1 + g x)) - 1) := by
    have hid : (∏ x ∈ s, (1 + g x)) - 1 =
        ((∏ x ∈ s, (1 + g x)) - (1 + ∑ x ∈ s, g x)) + ∑ x ∈ s, g x := by ring
    rw [hid]
    exact valGe_add (by simpa using hlin) hsum_val
  have hdiff_eq :
      ((p ^ i : ℚ) / m) * (((p ^ (i + 1)).choose (p * m) : ℚ) - ((p ^ i).choose m : ℚ)) =
        (((p ^ i : ℚ) / m) * ((p ^ i).choose m : ℚ)) * ((∏ x ∈ s, (1 + g x)) - 1) := by
    rw [hcmul]
    push_cast at hprod_eq ⊢
    rw [hprod_eq]
    ring
  rw [hdiff_eq]
  simpa using valGe_mul hmul_val hpm1_val

/-! ### Part E: Bounding Term B (`ValGe p 6`, `i = 1` and `2 ≤ i`) -/

private lemma choose_p_sq_approx {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : a < p) (hb1 : 1 ≤ b) (hbp : b ≤ p - 1) (hab : Odd (a + b)) :
    ValGe p 2 (((p ^ 2 - 1).choose (a * p + b - 1) : ℚ) -
      (1 - (p : ℚ) * ∑ c ∈ Finset.Icc 1 a, (1 : ℚ) / (c : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have heven_p1 : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  have hlt : a * p + b - 1 < p ^ 2 := by
    have h1 : (a + 1) * p ≤ p * p := Nat.mul_le_mul_right p ha
    have h2 : (a + 1) * p = a * p + p := Nat.add_one_mul a p
    have h3 : p ^ 2 = p * p := sq p
    omega
  rw [choose_sub_one_eq_prod hlt,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (a * p + b - 1)) (fun r => p ∣ r)]
  let S_dvd := (Finset.Icc 1 (a * p + b - 1)).filter (fun r => p ∣ r)
  let S_ndvd := (Finset.Icc 1 (a * p + b - 1)).filter (fun r => ¬ p ∣ r)
  have hcard_dvd : S_dvd.card = a := by
    rw [show a = (Finset.Icc 1 a).card by rw [Nat.card_Icc]; omega]
    refine Finset.card_bij (fun r _ => r / p) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      rcases hr with ⟨⟨hr1, hr2⟩, ⟨c, rfl⟩⟩
      rw [Nat.mul_div_right c hp.pos, Finset.mem_Icc]
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1)
      have hca : c ≤ a := by
        by_contra hgt
        have h1 : (a + 1) * p ≤ c * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (a + 1) * p = a * p + p := Nat.add_one_mul a p
        have h3 : c * p = p * c := mul_comm c p
        omega
      exact ⟨hc1, hca⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_filter] at hr₁ hr₂
      rw [← Nat.div_mul_cancel hr₁.2, ← Nat.div_mul_cancel hr₂.2, heq]
    · intro c hc
      rw [Finset.mem_Icc] at hc
      refine ⟨p * c, ?_, Nat.mul_div_right c hp.pos⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hpc : p * c ≤ a * p := by
        calc
          p * c = c * p := mul_comm p c
          _ ≤ a * p := Nat.mul_le_mul_right p hc.2
      refine ⟨⟨Nat.mul_pos hp.pos hc.1, by omega⟩, dvd_mul_right p c⟩
  have hdvd_eq :
      ∏ r ∈ S_dvd, (((p ^ 2 : ℕ) : ℚ) - r) / r =
        (-1 : ℚ) ^ a * ∏ c ∈ Finset.Icc 1 a, (1 + (-(p : ℚ) / (c : ℚ))) := by
    have hbij :
        ∏ r ∈ S_dvd, (((p ^ 2 : ℕ) : ℚ) - r) / r =
          ∏ c ∈ Finset.Icc 1 a, -(1 + (-(p : ℚ) / (c : ℚ))) := by
      refine Finset.prod_nbij' (fun r => r / p) (fun c => p * c) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        rcases hr with ⟨⟨hr1, hr2⟩, ⟨c, rfl⟩⟩
        rw [Nat.mul_div_right c hp.pos, Finset.mem_Icc]
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1)
        have hca : c ≤ a := by
          by_contra hgt
          have h1 : (a + 1) * p ≤ c * p := Nat.mul_le_mul_right p (by omega)
          have h2 : (a + 1) * p = a * p + p := Nat.add_one_mul a p
          have h3 : c * p = p * c := mul_comm c p
          omega
        exact ⟨hc1, hca⟩
      · intro c hc
        rw [Finset.mem_Icc] at hc
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hpc : p * c ≤ a * p := by
          calc
            p * c = c * p := mul_comm p c
            _ ≤ a * p := Nat.mul_le_mul_right p hc.2
        refine ⟨⟨Nat.mul_pos hp.pos hc.1, by omega⟩, dvd_mul_right p c⟩
      · intro r hr
        exact (mul_comm p (r / p)).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hr).2)
      · intro c _
        exact Nat.mul_div_right c hp.pos
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        rcases hr with ⟨⟨hr1, _⟩, ⟨c, rfl⟩⟩
        rw [Nat.mul_div_right c hp.pos]
        have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hr1)
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        push_cast
        field_simp
        ring
    rw [hbij, Finset.prod_neg]
    simp [Nat.card_Icc]
  have hndvd_eq :
      ∏ r ∈ S_ndvd, (((p ^ 2 : ℕ) : ℚ) - r) / r =
        (-1 : ℚ) ^ S_ndvd.card * ∏ r ∈ S_ndvd, (1 + (-(p ^ 2 : ℚ) / (r : ℚ))) := by
    have hterm :
        ∏ r ∈ S_ndvd, (((p ^ 2 : ℕ) : ℚ) - r) / r =
          ∏ r ∈ S_ndvd, -(1 + (-(p ^ 2 : ℚ) / (r : ℚ))) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring
    rw [hterm, Finset.prod_neg]
  have hsign_even : Even (a + S_ndvd.card) := by
    have hunion : S_dvd ∪ S_ndvd = Finset.Icc 1 (a * p + b - 1) := by
      ext r
      simp only [S_dvd, S_ndvd, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint S_dvd S_ndvd := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact (Finset.mem_filter.mp hr2).2 (Finset.mem_filter.mp hr1).2
    have hsum_card : S_dvd.card + S_ndvd.card = (Finset.Icc 1 (a * p + b - 1)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hcard_dvd, Nat.card_Icc] at hsum_card
    have hapb : 1 ≤ a * p + b := by omega
    have htot : a * p + b - 1 + 1 - 1 = a * p + b - 1 := by omega
    rw [htot] at hsum_card
    rw [hsum_card]
    have hodd_apb : Odd (a * p + b) := by
      have hid : a * p + b = a * (p - 1) + (a + b) := by
        have hp_eq : p = (p - 1) + 1 := by omega
        calc
          a * p + b = a * ((p - 1) + 1) + b := by nth_rw 1 [hp_eq]
          _ = a * (p - 1) + (a + b) := by ring
      rw [hid]
      exact (heven_p1.mul_left a).add_odd hab
    obtain ⟨m, hm⟩ := hodd_apb
    exact ⟨m, by omega⟩
  let P₁ : ℚ := ∏ c ∈ Finset.Icc 1 a, (1 + (-(p : ℚ) / (c : ℚ)))
  let P₂ : ℚ := ∏ r ∈ S_ndvd, (1 + (-(p ^ 2 : ℚ) / (r : ℚ)))
  let H_a : ℚ := ∑ c ∈ Finset.Icc 1 a, (1 : ℚ) / (c : ℚ)
  have hprod_comb :
      (∏ r ∈ S_dvd, (((p ^ 2 : ℕ) : ℚ) - r) / r) *
          (∏ r ∈ S_ndvd, (((p ^ 2 : ℕ) : ℚ) - r) / r) =
        P₁ * P₂ := by
    rw [hdvd_eq, hndvd_eq]
    calc
      ((-1 : ℚ) ^ a * P₁) * ((-1 : ℚ) ^ S_ndvd.card * P₂)
          = (-1 : ℚ) ^ (a + S_ndvd.card) * (P₁ * P₂) := by rw [pow_add]; ring
      _ = P₁ * P₂ := by rw [hsign_even.neg_one_pow, one_mul]
  rw [hprod_comb]
  have h1_elem : ∀ c ∈ Finset.Icc 1 a, ValGe p 1 (-(p : ℚ) / (c : ℚ)) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    have hnd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc.1 (by omega)
    exact valGe_div_nat_of_not_dvd hnd (valGe_neg valGe_prime)
  have h2_elem : ∀ r ∈ S_ndvd, ValGe p 2 (-(p ^ 2 : ℚ) / (r : ℚ)) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    exact valGe_div_nat_of_not_dvd hr.2 (valGe_neg (valGe_pow_prime 2))
  have hP1 := valGe_prod_sub_one_and_lin (Finset.Icc 1 a) (fun c => -(p : ℚ) / (c : ℚ))
    (by decide : (0 : ℤ) ≤ 1) h1_elem
  have hP2 := valGe_prod_sub_one_and_lin S_ndvd (fun r => -(p ^ 2 : ℚ) / (r : ℚ))
    (by decide : (0 : ℤ) ≤ 2) h2_elem
  have hP1_approx : ValGe p 2 (P₁ - (1 - (p : ℚ) * H_a)) := by
    have hsum : ∑ c ∈ Finset.Icc 1 a, -(p : ℚ) / (c : ℚ) = -(p : ℚ) * H_a := by
      dsimp only [H_a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simpa [P₁, hsum, sub_eq_add_neg] using hP1.2
  have hP1_val0 : ValGe p 0 P₁ := by
    have : P₁ = (P₁ - 1) + 1 := by ring
    rw [this]
    exact valGe_add (valGe_mono (by decide : (0 : ℤ) ≤ 1) hP1.1) (by simpa using valGe_natCast 1)
  have hP2_approx : ValGe p 2 (P₂ - 1) := hP2.1
  have hrew : (1 - (p : ℚ) * H_a) = (1 - (p : ℚ) * H_a) * 1 := by ring
  rw [hrew]
  exact valGe_prod_approx hP1_val0 hP1_approx hP2_approx (by simpa using valGe_natCast 1)

private lemma inv_sq_shift_approx {p a b : ℕ} (hp : p.Prime)
    (hb1 : 1 ≤ b) (hbp : b ≤ p - 1) :
    ValGe p 2 ((1 : ℚ) / ((a * p + b : ℕ) : ℚ) ^ 2 -
      ((1 : ℚ) / (b : ℚ) ^ 2 - 2 * (a : ℚ) * p / (b : ℚ) ^ 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hid :
      (1 : ℚ) / ((a * p + b : ℕ) : ℚ) ^ 2 -
        ((1 : ℚ) / (b : ℚ) ^ 2 - 2 * (a : ℚ) * p / (b : ℚ) ^ 3) =
        ((p : ℚ) ^ 2 * ((a : ℚ) ^ 2 * (3 * (b : ℚ) + 2 * (a : ℚ) * p))) /
          ((b ^ 3 * (a * p + b) ^ 2 : ℕ) : ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hab0 : ((a * p + b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  rw [hid]
  have hndvd : ¬ p ∣ b ^ 3 * (a * p + b) ^ 2 := by
    intro hd
    rcases hp.dvd_mul.mp hd with hb3 | hab2
    · exact Nat.not_dvd_of_pos_of_lt hb1 (by omega : b < p) (hp.dvd_of_dvd_pow hb3)
    · have hb' : p ∣ b := (Nat.dvd_add_right (dvd_mul_left p a)).mp (hp.dvd_of_dvd_pow hab2)
      exact Nat.not_dvd_of_pos_of_lt hb1 (by omega : b < p) hb'
  refine valGe_div_nat_of_not_dvd hndvd ?_
  have hnum : ValGe p 0 ((a : ℚ) ^ 2 * (3 * (b : ℚ) + 2 * (a : ℚ) * p)) :=
    valGe_mul (valGe_pow_natCast a 2)
      (valGe_add (valGe_mul (valGe_natCast 3) (valGe_natCast b))
        (valGe_mul (valGe_mul (valGe_natCast 2) (valGe_natCast a)) (valGe_natCast p)))
  simpa using valGe_mul (valGe_pow_prime 2) hnum

private lemma card_filter_even_range (q : ℕ) :
    ((Finset.range (2 * q + 1)).filter Even).card = q + 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hrew : 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 := by ring
    rw [hrew, Finset.range_add_one, Finset.range_add_one]
    have hnot1 : ¬ Even (2 * q + 1) := Nat.not_even_iff_odd.mpr ⟨q, by ring⟩
    have hev2 : Even (2 * q + 1 + 1) := ⟨q + 1, by ring⟩
    rw [Finset.filter_insert, if_pos hev2, Finset.filter_insert, if_neg hnot1,
      Finset.card_insert_of_notMem]
    · omega
    · simp [Finset.mem_filter, Finset.mem_range]

private lemma card_filter_odd_range (q : ℕ) :
    ((Finset.range (2 * q + 1)).filter Odd).card = q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hrew : 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 := by ring
    rw [hrew, Finset.range_add_one, Finset.range_add_one]
    have hodd1 : Odd (2 * q + 1) := ⟨q, by ring⟩
    have hnot2 : ¬ Odd (2 * q + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨q + 1, by ring⟩
    rw [Finset.filter_insert, if_neg hnot2, Finset.filter_insert, if_pos hodd1,
      Finset.card_insert_of_notMem]
    · omega
    · simp [Finset.mem_filter, Finset.mem_range]

private lemma sum_filter_even_range (q : ℕ) :
    ∑ a ∈ (Finset.range (2 * q + 1)).filter Even, (a : ℚ) = (q : ℚ) * (q + 1) := by
  induction q with
  | zero => simp [Finset.range_one, Finset.filter_singleton]
  | succ q ih =>
    have hrew : 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 := by ring
    rw [hrew, Finset.range_add_one, Finset.range_add_one]
    have hnot1 : ¬ Even (2 * q + 1) := Nat.not_even_iff_odd.mpr ⟨q, by ring⟩
    have hev2 : Even (2 * q + 1 + 1) := ⟨q + 1, by ring⟩
    rw [Finset.filter_insert, if_pos hev2, Finset.filter_insert, if_neg hnot1,
      Finset.sum_insert]
    · rw [ih]
      push_cast
      ring
    · simp [Finset.mem_filter, Finset.mem_range]

private lemma sum_filter_odd_range (q : ℕ) :
    ∑ a ∈ (Finset.range (2 * q + 1)).filter Odd, (a : ℚ) = (q : ℚ) ^ 2 := by
  induction q with
  | zero => simp [Finset.range_one, Finset.filter_singleton]
  | succ q ih =>
    have hrew : 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 := by ring
    rw [hrew, Finset.range_add_one, Finset.range_add_one]
    have hodd1 : Odd (2 * q + 1) := ⟨q, by ring⟩
    have hnot2 : ¬ Odd (2 * q + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨q + 1, by ring⟩
    rw [Finset.filter_insert, if_neg hnot2, Finset.filter_insert, if_pos hodd1,
      Finset.sum_insert]
    · rw [ih]
      push_cast
      ring
    · simp [Finset.mem_filter, Finset.mem_range]

private lemma valGe_sum_inv_sq_even_sub {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ValGe p 2 ((∑ b ∈ (Finset.Icc 1 (p - 1)).filter Even, (1 : ℚ) / (b : ℚ) ^ 2) -
      ((∑ b ∈ (Finset.Icc 1 (p - 1)).filter Odd, (1 : ℚ) / (b : ℚ) ^ 2) +
        2 * (p : ℚ) * ∑ b ∈ (Finset.Icc 1 (p - 1)).filter Odd, (1 : ℚ) / (b : ℚ) ^ 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let O_B := (Finset.Icc 1 (p - 1)).filter Odd
  let E_B := (Finset.Icc 1 (p - 1)).filter Even
  have heven_bij :
      ∑ b ∈ E_B, (1 : ℚ) / (b : ℚ) ^ 2 =
        ∑ b ∈ O_B, (1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 2 := by
    refine (Finset.sum_nbij' (fun b => p - b) (fun b => p - b) ?_ ?_ ?_ ?_ ?_).symm
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hb.2
      exact ⟨k - m, by omega⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hb.2
      exact ⟨k - m, by omega⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      omega
    · intro _ _
      rfl
  have heq :
      (∑ b ∈ E_B, (1 : ℚ) / (b : ℚ) ^ 2) -
          ((∑ b ∈ O_B, (1 : ℚ) / (b : ℚ) ^ 2) +
            2 * (p : ℚ) * ∑ b ∈ O_B, (1 : ℚ) / (b : ℚ) ^ 3) =
        ∑ b ∈ O_B,
          ((1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 2 -
            ((1 : ℚ) / (b : ℚ) ^ 2 + 2 * (p : ℚ) / (b : ℚ) ^ 3)) := by
    rw [heven_bij, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  refine valGe_sum _ _ fun b hb => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hb
  have hbp : b ≤ p := by omega
  have hpb_pos : 0 < p - b := by omega
  have hid :
      (1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 2 - ((1 : ℚ) / (b : ℚ) ^ 2 + 2 * (p : ℚ) / (b : ℚ) ^ 3) =
        ((p : ℚ) ^ 2 * (3 * (b : ℚ) - 2 * p)) / ((b ^ 3 * (p - b) ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hbp]
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpb0 : (p : ℚ) - (b : ℚ) ≠ 0 := by
      rw [← Nat.cast_sub hbp]
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  rw [hid]
  have hndvd : ¬ p ∣ b ^ 3 * (p - b) ^ 2 := by
    intro hd
    rcases hp.dvd_mul.mp hd with hb3 | hpb2
    · exact Nat.not_dvd_of_pos_of_lt hb.1.1 (by omega : b < p) (hp.dvd_of_dvd_pow hb3)
    · exact Nat.not_dvd_of_pos_of_lt hpb_pos (by omega : p - b < p) (hp.dvd_of_dvd_pow hpb2)
  refine valGe_div_nat_of_not_dvd hndvd ?_
  simpa using valGe_mul (valGe_pow_prime 2)
    (valGe_sub (valGe_mul (valGe_natCast 3) (valGe_natCast b))
      (valGe_mul (valGe_natCast 2) (valGe_natCast p)))

private lemma valGe_sum_inv_cube_even_add_odd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ValGe p 1 ((∑ b ∈ (Finset.Icc 1 (p - 1)).filter Even, (1 : ℚ) / (b : ℚ) ^ 3) +
      ∑ b ∈ (Finset.Icc 1 (p - 1)).filter Odd, (1 : ℚ) / (b : ℚ) ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let O_B := (Finset.Icc 1 (p - 1)).filter Odd
  let E_B := (Finset.Icc 1 (p - 1)).filter Even
  have heven_bij :
      ∑ b ∈ E_B, (1 : ℚ) / (b : ℚ) ^ 3 =
        ∑ b ∈ O_B, (1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 3 := by
    refine (Finset.sum_nbij' (fun b => p - b) (fun b => p - b) ?_ ?_ ?_ ?_ ?_).symm
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hb.2
      exact ⟨k - m, by omega⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hb.2
      exact ⟨k - m, by omega⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      omega
    · intro _ _
      rfl
  rw [heven_bij, ← Finset.sum_add_distrib]
  refine valGe_sum _ _ fun b hb => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hb
  have hbp : b ≤ p := by omega
  have hpb_pos : 0 < p - b := by omega
  have hid :
      (1 : ℚ) / ((p - b : ℕ) : ℚ) ^ 3 + (1 : ℚ) / (b : ℚ) ^ 3 =
        ((p : ℚ) * ((p : ℚ) ^ 2 - 3 * (b : ℚ) * p + 3 * (b : ℚ) ^ 2)) /
          ((b ^ 3 * (p - b) ^ 3 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hbp]
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpb0 : (p : ℚ) - (b : ℚ) ≠ 0 := by
      rw [← Nat.cast_sub hbp]
      exact Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  rw [hid]
  have hndvd : ¬ p ∣ b ^ 3 * (p - b) ^ 3 := by
    intro hd
    rcases hp.dvd_mul.mp hd with hb3 | hpb3
    · exact Nat.not_dvd_of_pos_of_lt hb.1.1 (by omega : b < p) (hp.dvd_of_dvd_pow hb3)
    · exact Nat.not_dvd_of_pos_of_lt hpb_pos (by omega : p - b < p) (hp.dvd_of_dvd_pow hpb3)
  refine valGe_div_nat_of_not_dvd hndvd ?_
  have hpoly : ValGe p 0 ((p : ℚ) ^ 2 - 3 * (b : ℚ) * p + 3 * (b : ℚ) ^ 2) :=
    valGe_add (valGe_sub (valGe_pow_natCast p 2)
      (valGe_mul (valGe_mul (valGe_natCast 3) (valGe_natCast b)) (valGe_natCast p)))
      (valGe_mul (valGe_natCast 3) (valGe_pow_natCast b 2))
  simpa using valGe_mul valGe_prime hpoly

private lemma valGe_S_B_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ValGe p 2 (∑ k ∈ ((Finset.Icc 1 (p ^ 2 - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
      ((p ^ 2 - 1).choose (k - 1) : ℚ) / (k : ℚ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have heven_p1 : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  let S_idx := (Finset.range p ×ˢ Finset.Icc 1 (p - 1)).filter (fun x => Odd (x.1 + x.2))
  have hreindex :
      ∑ k ∈ ((Finset.Icc 1 (p ^ 2 - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
          ((p ^ 2 - 1).choose (k - 1) : ℚ) / (k : ℚ) ^ 2 =
        ∑ x ∈ S_idx,
          ((p ^ 2 - 1).choose (x.1 * p + x.2 - 1) : ℚ) / ((x.1 * p + x.2 : ℕ) : ℚ) ^ 2 := by
    refine Finset.sum_nbij' (fun k => (k / p, k % p)) (fun x => x.1 * p + x.2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk with ⟨⟨⟨hk1, hk2⟩, hkodd⟩, hkndvd⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have hdiv_lt : k / p < p := Nat.div_lt_of_lt_mul (by rw [← sq]; omega)
      have hmod0 : k % p ≠ 0 := fun h => hkndvd (Nat.dvd_of_mod_eq_zero h)
      have hmod_lt : k % p < p := Nat.mod_lt k hp.pos
      have hp_eq : p = (p - 1) + 1 := by omega
      have hk_eq : k = (k / p) * (p - 1) + (k / p + k % p) := by
        have hdm := Nat.div_add_mod k p
        calc
          k = p * (k / p) + k % p := hdm.symm
          _ = ((p - 1) + 1) * (k / p) + k % p := by nth_rw 1 [hp_eq]
          _ = (k / p) * (p - 1) + (k / p + k % p) := by ring
      have hev : Even ((k / p) * (p - 1)) := heven_p1.mul_left (k / p)
      have hodd_sum : Odd (k / p + k % p) := by
        rcases Nat.even_or_odd (k / p + k % p) with h | h
        · rw [hk_eq] at hkodd
          exact absurd (hev.add h) (Nat.not_even_iff_odd.mpr hkodd)
        · exact h
      exact ⟨⟨hdiv_lt, ⟨by omega, by omega⟩⟩, hodd_sum⟩
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      have hle : x.1 * p + x.2 ≤ p ^ 2 - 1 := by
        have hx1 : x.1 ≤ p - 1 := by omega
        have hx2 : x.2 ≤ p - 1 := hx.1.2.2
        have hmul : x.1 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hx1
        have hp_eq : p = (p - 1) + 1 := by omega
        have hp2 : (p - 1) * p + (p - 1) = p ^ 2 - 1 := by
          have hsq : p * p = (p - 1) * p + p := by
            calc
              p * p = ((p - 1) + 1) * p := by nth_rw 1 [hp_eq]
              _ = (p - 1) * p + p := by ring
          rw [sq, hsq]
          omega
        omega
      have hodd_k : Odd (x.1 * p + x.2) := by
        have hp_eq : p = (p - 1) + 1 := by omega
        have hk_eq : x.1 * p + x.2 = x.1 * (p - 1) + (x.1 + x.2) := by
          calc
            x.1 * p + x.2 = x.1 * ((p - 1) + 1) + x.2 := by nth_rw 1 [hp_eq]
            _ = x.1 * (p - 1) + (x.1 + x.2) := by ring
        rw [hk_eq]
        exact (heven_p1.mul_left x.1).add_odd hx.2
      have hndvd_k : ¬ p ∣ x.1 * p + x.2 := by
        intro hd
        have hr : p ∣ x.2 := (Nat.dvd_add_right (dvd_mul_left p x.1)).mp hd
        exact Nat.not_dvd_of_pos_of_lt hx.1.2.1 (by omega : x.2 < p) hr
      exact ⟨⟨⟨by omega, hle⟩, hodd_k⟩, hndvd_k⟩
    · intro k _
      have h := Nat.div_add_mod k p
      rw [mul_comm] at h
      exact h
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
      have hxp : x.2 < p := by omega
      ext
      · dsimp only
        rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hxp, zero_add]
      · dsimp only
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxp]
    · intro k _
      have h := Nat.div_add_mod k p
      rw [mul_comm] at h
      conv_rhs => rw [h]
  rw [hreindex]
  let H : ℕ → ℚ := fun a => ∑ c ∈ Finset.Icc 1 a, (1 : ℚ) / (c : ℚ)
  have hH_val0 : ∀ a, a < p → ValGe p 0 (H a) := by
    intro a ha
    refine valGe_sum _ _ fun c hc => ?_
    rw [Finset.mem_Icc] at hc
    exact valGe_div_nat_of_not_dvd (Nat.not_dvd_of_pos_of_lt hc.1 (by omega)) (by simpa using valGe_natCast 1)
  let t1 : ℚ := ∑ x ∈ S_idx, (1 : ℚ) / (x.2 : ℚ) ^ 2
  let t2 : ℚ := ∑ x ∈ S_idx, (p : ℚ) * H x.1 / (x.2 : ℚ) ^ 2
  let t3 : ℚ := ∑ x ∈ S_idx, 2 * (x.1 : ℚ) * p / (x.2 : ℚ) ^ 3
  have happrox : ValGe p 2
      ((∑ x ∈ S_idx,
          ((p ^ 2 - 1).choose (x.1 * p + x.2 - 1) : ℚ) / ((x.1 * p + x.2 : ℕ) : ℚ) ^ 2) -
        (t1 - t2 - t3)) := by
    have hsub :
        (∑ x ∈ S_idx,
            ((p ^ 2 - 1).choose (x.1 * p + x.2 - 1) : ℚ) / ((x.1 * p + x.2 : ℕ) : ℚ) ^ 2) -
          (t1 - t2 - t3) =
        ∑ x ∈ S_idx,
          (((p ^ 2 - 1).choose (x.1 * p + x.2 - 1) : ℚ) / ((x.1 * p + x.2 : ℕ) : ℚ) ^ 2 -
            ((1 : ℚ) / (x.2 : ℚ) ^ 2 - (p : ℚ) * H x.1 / (x.2 : ℚ) ^ 2 -
              2 * (x.1 : ℚ) * p / (x.2 : ℚ) ^ 3)) := by
      dsimp only [t1, t2, t3]
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub]
    refine valGe_sum _ _ fun x hx => ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hx1, ⟨hx21, hx22⟩⟩, hxodd⟩
    set a := x.1
    set b := x.2
    let A : ℚ := ((p ^ 2 - 1).choose (a * p + b - 1) : ℚ)
    let A₀ : ℚ := 1 - (p : ℚ) * H a
    let B : ℚ := (1 : ℚ) / ((a * p + b : ℕ) : ℚ) ^ 2
    let B₀ : ℚ := (1 : ℚ) / (b : ℚ) ^ 2 - 2 * (a : ℚ) * p / (b : ℚ) ^ 3
    have hA : ValGe p 0 A := valGe_natCast _
    have hAA₀ : ValGe p 2 (A - A₀) := choose_p_sq_approx hp hp5 hx1 hx21 hx22 hxodd
    have hBB₀ : ValGe p 2 (B - B₀) := inv_sq_shift_approx hp hx21 hx22
    have hnd_b3 : ¬ p ∣ b ^ 3 := fun hd =>
      Nat.not_dvd_of_pos_of_lt hx21 (by omega : b < p) (hp.dvd_of_dvd_pow hd)
    have hnd_b2 : ¬ p ∣ b ^ 2 := fun hd =>
      Nat.not_dvd_of_pos_of_lt hx21 (by omega : b < p) (hp.dvd_of_dvd_pow hd)
    have hB₀ : ValGe p 0 B₀ := by
      refine valGe_sub ?_ ?_
      · exact valGe_div_nat_of_not_dvd hnd_b2 (by simpa using valGe_natCast 1)
      · exact valGe_div_nat_of_not_dvd hnd_b3
          (valGe_mul (valGe_mul (valGe_natCast 2) (valGe_natCast a)) (valGe_natCast p))
    have hprod := valGe_prod_approx hA hAA₀ hBB₀ hB₀
    have hcross : ValGe p 2 ((2 * (a : ℚ) * (p : ℚ) ^ 2 * H a) / ((b ^ 3 : ℕ) : ℚ)) := by
      refine valGe_div_nat_of_not_dvd hnd_b3 ?_
      have h2ap : ValGe p 2 ((2 * (a : ℚ)) * (p : ℚ) ^ 2) := by
        simpa [mul_assoc] using valGe_mul (valGe_mul (valGe_natCast 2) (valGe_natCast a)) (valGe_pow_prime 2)
      simpa [mul_assoc] using valGe_mul h2ap (hH_val0 a hx1)
    have hid :
        A / ((a * p + b : ℕ) : ℚ) ^ 2 -
            ((1 : ℚ) / (b : ℚ) ^ 2 - (p : ℚ) * H a / (b : ℚ) ^ 2 -
              2 * (a : ℚ) * p / (b : ℚ) ^ 3) =
          (A * B - A₀ * B₀) + ((2 * (a : ℚ) * (p : ℚ) ^ 2 * H a) / ((b ^ 3 : ℕ) : ℚ)) := by
      dsimp only [A₀, B, B₀]
      push_cast
      ring
    rw [hid]
    exact valGe_add hprod hcross
  let E_A := (Finset.range p).filter Even
  let O_A := (Finset.range p).filter Odd
  let O_B := (Finset.Icc 1 (p - 1)).filter Odd
  let E_B := (Finset.Icc 1 (p - 1)).filter Even
  have hS_idx_eq : S_idx = (E_A ×ˢ O_B) ∪ (O_A ×ˢ E_B) := by
    ext x
    simp only [S_idx, E_A, O_A, O_B, E_B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    rcases Nat.even_or_odd x.1 with ha | ha <;> rcases Nat.even_or_odd x.2 with hb | hb <;>
      simp [ha, hb, Nat.not_even_iff_odd.mpr, Nat.not_odd_iff_even.mpr, parity_simps]
  have hS_disj : Disjoint (E_A ×ˢ O_B) (O_A ×ˢ E_B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_product] at hx1 hx2
    have he : Even x.1 := (Finset.mem_filter.mp hx1.1).2
    have ho : Odd x.1 := (Finset.mem_filter.mp hx2.1).2
    exact (Nat.not_even_iff_odd.mpr ho) he
  have hsplit_sum : ∀ (f₁ : ℕ → ℚ) (f₂ : ℕ → ℚ),
      ∑ x ∈ S_idx, f₁ x.1 * f₂ x.2 =
        (∑ a ∈ E_A, f₁ a) * (∑ b ∈ O_B, f₂ b) + (∑ a ∈ O_A, f₁ a) * (∑ b ∈ E_B, f₂ b) := by
    intro f₁ f₂
    rw [hS_idx_eq, Finset.sum_union hS_disj, Finset.sum_product, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  let S2_odd := ∑ b ∈ O_B, (1 : ℚ) / (b : ℚ) ^ 2
  let S2_even := ∑ b ∈ E_B, (1 : ℚ) / (b : ℚ) ^ 2
  let S3_odd := ∑ b ∈ O_B, (1 : ℚ) / (b : ℚ) ^ 3
  let S3_even := ∑ b ∈ E_B, (1 : ℚ) / (b : ℚ) ^ 3
  obtain ⟨hS2_odd, hS2_even⟩ := valGe_sum_inv_sq_odd_even hp hp5
  have ht2_val : ValGe p 2 t2 := by
    have heq : t2 =
        (p : ℚ) * ((∑ a ∈ E_A, H a) * S2_odd + (∑ a ∈ O_A, H a) * S2_even) := by
      have hs := hsplit_sum (fun a => (p : ℚ) * H a) (fun b => (1 : ℚ) / (b : ℚ) ^ 2)
      have ht2' : t2 = ∑ x ∈ S_idx, ((p : ℚ) * H x.1) * ((1 : ℚ) / (x.2 : ℚ) ^ 2) := by
        dsimp only [t2]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [ht2', hs]
      simp_rw [← Finset.mul_sum]
      dsimp only [S2_odd, S2_even]
      ring
    rw [heq]
    have hE_val0 : ValGe p 0 (∑ a ∈ E_A, H a) :=
      valGe_sum _ _ fun a ha => hH_val0 a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have hO_val0 : ValGe p 0 (∑ a ∈ O_A, H a) :=
      valGe_sum _ _ fun a ha => hH_val0 a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have h1 := valGe_mul hE_val0 hS2_odd
    have h2 := valGe_mul hO_val0 hS2_even
    rw [zero_add] at h1 h2
    exact valGe_mul valGe_prime (valGe_add h1 h2)
  let q := (p - 1) / 2
  have hp_q : 2 * q + 1 = p := by
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have hp_qQ : (p : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hp_q.symm
  have hE_card : (E_A.card : ℚ) = (q : ℚ) + 1 := by
    have : E_A.card = q + 1 := by simpa [E_A, hp_q] using card_filter_even_range q
    exact_mod_cast this
  have hO_card : (O_A.card : ℚ) = (q : ℚ) := by
    have : O_A.card = q := by simpa [O_A, hp_q] using card_filter_odd_range q
    exact_mod_cast this
  have hE_sum : ∑ a ∈ E_A, (a : ℚ) = (q : ℚ) * ((q : ℚ) + 1) := by
    simpa [E_A, hp_q] using sum_filter_even_range q
  have hO_sum : ∑ a ∈ O_A, (a : ℚ) = (q : ℚ) ^ 2 := by
    simpa [O_A, hp_q] using sum_filter_odd_range q
  have ht1_eq : t1 = ((q : ℚ) + 1) * S2_odd + (q : ℚ) * S2_even := by
    have hs := hsplit_sum (fun _ => (1 : ℚ)) (fun b => (1 : ℚ) / (b : ℚ) ^ 2)
    have ht1' : t1 = ∑ x ∈ S_idx, (1 : ℚ) * ((1 : ℚ) / (x.2 : ℚ) ^ 2) := by
      dsimp only [t1]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [ht1', hs]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hE_card, hO_card]
  have ht3_eq : t3 = 2 * (p : ℚ) * ((q : ℚ) * ((q : ℚ) + 1) * S3_odd + (q : ℚ) ^ 2 * S3_even) := by
    have hs := hsplit_sum (fun a => 2 * (a : ℚ) * (p : ℚ)) (fun b => (1 : ℚ) / (b : ℚ) ^ 3)
    have ht3' : t3 = ∑ x ∈ S_idx, (2 * (x.1 : ℚ) * (p : ℚ)) * ((1 : ℚ) / (x.2 : ℚ) ^ 3) := by
      dsimp only [t3]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [ht3', hs]
    have hs1 : ∑ a ∈ E_A, 2 * (a : ℚ) * (p : ℚ) = 2 * (p : ℚ) * ((q : ℚ) * ((q : ℚ) + 1)) := by
      rw [← hE_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hs2 : ∑ a ∈ O_A, 2 * (a : ℚ) * (p : ℚ) = 2 * (p : ℚ) * (q : ℚ) ^ 2 := by
      rw [← hO_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hs1, hs2]
    dsimp only [S3_odd, S3_even]
    ring
  have ht13_eq :
      t1 - t3 =
        (p : ℚ) * S2_odd +
        (q : ℚ) * (S2_even - (S2_odd + 2 * (p : ℚ) * S3_odd)) -
        2 * (p : ℚ) * (q : ℚ) ^ 2 * (S3_even + S3_odd) := by
    rw [ht1_eq, ht3_eq, hp_qQ]
    ring
  have ht13_val : ValGe p 2 (t1 - t3) := by
    rw [ht13_eq]
    refine valGe_sub (valGe_add ?_ ?_) ?_
    · exact valGe_mul valGe_prime hS2_odd
    · have hm := valGe_mul (valGe_natCast (p := p) q) (valGe_sum_inv_sq_even_sub hp hp5)
      rwa [zero_add] at hm
    · have h1 := valGe_mul valGe_prime (valGe_sum_inv_cube_even_add_odd hp hp5)
      have h0 : ValGe p 0 (2 * (q : ℚ) ^ 2) :=
        valGe_mul (valGe_natCast 2) (valGe_pow_natCast q 2)
      have hcomb := valGe_mul h0 h1
      have hid : 2 * (q : ℚ) ^ 2 * ((p : ℚ) * (S3_even + S3_odd)) =
          2 * (p : ℚ) * (q : ℚ) ^ 2 * (S3_even + S3_odd) := by ring
      rw [hid] at hcomb
      simpa using hcomb
  have htot_val : ValGe p 2 (t1 - t2 - t3) := by
    have : t1 - t2 - t3 = (t1 - t3) - t2 := by ring
    rw [this]
    exact valGe_sub ht13_val ht2_val
  have hfin := valGe_add happrox htot_val
  simpa [sub_add_cancel] using hfin

private lemma valGe_termB {p i : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hi : 1 ≤ i) :
    ValGe p 6 ((p ^ (i + 1) : ℚ) *
      ∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
        ((p ^ (i + 1)).choose k : ℚ) / k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrew :
      (p ^ (i + 1) : ℚ) *
          ∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
            ((p ^ (i + 1)).choose k : ℚ) / k =
        ((p ^ (i + 1) : ℚ) ^ 2) *
          ∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
            ((p ^ (i + 1) - 1).choose (k - 1) : ℚ) / (k : ℚ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1.1.1
    have hpow : 1 ≤ p ^ (i + 1) := Nat.one_le_pow (i + 1) p hp.pos
    have habs : ((p ^ (i + 1)).choose k : ℚ) * k =
        (p ^ (i + 1) : ℚ) * ((p ^ (i + 1) - 1).choose (k - 1) : ℚ) := by
      have h := Nat.add_one_mul_choose_eq (p ^ (i + 1) - 1) (k - 1)
      rw [Nat.sub_add_cancel hpow, Nat.sub_add_cancel hk1] at h
      exact_mod_cast h.symm
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    linarith
  rw [hrew]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have h4 : ValGe p 4 ((p ^ (1 + 1) : ℚ) ^ 2) := by
      have : ((p ^ (1 + 1) : ℚ) ^ 2) = (p : ℚ) ^ 4 := by ring
      rw [this]
      exact valGe_pow_prime 4
    have h2 : ValGe p 2
        (∑ k ∈ ((Finset.Icc 1 (p ^ (1 + 1) - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
          ((p ^ (1 + 1) - 1).choose (k - 1) : ℚ) / (k : ℚ) ^ 2) := by
      simpa using valGe_S_B_one hp hp5
    simpa using valGe_mul h4 h2
  · have h6 : ValGe p 6 ((p ^ (i + 1) : ℚ) ^ 2) := by
      have : ((p ^ (i + 1) : ℚ) ^ 2) = (p : ℚ) ^ (2 * (i + 1)) := by ring
      rw [this]
      exact valGe_mono (by omega : (6 : ℤ) ≤ (2 * (i + 1) : ℕ)) (valGe_pow_prime (2 * (i + 1)))
    have h0 : ValGe p 0
        (∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
          ((p ^ (i + 1) - 1).choose (k - 1) : ℚ) / (k : ℚ) ^ 2) := by
      refine valGe_sum _ _ fun k hk => ?_
      rw [Finset.mem_filter] at hk
      have hnd : ¬ p ∣ k ^ 2 := fun hd => hk.2 (hp.dvd_of_dvd_pow hd)
      simpa using valGe_div_nat_of_not_dvd hnd (valGe_natCast _)
    simpa using valGe_mul h6 h0

end OMA.P_oeis_a332786_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a332786_R1_H1_R2.H1 := by
  intro p i hp hp5 hi
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpi_odd : Odd (p ^ i) := hp_odd.pow
  have hsplit := OMA.P_oeis_a332786_R1_H1_R2_H1.diff_split hp_odd hpi_odd
  have hpi1 : p * p ^ i = p ^ (i + 1) := by ring
  have hsplit' :
      ((p ^ (i + 1) : ℚ) * ((-1 / (p ^ (i + 1) : ℚ) : ℚ) +
          ∑ j ∈ Finset.Icc 1 (p ^ (i + 1)), (2 : ℚ) ^ (j - 1) / j)) -
        ((p ^ i : ℚ) * ((-1 / (p ^ i : ℚ) : ℚ) +
          ∑ j ∈ Finset.Icc 1 (p ^ i), (2 : ℚ) ^ (j - 1) / j)) =
      (∑ m ∈ (Finset.Icc 1 (p ^ i - 1)).filter Odd,
        ((p ^ i : ℚ) / m) * (((p ^ (i + 1)).choose (p * m) : ℚ) - ((p ^ i).choose m : ℚ))) +
      (p ^ (i + 1) : ℚ) *
        ∑ k ∈ ((Finset.Icc 1 (p ^ (i + 1) - 1)).filter Odd).filter (fun k => ¬ p ∣ k),
          ((p ^ (i + 1)).choose k : ℚ) / k := by
    have hpowq : (p : ℚ) * (p ^ i : ℚ) = (p ^ (i + 1) : ℚ) := by ring
    simpa [hpi1, hpowq] using hsplit
  dsimp only
  rw [show ((p ^ (i + 1) : ℕ) : ℚ) = (p ^ (i + 1) : ℚ) by norm_cast,
      show ((p ^ i : ℕ) : ℚ) = (p ^ i : ℚ) by norm_cast, hsplit']
  exact OMA.P_oeis_a332786_R1_H1_R2_H1.valGe_add
    (OMA.P_oeis_a332786_R1_H1_R2_H1.valGe_termA hp hp5 hi)
    (OMA.P_oeis_a332786_R1_H1_R2_H1.valGe_termB hp hp5 hi)
