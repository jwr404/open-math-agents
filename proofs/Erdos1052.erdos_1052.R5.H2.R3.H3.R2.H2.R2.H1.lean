import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2

open scoped BigOperators

namespace OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2_H1

private lemma pow_one_add_inv_le (m r : ℕ) (hm : 1 ≤ m) :
    (1 + (1 : ℚ) / m) ^ r ≤ 1 + ((2 ^ r : ℚ) - 1) / m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1m : (1 : ℚ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm)
    have hpow2 : (1 : ℚ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have hcoeff_nonneg : 0 ≤ ((2 ^ r : ℚ) - 1) / m := by positivity
    have hstep1 :
        (1 + (1 : ℚ) / m) ^ (r + 1) ≤ (1 + ((2 ^ r : ℚ) - 1) / m) * (1 + (1 : ℚ) / m) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    have hcross : (((2 ^ r : ℚ) - 1) / m) * ((1 : ℚ) / m) ≤ ((2 ^ r : ℚ) - 1) / m :=
      mul_le_of_le_one_right hcoeff_nonneg h1m
    have hstep2 :
        (1 + ((2 ^ r : ℚ) - 1) / m) * (1 + (1 : ℚ) / m) ≤
          1 + ((2 ^ (r + 1) : ℚ) - 1) / m := by
      have hid :
          (1 + ((2 ^ r : ℚ) - 1) / m) * (1 + (1 : ℚ) / m) =
            1 + ((2 ^ r : ℚ) / m + (((2 ^ r : ℚ) - 1) / m) * ((1 : ℚ) / m)) := by
        ring
      have hid2 :
          (1 : ℚ) + ((2 ^ (r + 1) : ℚ) - 1) / m =
            1 + ((2 ^ r : ℚ) / m + ((2 ^ r : ℚ) - 1) / m) := by
        rw [pow_succ']
        ring
      rw [hid, hid2]
      linarith
    exact hstep1.trans hstep2

private lemma prod_one_le_of_one_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc
      (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ f a * ∏ i ∈ s, f i := mul_le_mul ha1 hs1 (by norm_num) (by linarith)

open Classical in
private theorem prod_one_add_inv_bound :
    ∀ k : ℕ, ∀ q : ℚ, 1 < q → ∃ B : ℕ, ∀ (s : Finset ℕ) (y : ℕ → ℕ),
      s.card ≤ k → (∀ i ∈ s, 0 < y i) →
      (∏ i ∈ s, (1 + (1 : ℚ) / y i)) = q →
      (∏ i ∈ s, y i) ≤ B := by
  intro k
  induction k with
  | zero =>
    intro q hq
    refine ⟨0, fun s y hs _ hprod => ?_⟩
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    simp at hprod
    linarith
  | succ k ih =>
    intro q hq
    let M : ℕ := ⌈((2 ^ (k + 1) : ℚ) - 1) / (q - 1)⌉₊
    let boundOf : ℕ → ℕ := fun m =>
      if hm : 1 < q / (1 + (1 : ℚ) / m) then
        m * Classical.choose (ih (q / (1 + (1 : ℚ) / m)) hm)
      else m
    refine ⟨(Finset.Icc 1 M).sup boundOf, ?_⟩
    intro s y hs hy hprod
    have hne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst s
      simp at hprod
      linarith
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s y hne
    let m : ℕ := y i₀
    have hm_pos : 0 < m := hy i₀ hi₀
    have hm_rat_pos : (0 : ℚ) < m := by exact_mod_cast hm_pos
    have hpow_le : q ≤ (1 + (1 : ℚ) / m) ^ (k + 1) := by
      have hterm_le :
          ∀ i ∈ s, 1 + (1 : ℚ) / y i ≤ 1 + (1 : ℚ) / m := by
        intro i hi
        have hyle : m ≤ y i := hmin i hi
        have hdiv : (1 : ℚ) / y i ≤ (1 : ℚ) / m :=
          one_div_le_one_div_of_le hm_rat_pos (by exact_mod_cast hyle)
        linarith
      have hprod_le :
          (∏ i ∈ s, (1 + (1 : ℚ) / y i)) ≤ ∏ _i ∈ s, (1 + (1 : ℚ) / m) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hterm_le
      have hconst : (∏ _i ∈ s, (1 + (1 : ℚ) / m)) = (1 + (1 : ℚ) / m) ^ s.card := by
        rw [Finset.prod_const]
      have hge1 : (1 : ℚ) ≤ 1 + (1 : ℚ) / m := by
        have : (0 : ℚ) ≤ (1 : ℚ) / m := by positivity
        linarith
      have hpow_mono : (1 + (1 : ℚ) / m) ^ s.card ≤ (1 + (1 : ℚ) / m) ^ (k + 1) :=
        pow_le_pow_right₀ hge1 hs
      rw [hprod, hconst] at hprod_le
      exact hprod_le.trans hpow_mono
    have hrat_le : q ≤ 1 + ((2 ^ (k + 1) : ℚ) - 1) / m :=
      hpow_le.trans (pow_one_add_inv_le m (k + 1) hm_pos)
    have hm_le_rat : (m : ℚ) ≤ ((2 ^ (k + 1) : ℚ) - 1) / (q - 1) := by
      have hqm : q - 1 ≤ ((2 ^ (k + 1) : ℚ) - 1) / m := by linarith
      have hmul : (q - 1) * m ≤ (2 ^ (k + 1) : ℚ) - 1 :=
        (le_div_iff₀ hm_rat_pos).mp hqm
      exact (le_div_iff₀' (sub_pos.mpr hq)).mpr hmul
    have hm_le : m ≤ M := by
      dsimp [M]
      exact Nat.cast_le.mp (hm_le_rat.trans (Nat.le_ceil _))
    have hm_mem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩
    let s' := s.erase i₀
    have hs' : s'.card ≤ k := by
      have hcard := Finset.card_erase_add_one hi₀
      dsimp [s']
      omega
    have hsplit_q :
        (1 + (1 : ℚ) / m) * (∏ i ∈ s', (1 + (1 : ℚ) / y i)) = q := by
      change (1 + (1 : ℚ) / y i₀) * (∏ i ∈ s.erase i₀, (1 + (1 : ℚ) / y i)) = q
      rw [Finset.mul_prod_erase s (fun i => 1 + (1 : ℚ) / y i) hi₀, hprod]
    have hsplit_y : m * (∏ i ∈ s', y i) = ∏ i ∈ s, y i := by
      change y i₀ * (∏ i ∈ s.erase i₀, y i) = ∏ i ∈ s, y i
      exact Finset.mul_prod_erase s y hi₀
    have hm1_pos : (0 : ℚ) < 1 + (1 : ℚ) / m := by positivity
    have hprod' : (∏ i ∈ s', (1 + (1 : ℚ) / y i)) = q / (1 + (1 : ℚ) / m) :=
      eq_div_of_mul_eq hm1_pos.ne' (by linarith)
    have hbound_m : (∏ i ∈ s, y i) ≤ boundOf m := by
      by_cases hq' : 1 < q / (1 + (1 : ℚ) / m)
      · have hih :=
          Classical.choose_spec (ih (q / (1 + (1 : ℚ) / m)) hq') s' y hs'
            (fun i hi => hy i (Finset.erase_subset _ _ hi)) hprod'
        have hmul := Nat.mul_le_mul_left m hih
        rw [hsplit_y] at hmul
        dsimp [boundOf]
        rw [dif_pos hq']
        exact hmul
      · have hs'_empty : s' = ∅ := by
          by_contra hne'
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have hj_pos : 0 < y j := hy j (Finset.erase_subset _ _ hj)
          have h1j : 1 < 1 + (1 : ℚ) / y j := by
            have : (0 : ℚ) < (1 : ℚ) / y j := by positivity
            linarith
          have hrest : 1 ≤ ∏ i ∈ s'.erase j, (1 + (1 : ℚ) / y i) :=
            prod_one_le_of_one_le _ _ fun i _ => by
              have : (0 : ℚ) ≤ (1 : ℚ) / y i := by positivity
              linarith
          have hbig : 1 < ∏ i ∈ s', (1 + (1 : ℚ) / y i) := by
            rw [← Finset.mul_prod_erase s' (fun i => 1 + (1 : ℚ) / y i) hj]
            exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left hrest (by positivity))
          rw [hprod'] at hbig
          exact hq' hbig
        have hsy : (∏ i ∈ s, y i) = m := by
          rw [← hsplit_y, hs'_empty, Finset.prod_empty, mul_one]
        rw [hsy]
        dsimp [boundOf]
        rw [dif_neg hq']
    exact hbound_m.trans (Finset.le_sup (f := boundOf) hm_mem)

private theorem target :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2.H1 := by
  intro K
  obtain ⟨B, hB⟩ := prod_one_add_inv_bound (K + 1) 2 (by norm_num)
  refine ⟨B, ?_⟩
  intro s x t hs heq
  have hpos_lhs : 0 < (∏ i ∈ s, (1 + x i)) * (1 + t) :=
    Nat.mul_pos (Finset.prod_pos fun _ _ => Nat.add_pos_left Nat.zero_lt_one _)
      (Nat.add_pos_left Nat.zero_lt_one _)
  have hpos_rhs : 0 < 2 * (∏ i ∈ s, x i) * t := by omega
  have ht_pos : 0 < t := by
    by_contra ht0
    have : t = 0 := by omega
    simp [this] at hpos_rhs
  have hx_pos : ∀ i ∈ s, 0 < x i := by
    intro i hi
    by_contra hxi
    have h0 : x i = 0 := by omega
    have hz : (∏ j ∈ s, x j) = 0 := Finset.prod_eq_zero hi h0
    simp [hz] at hpos_rhs
  let j₀ : ℕ := s.sup id + 1
  have hj₀ : j₀ ∉ s := by
    intro hj
    have hle : j₀ ≤ s.sup id := Finset.le_sup (f := id) hj
    omega
  let s' : Finset ℕ := insert j₀ s
  let y : ℕ → ℕ := Function.update x j₀ t
  have hs' : s'.card ≤ K + 1 := by
    dsimp [s']
    rw [Finset.card_insert_of_notMem hj₀]
    omega
  have hy_pos : ∀ i ∈ s', 0 < y i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · simpa [y] using ht_pos
    · have hne : i ≠ j₀ := fun h => hj₀ (h ▸ his)
      simpa [y, hne] using hx_pos i his
  have hy_num :
      (∏ i ∈ s', ((1 + y i : ℕ) : ℚ)) =
        (∏ i ∈ s, ((1 + x i : ℕ) : ℚ)) * ((1 + t : ℕ) : ℚ) := by
    have h1 : (∏ i ∈ s', (1 + y i)) = (1 + t) * ∏ i ∈ s, (1 + x i) := by
      dsimp [s', y]
      rw [Finset.prod_insert hj₀, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
      simp [Function.update_of_ne hne]
    exact_mod_cast (h1.trans (Nat.mul_comm _ _))
  have hy_den :
      (∏ i ∈ s', (y i : ℚ)) = (∏ i ∈ s, (x i : ℚ)) * (t : ℚ) := by
    have h1 : (∏ i ∈ s', y i) = t * ∏ i ∈ s, x i := by
      dsimp [s', y]
      rw [Finset.prod_insert hj₀, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
      simp [Function.update_of_ne hne]
    exact_mod_cast (h1.trans (Nat.mul_comm _ _))
  have hprod_q : (∏ i ∈ s', (1 + (1 : ℚ) / y i)) = 2 := by
    have hterm : ∀ i ∈ s', (1 + (1 : ℚ) / y i) = ((1 + y i : ℕ) : ℚ) / (y i : ℚ) := by
      intro i hi
      have hyi : (y i : ℚ) ≠ 0 := by exact_mod_cast (hy_pos i hi).ne'
      push_cast
      field_simp [hyi]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hy_num, hy_den]
    have hden_pos : (0 : ℚ) < (∏ i ∈ s, (x i : ℚ)) * (t : ℚ) :=
      mul_pos (Finset.prod_pos fun i hi => by exact_mod_cast hx_pos i hi)
        (by exact_mod_cast ht_pos)
    have hcast :
        (∏ i ∈ s, ((1 + x i : ℕ) : ℚ)) * ((1 + t : ℕ) : ℚ) =
          2 * ((∏ i ∈ s, (x i : ℚ)) * (t : ℚ)) := by
      exact_mod_cast (heq.trans (by ring))
    rw [hcast]
    exact mul_div_cancel_right₀ _ hden_pos.ne'
  have hy_prod_nat : (∏ i ∈ s', y i) = t * ∏ i ∈ s, x i := by
    dsimp [s', y]
    rw [Finset.prod_insert hj₀, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
    simp [Function.update_of_ne hne]
  have hle_B : (∏ i ∈ s', y i) ≤ B := hB s' y hs' hy_pos hprod_q
  rw [hy_prod_nat] at hle_B
  calc
    (∏ i ∈ s, x i) = 1 * (∏ i ∈ s, x i) := (Nat.one_mul _).symm
    _ ≤ t * (∏ i ∈ s, x i) := Nat.mul_le_mul_right _ ht_pos
    _ ≤ B := hle_B

end OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2.H1 :=
  OMA.P_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2_H1.target
