import OMAReductions.R_mo_209236_R1

namespace OMA.P_mo_209236_R1_H1

open OMA.S_mo_209236 Filter Topology
open scoped BigOperators

private lemma exists_nonvanishing_dir (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, d ≠ (0, 0)) :
    ∃ t : ℝ × ℝ, ∀ d ∈ D,
      Complex.exp (((d.1 * t.1 + d.2 * t.2 : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  classical
  let bad : Finset ℝ := D.image (fun d => -d.1 / d.2)
  let s : ℝ := (∑ r ∈ bad, |r|) + 1
  have hs_ne (d : ℝ × ℝ) (hd : d ∈ D) : d.1 + d.2 * s ≠ 0 := by
    intro hzero
    by_cases hd2 : d.2 = 0
    · rw [hd2, zero_mul, add_zero] at hzero
      exact hD d hd (Prod.ext hzero hd2)
    · have hs_eq : s = -d.1 / d.2 := by
        rw [eq_div_iff hd2]
        linarith
      have hmem : s ∈ bad := Finset.mem_image.mpr ⟨d, hd, hs_eq.symm⟩
      have hle : |s| ≤ ∑ r ∈ bad, |r| :=
        Finset.single_le_sum (f := fun r : ℝ => |r|) (fun _ _ => abs_nonneg _) hmem
      linarith [le_abs_self s]
  let ρ (d : ℝ × ℝ) : ℝ := d.1 + d.2 * s
  let denom : ℝ := 1 + ∑ d ∈ D, |ρ d|
  have hdenom_pos : 0 < denom :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let h : ℝ := Real.pi / denom
  have hh_pos : 0 < h := div_pos Real.pi_pos hdenom_pos
  refine ⟨(h, h * s), fun d hd => ?_⟩
  let y : ℝ := d.1 * h + d.2 * (h * s)
  have hy_eq : y = h * ρ d := by dsimp [y, ρ]; ring
  have hy_ne : y ≠ 0 := by
    rw [hy_eq]
    exact mul_ne_zero hh_pos.ne' (hs_ne d hd)
  have hy_abs : |y| < Real.pi := by
    have hρ_le : |ρ d| ≤ ∑ d' ∈ D, |ρ d'| :=
      Finset.single_le_sum (f := fun d' => |ρ d'|) (fun _ _ => abs_nonneg _) hd
    have hρ_lt : |ρ d| < denom := by dsimp [denom]; linarith
    rw [hy_eq, abs_mul, abs_of_pos hh_pos]
    calc (Real.pi / denom) * |ρ d| < (Real.pi / denom) * denom :=
          mul_lt_mul_of_pos_left hρ_lt hh_pos
      _ = Real.pi := div_mul_cancel₀ Real.pi hdenom_pos.ne'
  intro hexp
  have him := congrArg Complex.im hexp
  change (Complex.exp ((y : ℂ) * Complex.I)).im = (1 : ℂ).im at him
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  rcases lt_or_gt_of_ne hy_ne with hneg | hpos
  · have hsin : 0 < Real.sin (-y) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [neg_le_abs y])
    rw [Real.sin_neg, him, neg_zero] at hsin
    exact lt_irrefl 0 hsin
  · have hsin : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [le_abs_self y])
    linarith

private lemma parseval_trig_poly {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (d : ι → ℂ) (ω : ι → ℝ × ℝ) (hinj : Set.InjOn ω (S : Set ι))
    {η : ℝ} (hη : 0 < η) :
    ∃ x : ℝ × ℝ, (∑ m ∈ S, ‖d m‖ ^ 2) - η <
      ‖∑ m ∈ S, d m * Complex.exp ((((ω m).1 * x.1 + (ω m).2 * x.2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  classical
  let off : Finset (ι × ι) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let D : Finset (ℝ × ℝ) :=
    off.image (fun p => ((ω p.1).1 - (ω p.2).1, (ω p.1).2 - (ω p.2).2))
  have hD : ∀ v ∈ D, v ≠ (0, 0) := by
    rintro v hv
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpSS, hpne⟩
    rcases Finset.mem_product.mp hpSS with ⟨hp1, hp2⟩
    intro heq
    exact hpne (hinj hp1 hp2 (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst heq))
      (sub_eq_zero.mp (congrArg Prod.snd heq))))
  obtain ⟨t, ht⟩ := exists_nonvanishing_dir D hD
  let e (m : ι) : ℂ := Complex.exp ((((ω m).1 * t.1 + (ω m).2 * t.2 : ℝ) : ℂ) * Complex.I)
  let ζ (p : ι × ι) : ℂ := e p.1 * starRingEnd ℂ (e p.2)
  have hζ_eq (p : ι × ι) :
      ζ p = Complex.exp
        (((((ω p.1).1 - (ω p.2).1) * t.1 + ((ω p.1).2 - (ω p.2).2) * t.2 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ, e]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hζ_ne (p : ι × ι) (hp : p ∈ off) : ζ p ≠ 1 := by
    rw [hζ_eq]
    exact ht _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hζ_norm (p : ι × ι) : ‖ζ p‖ = 1 := by
    rw [hζ_eq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_diag (m : ι) : ζ (m, m) = 1 := by
    rw [hζ_eq]
    simp
  let P (n : ℕ) : ℂ := ∑ m ∈ S, d m * (e m) ^ n
  have hP_sq (n : ℕ) :
      ((‖P n‖ ^ 2 : ℝ) : ℂ) =
        (∑ m ∈ S, ((‖d m‖ ^ 2 : ℝ) : ℂ)) + ∑ p ∈ off, d p.1 * starRingEnd ℂ (d p.2) * (ζ p) ^ n := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    dsimp [P]
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm (p : ι × ι) :
        d p.1 * (e p.1) ^ n * (starRingEnd ℂ) (d p.2 * (e p.2) ^ n) =
          d p.1 * starRingEnd ℂ (d p.2) * (ζ p) ^ n := by
      rw [map_mul, map_pow]
      dsimp [ζ]
      rw [mul_pow]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => p.1 = p.2)]
    congr 1
    refine (Finset.sum_bij (fun m _ => (m, m)) ?_ ?_ ?_ ?_).symm
    · intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, rfl⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Prod.fst h
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨habSS, heq⟩
      dsimp at heq
      subst heq
      exact ⟨a, (Finset.mem_product.mp habSS).1, rfl⟩
    · intro m _
      rw [hζ_diag m, one_pow, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum_norm (M : ℕ) :
      ∑ n ∈ Finset.range M, ‖P n‖ ^ 2 =
        (M : ℝ) * (∑ m ∈ S, ‖d m‖ ^ 2) +
          (∑ p ∈ off, d p.1 * starRingEnd ℂ (d p.2) * ∑ n ∈ Finset.range M, (ζ p) ^ n).re := by
    have hC :
        ((∑ n ∈ Finset.range M, ‖P n‖ ^ 2 : ℝ) : ℂ) =
          ((M : ℂ) * ∑ m ∈ S, ((‖d m‖ ^ 2 : ℝ) : ℂ)) +
            ∑ p ∈ off, d p.1 * starRingEnd ℂ (d p.2) * ∑ n ∈ Finset.range M, (ζ p) ^ n := by
      rw [Complex.ofReal_sum]
      simp_rw [hP_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re] at hre
    have h1 : ((M : ℂ) * ∑ m ∈ S, ((‖d m‖ ^ 2 : ℝ) : ℂ)).re = (M : ℝ) * ∑ m ∈ S, ‖d m‖ ^ 2 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1] at hre
    exact hre
  let B : ℝ := ∑ p ∈ off, ‖d p.1‖ * ‖d p.2‖ * (2 / ‖ζ p - 1‖)
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have herr (M : ℕ) :
      |(∑ p ∈ off, d p.1 * starRingEnd ℂ (d p.2) * ∑ n ∈ Finset.range M, (ζ p) ^ n).re| ≤ B := by
    calc |(∑ p ∈ off, d p.1 * starRingEnd ℂ (d p.2) * ∑ n ∈ Finset.range M, (ζ p) ^ n).re|
        ≤ ‖∑ p ∈ off, d p.1 * starRingEnd ℂ (d p.2) * ∑ n ∈ Finset.range M, (ζ p) ^ n‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ p ∈ off, ‖d p.1 * starRingEnd ℂ (d p.2) * ∑ n ∈ Finset.range M, (ζ p) ^ n‖ :=
          norm_sum_le _ _
      _ ≤ B := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          rw [geom_sum_eq (hζ_ne p hp), norm_div]
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖(ζ p) ^ M - 1‖ ≤ ‖(ζ p) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, hζ_norm p, one_pow, norm_one]; norm_num
  let M : ℕ := ⌈B / η⌉₊ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_gt : B < (M : ℝ) * η := by
    have hceil : B / η < (M : ℝ) := by
      have := Nat.le_ceil (B / η)
      dsimp [M]
      push_cast
      linarith
    exact (div_lt_iff₀ hη).mp hceil
  have hsum_gt :
      ∑ n ∈ Finset.range M, ((∑ m ∈ S, ‖d m‖ ^ 2) - η) < ∑ n ∈ Finset.range M, ‖P n‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_norm M]
    have hre_lb := (abs_le.mp (herr M)).1
    linarith
  have hex : ∃ n ∈ Finset.range M, (∑ m ∈ S, ‖d m‖ ^ 2) - η < ‖P n‖ ^ 2 := by
    by_contra! hle
    exact not_lt_of_ge (Finset.sum_le_sum hle) hsum_gt
  obtain ⟨n, _, hn⟩ := hex
  refine ⟨((n : ℝ) * t.1, (n : ℝ) * t.2), ?_⟩
  have hPn_eq :
      P n = ∑ m ∈ S, d m *
        Complex.exp ((((ω m).1 * ((n : ℝ) * t.1) + (ω m).2 * ((n : ℝ) * t.2) : ℝ) : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [e]
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rwa [← hPn_eq]

private lemma bohr_norm_sq_gt {N : ℕ} (ω : Fin N → ℝ × ℝ) (ψ : Fin N → ℝ)
    (hind : ¬ ∃ z : Fin N → ℤ, z ≠ 0 ∧ (∑ j, (z j : ℝ) * (ω j).1) = 0 ∧
      (∑ j, (z j : ℝ) * (ω j).2) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ × ℝ, (1 + (N : ℝ)) ^ 2 - 2 * ε <
      ‖(1 : ℂ) + ∑ j : Fin N, Complex.exp ((((ω j).1 * x.1 + (ω j).2 * x.2 - ψ j : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  classical
  let L : ℝ := max 0 ((1 + (N : ℝ)) ^ 2 - 2 * ε)
  have hL_nn : 0 ≤ L := le_max_left _ _
  have hL_ge : (1 + (N : ℝ)) ^ 2 - 2 * ε ≤ L := le_max_right _ _
  have hN_pos : (0 : ℝ) < 1 + (N : ℝ) := by positivity
  let q : ℝ := L / (1 + (N : ℝ)) ^ 2
  have hq_nn : 0 ≤ q := div_nonneg hL_nn (sq_nonneg _)
  have hq_lt : q < 1 :=
    (div_lt_one (sq_pos_of_pos hN_pos)).mpr (max_lt (sq_pos_of_pos hN_pos) (by linarith))
  have hp_exists : ∃ p : ℕ, 1 ≤ p ∧ 2 * ((p + 1 : ℝ) ^ N) * q ^ p < 1 := by
    by_cases hq0 : q = 0
    · refine ⟨1, le_rfl, ?_⟩
      simp [hq0]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hlim := tendsto_pow_const_mul_const_pow_of_lt_one N hq_nn hq_lt
      have hlim2 : Tendsto (fun n : ℕ => (2 / q) * ((n : ℝ) ^ N * q ^ n)) atTop (𝓝 0) := by
        simpa [mul_zero] using hlim.const_mul (2 / q)
      obtain ⟨p0, hp0⟩ := eventually_atTop.mp (hlim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
      let p : ℕ := max p0 1
      refine ⟨p, le_max_right p0 1, ?_⟩
      have hval := hp0 (p + 1) (le_trans (le_max_left p0 1) (Nat.le_succ p))
      have hid : 2 * ((p + 1 : ℝ) ^ N) * q ^ p = (2 / q) * (((p + 1 : ℕ) : ℝ) ^ N * q ^ (p + 1)) := by
        rw [pow_succ']
        push_cast
        field_simp [hq_pos.ne']
      rw [hid]
      exact hval
  obtain ⟨p, hp1, hp_lt⟩ := hp_exists
  let K : Finset (Fin N → ℕ) := Fintype.piFinset (fun _ : Fin N => Finset.range (p + 1))
  have hK_card : K.card = (p + 1) ^ N := by simp [K]
  let count (f : Fin p → Option (Fin N)) : Fin N → ℕ :=
    fun j => (Finset.univ.filter (fun r => f r = some j)).card
  have hcount_mem (f : Fin p → Option (Fin N)) : count f ∈ K := by
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  let c (k : Fin N → ℕ) : ℕ :=
    (Finset.univ.filter (fun f : Fin p → Option (Fin N) => count f = k)).card
  have hc_sum : (∑ k ∈ K, (c k : ℝ)) = (1 + (N : ℝ)) ^ p := by
    have hnat : (N + 1) ^ p = ∑ k ∈ K, c k := by
      have hf := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin p → Option (Fin N)))) (t := K) (f := count)
        (fun f _ => hcount_mem f)
      simpa [c] using hf
    have hreal : ((N + 1 : ℕ) : ℝ) ^ p = ∑ k ∈ K, (c k : ℝ) := by
      exact_mod_cast hnat
    simpa [add_comm] using hreal.symm
  let d (k : Fin N → ℕ) : ℂ :=
    (c k : ℂ) * Complex.exp (((-∑ j : Fin N, (k j : ℝ) * ψ j : ℝ) : ℂ) * Complex.I)
  let Ω (k : Fin N → ℕ) : ℝ × ℝ :=
    (∑ j : Fin N, (k j : ℝ) * (ω j).1, ∑ j : Fin N, (k j : ℝ) * (ω j).2)
  have hΩ_inj : Set.InjOn Ω (K : Set (Fin N → ℕ)) := by
    intro k₁ _ k₂ _ heq
    by_contra hne
    let z : Fin N → ℤ := fun j => (k₁ j : ℤ) - (k₂ j : ℤ)
    have hz_ne : z ≠ 0 := by
      intro hz
      apply hne
      funext j
      have hj := congrFun hz j
      dsimp [z] at hj
      omega
    have h1 : (∑ j : Fin N, (z j : ℝ) * (ω j).1) = 0 := by
      have hfst := congrArg Prod.fst heq
      dsimp [Ω] at hfst
      have : (∑ j : Fin N, (z j : ℝ) * (ω j).1) =
          (∑ j : Fin N, (k₁ j : ℝ) * (ω j).1) - ∑ j : Fin N, (k₂ j : ℝ) * (ω j).1 := by
        simp_rw [z, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
      linarith
    have h2 : (∑ j : Fin N, (z j : ℝ) * (ω j).2) = 0 := by
      have hsnd := congrArg Prod.snd heq
      dsimp [Ω] at hsnd
      have : (∑ j : Fin N, (z j : ℝ) * (ω j).2) =
          (∑ j : Fin N, (k₁ j : ℝ) * (ω j).2) - ∑ j : Fin N, (k₂ j : ℝ) * (ω j).2 := by
        simp_rw [z, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
      linarith
    exact hind ⟨z, hz_ne, h1, h2⟩
  have hpoly (x : ℝ × ℝ) :
      ((1 : ℂ) + ∑ j : Fin N, Complex.exp ((((ω j).1 * x.1 + (ω j).2 * x.2 - ψ j : ℝ) : ℂ) * Complex.I)) ^ p =
        ∑ k ∈ K, d k * Complex.exp ((((Ω k).1 * x.1 + (Ω k).2 * x.2 : ℝ) : ℂ) * Complex.I) := by
    let α (j : Fin N) : ℝ := (ω j).1 * x.1 + (ω j).2 * x.2 - ψ j
    let g (o : Option (Fin N)) : ℂ := Option.elim o 1 (fun j => Complex.exp (((α j : ℝ) : ℂ) * Complex.I))
    have hsum_opt : (1 : ℂ) + ∑ j : Fin N, Complex.exp (((α j : ℝ) : ℂ) * Complex.I) = ∑ o, g o := by
      rw [Fintype.sum_option]
      rfl
    rw [hsum_opt, Fintype.sum_pow]
    have hprod (f : Fin p → Option (Fin N)) :
        (∏ r : Fin p, g (f r)) =
          Complex.exp (((-∑ j : Fin N, (count f j : ℝ) * ψ j : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((Ω (count f)).1 * x.1 + (Ω (count f)).2 * x.2 : ℝ) : ℂ) * Complex.I) := by
      have harg (r : Fin p) :
          g (f r) = Complex.exp (((Option.elim (f r) (0 : ℝ) α : ℝ) : ℂ) * Complex.I) := by
        cases f r <;> simp [g]
      simp_rw [harg]
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.exp_add]
      congr 1
      have hsum_opt_real :
          (∑ r : Fin p, Option.elim (f r) (0 : ℝ) α) =
            ∑ j : Fin N, (count f j : ℝ) * α j := by
        have helim (r : Fin p) :
            Option.elim (f r) (0 : ℝ) α = ∑ j : Fin N, if f r = some j then α j else 0 := by
          cases f r <;> simp
        simp_rw [helim]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [← Complex.ofReal_sum, hsum_opt_real]
      have hsplit :
          (∑ j : Fin N, (count f j : ℝ) * α j) =
            (-(∑ j : Fin N, (count f j : ℝ) * ψ j)) +
              ((Ω (count f)).1 * x.1 + (Ω (count f)).2 * x.2) := by
        have hterm (j : Fin N) :
            (count f j : ℝ) * α j =
              -((count f j : ℝ) * ψ j) +
                ((count f j : ℝ) * (ω j).1 * x.1 + (count f j : ℝ) * (ω j).2 * x.2) := by
          dsimp [α]
          ring
        dsimp [Ω]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      rw [hsplit]
      push_cast
      ring
    let term (k : Fin N → ℕ) : ℂ :=
      Complex.exp (((-∑ j : Fin N, (k j : ℝ) * ψ j : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((Ω k).1 * x.1 + (Ω k).2 * x.2 : ℝ) : ℂ) * Complex.I)
    simp_rw [hprod]
    change (∑ f : Fin p → Option (Fin N), term (count f)) = _
    rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := K) (g := count)
      (fun f _ => hcount_mem f) term]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp [c, term, d]
    ring
  have hd_norm (k : Fin N → ℕ) : ‖d k‖ = (c k : ℝ) := by
    dsimp [d]
    rw [norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hK_pos : (0 : ℝ) < (p + 1 : ℝ) ^ N := by positivity
  have hsum_d_sq : ((1 + (N : ℝ)) ^ (2 * p)) / ((p + 1 : ℝ) ^ N) ≤ ∑ k ∈ K, ‖d k‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := K) (f := fun k => (c k : ℝ))
    rw [hc_sum, hK_card, ← pow_mul, mul_comm p 2] at hcs
    push_cast at hcs
    have hcs' : ((1 + (N : ℝ)) ^ (2 * p)) ≤ ((p + 1 : ℝ) ^ N) * ∑ k ∈ K, ‖d k‖ ^ 2 := by
      simpa [hd_norm] using hcs
    exact (div_le_iff₀' hK_pos).mpr hcs'
  let η : ℝ := ((1 + (N : ℝ)) ^ (2 * p)) / (2 * ((p + 1 : ℝ) ^ N))
  have hη : 0 < η := by positivity
  obtain ⟨x, hx⟩ := parseval_trig_poly K d Ω hΩ_inj hη
  have hL_pow : L ^ p < (∑ k ∈ K, ‖d k‖ ^ 2) - η := by
    have hLp_eq : L ^ p = q ^ p * (1 + (N : ℝ)) ^ (2 * p) := by
      dsimp [q]
      rw [div_pow, ← pow_mul, div_mul_cancel₀ _ (pow_ne_zero (2 * p) hN_pos.ne')]
    have hq_bound : q ^ p < 1 / (2 * ((p + 1 : ℝ) ^ N)) := by
      rw [lt_div_iff₀' (by positivity)]
      exact hp_lt
    have h1 : L ^ p < ((1 + (N : ℝ)) ^ (2 * p)) / (2 * ((p + 1 : ℝ) ^ N)) := by
      rw [hLp_eq]
      have hpos2p : (0 : ℝ) < (1 + (N : ℝ)) ^ (2 * p) := by positivity
      calc q ^ p * (1 + (N : ℝ)) ^ (2 * p)
          < (1 / (2 * ((p + 1 : ℝ) ^ N))) * (1 + (N : ℝ)) ^ (2 * p) :=
            mul_lt_mul_of_pos_right hq_bound hpos2p
        _ = ((1 + (N : ℝ)) ^ (2 * p)) / (2 * ((p + 1 : ℝ) ^ N)) := by ring
    have h2 : ((1 + (N : ℝ)) ^ (2 * p)) / (2 * ((p + 1 : ℝ) ^ N)) =
        ((1 + (N : ℝ)) ^ (2 * p)) / ((p + 1 : ℝ) ^ N) - η := by
      dsimp [η]; ring
    linarith
  have hx_pow : L ^ p <
      (‖(1 : ℂ) + ∑ j : Fin N, Complex.exp ((((ω j).1 * x.1 + (ω j).2 * x.2 - ψ j : ℝ) : ℂ) * Complex.I)‖ ^ 2) ^ p := by
    have hpow_norm :
        (‖(1 : ℂ) + ∑ j : Fin N, Complex.exp ((((ω j).1 * x.1 + (ω j).2 * x.2 - ψ j : ℝ) : ℂ) * Complex.I)‖ ^ 2) ^ p =
          ‖((1 : ℂ) + ∑ j : Fin N, Complex.exp ((((ω j).1 * x.1 + (ω j).2 * x.2 - ψ j : ℝ) : ℂ) * Complex.I)) ^ p‖ ^ 2 := by
      rw [norm_pow, pow_right_comm]
    rw [hpow_norm, hpoly x]
    exact hL_pow.trans hx
  have hx_base := lt_of_pow_lt_pow_left₀ p (sq_nonneg _) hx_pow
  exact ⟨x, hL_ge.trans_lt hx_base⟩

private lemma cos_close_of_bohr {N : ℕ} {α : Fin N → ℝ} {ε : ℝ}
    (h : (1 + (N : ℝ)) ^ 2 - 2 * ε <
      ‖(1 : ℂ) + ∑ j : Fin N, Complex.exp (((α j : ℝ) : ℂ) * Complex.I)‖ ^ 2) :
    ∀ j : Fin N, 1 - ε < Real.cos (α j) := by
  let Z : ℂ := ∑ j : Fin N, Complex.exp (((α j : ℝ) : ℂ) * Complex.I)
  have hZ_norm : ‖Z‖ ≤ (N : ℝ) := by
    calc ‖Z‖ ≤ ∑ j : Fin N, ‖Complex.exp (((α j : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = ∑ _j : Fin N, (1 : ℝ) := by simp_rw [Complex.norm_exp_ofReal_mul_I]
      _ = N := by simp
  have hZ_sq : ‖Z‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg Z, hZ_norm]) hZ_norm
  have hnorm_eq : ‖(1 : ℂ) + Z‖ ^ 2 = 1 + 2 * Z.re + ‖Z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      zero_add]
    ring
  have hZ_re : Z.re = ∑ j : Fin N, Real.cos (α j) := by
    simp [Z, Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  have hsum_cos : (N : ℝ) - ε < ∑ j : Fin N, Real.cos (α j) := by
    change (1 + (N : ℝ)) ^ 2 - 2 * ε < ‖(1 : ℂ) + Z‖ ^ 2 at h
    rw [hnorm_eq, hZ_re] at h
    linarith
  have hsum_err : ∑ j : Fin N, (1 - Real.cos (α j)) < ε := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    linarith
  intro j
  have hle : 1 - Real.cos (α j) ≤ ∑ k : Fin N, (1 - Real.cos (α k)) :=
    Finset.single_le_sum (f := fun k : Fin N => 1 - Real.cos (α k))
      (fun k _ => sub_nonneg.mpr (Real.cos_le_one (α k))) (Finset.mem_univ j)
  linarith

private theorem main_aux : OMA.R_mo_209236_R1.H1 := by
  intro N a θ φ hind
  have hlb : ∀ y ∈ Set.range (wave a θ φ), -(∑ i, |a i|) ≤ y := by
    rintro _ ⟨x, rfl⟩
    dsimp [wave]
    calc -(∑ i, |a i|) = ∑ i, -|a i| := by simp [Finset.sum_neg_distrib]
      _ ≤ ∑ i, a i * Real.cos (Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2 + φ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hc : |Real.cos (Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2 + φ i)| ≤ 1 :=
            Real.abs_cos_le_one _
          have hab : |a i * Real.cos (Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2 + φ i)| ≤ |a i| := by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) hc
          linarith [(abs_le.mp hab).1]
  have hbdd : BddBelow (Set.range (wave a θ φ)) := ⟨-(∑ i, |a i|), hlb⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let M : ℝ := (∑ i, |a i|) + 1
    have hM_pos : 0 < M :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
    let ε : ℝ := δ / M
    have hε : 0 < ε := div_pos hδ hM_pos
    let ω (i : Fin N) : ℝ × ℝ := (Real.cos (θ i), Real.sin (θ i))
    let ψ (i : Fin N) : ℝ := (if 0 ≤ a i then Real.pi else 0) - φ i
    obtain ⟨x, hx⟩ := bohr_norm_sq_gt ω ψ hind hε
    have hcos := cos_close_of_bohr hx
    have hwave_le : wave a θ φ x ≤ -(∑ i, |a i|) + δ := by
      have hterm (i : Fin N) :
          a i * Real.cos (Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2 + φ i) ≤
            -|a i| + |a i| * ε := by
        have hci := hcos i
        by_cases ha : 0 ≤ a i
        · have harg : Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2 + φ i =
              ((ω i).1 * x.1 + (ω i).2 * x.2 - ψ i) + Real.pi := by
            dsimp [ω, ψ]
            rw [if_pos ha]
            ring
          rw [harg, Real.cos_add_pi, abs_of_nonneg ha]
          nlinarith
        · have ha_neg : a i < 0 := lt_of_not_ge ha
          have harg : Real.cos (θ i) * x.1 + Real.sin (θ i) * x.2 + φ i =
              (ω i).1 * x.1 + (ω i).2 * x.2 - ψ i := by
            dsimp [ω, ψ]
            rw [if_neg ha]
            ring
          rw [harg, abs_of_neg ha_neg]
          nlinarith
      calc wave a θ φ x
          ≤ ∑ i, (-|a i| + |a i| * ε) := Finset.sum_le_sum fun i _ => hterm i
        _ = -(∑ i, |a i|) + (∑ i, |a i|) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
        _ ≤ -(∑ i, |a i|) + δ := by
            have hle1 : (∑ i, |a i|) * ε ≤ M * ε :=
              mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hε.le
            have hMe : M * ε = δ := mul_div_cancel₀ δ hM_pos.ne'
            linarith
    have hinf : bottom a θ φ ≤ wave a θ φ x := csInf_le hbdd ⟨x, rfl⟩
    linarith
  · exact le_csInf (Set.range_nonempty _) hlb

end OMA.P_mo_209236_R1_H1

theorem OMA.solution : OMA.R_mo_209236_R1.H1 :=
  OMA.P_mo_209236_R1_H1.main_aux
