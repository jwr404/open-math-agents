import OMAReductions.R_arxiv_2501_17383_R1

namespace OMA.P_arxiv_2501_17383_R1_H2

open OMA.S_arxiv_2501_17383
open OMA.R_arxiv_2501_17383_R1
open MvPolynomial

/-! ## Section 1: Two-Variable Exponents `exp2` & `degRevLexLT` -/

private noncomputable def exp2 (m k : ℕ) : Exponent 2 :=
  Finsupp.single (0 : Fin 2) (m - k) + Finsupp.single (1 : Fin 2) k

private lemma exp2_apply_zero (m k : ℕ) : exp2 m k 0 = m - k := by
  simp [exp2]

private lemma exp2_apply_one (m k : ℕ) : exp2 m k 1 = k := by
  simp [exp2]

private lemma exponent2_degree (e : Exponent 2) : e.degree = e 0 + e 1 := by
  simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private lemma exp2_degree {m k : ℕ} (hk : k ≤ m) : (exp2 m k).degree = m := by
  rw [exponent2_degree, exp2_apply_zero, exp2_apply_one]
  omega

private lemma exponent2_eq_exp2 (e : Exponent 2) : e = exp2 e.degree (e 1) := by
  ext i
  have hdeg := exponent2_degree e
  fin_cases i
  · change e 0 = exp2 e.degree (e 1) 0
    simp [exp2_apply_zero]; omega
  · change e 1 = exp2 e.degree (e 1) 1
    simp [exp2_apply_one]

private lemma degRevLexLT_iff_fin2 {a b : Exponent 2} (hdeg : a.degree = b.degree) :
    degRevLexLT a b ↔ b 1 < a 1 := by
  constructor
  · rintro (hlt | ⟨_, i, hbi, htail⟩)
    · exact absurd hdeg hlt.ne
    · fin_cases i
      · change b 0 < a 0 at hbi
        have h1 : a 1 = b 1 := htail 1 (by decide)
        have hda := exponent2_degree a
        have hdb := exponent2_degree b
        omega
      · exact hbi
  · intro hlt
    refine Or.inr ⟨hdeg, 1, hlt, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj

private lemma coeff_monomial_one_mul {K : Type} [Field K] {n : ℕ}
    (a e : Exponent n) (f : MvPolynomial (Fin n) K) :
    (MvPolynomial.monomial a (1 : K) * f).coeff e =
      if a ≤ e then f.coeff (e - a) else 0 := by
  classical
  split_ifs with h
  · conv_lhs => rw [← add_tsub_cancel_of_le h]
    rw [MvPolynomial.coeff_monomial_mul, one_mul]
  · rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hua : a ≠ u := fun hu => h (hu ▸ le_self_add.trans_eq huv)
    simp [MvPolynomial.coeff_monomial, hua]

/-! ## Section 2: Monomial Block Covering -/

private abbrev Row (s : ℕ) (d : Fin s → ℕ) (m : ℕ) :=
  Σ i : Fin s, Fin (if d i ≤ m then m - d i + 1 else 0)

private lemma row_deg_le {s : ℕ} {d : Fin s → ℕ} {m : ℕ} (ρ : Row s d m) :
    d ρ.1 ≤ m := by
  by_contra h
  have hlt : ρ.2.1 < 0 := by simpa [h] using ρ.2.isLt
  omega

private lemma row_j_le {s : ℕ} {d : Fin s → ℕ} {m : ℕ} (ρ : Row s d m) :
    ρ.2.1 ≤ m - d ρ.1 := by
  have hlt : ρ.2.1 < m - d ρ.1 + 1 := by simpa [row_deg_le ρ] using ρ.2.isLt
  omega

private def rowCount (s : ℕ) (d : Fin s → ℕ) (m : ℕ) : ℕ :=
  ∑ i : Fin s, if d i ≤ m then m - d i + 1 else 0

private lemma card_Row (s : ℕ) (d : Fin s → ℕ) (m : ℕ) :
    Fintype.card (Row s d m) = rowCount s d m := by
  simp [Row, rowCount, Fintype.card_sigma, Fintype.card_fin]

private def rankBound (s : ℕ) (d : Fin s → ℕ) (m : ℕ) : ℕ :=
  min (rowCount s d m) (m + 1)

private def prefSum {s : ℕ} (d : Fin s → ℕ) (m : ℕ) (t : ℕ) : ℕ :=
  ∑ i : Fin s, if i.1 < t ∧ d i ≤ m then m - d i + 1 else 0

private def blockStart {s : ℕ} (d : Fin s → ℕ) (m : ℕ) (i : Fin s) : ℕ :=
  min (prefSum d m i.1) (d i)

private lemma blockStart_le {s : ℕ} (d : Fin s → ℕ) (m : ℕ) (i : Fin s) :
    blockStart d m i ≤ d i :=
  min_le_right _ _

private lemma prefSum_zero {s : ℕ} (d : Fin s → ℕ) (m : ℕ) :
    prefSum d m 0 = 0 := by
  simp [prefSum]

private lemma prefSum_full (s : ℕ) (d : Fin s → ℕ) (m : ℕ) :
    prefSum d m s = rowCount s d m := by
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

private lemma prefSum_succ {s : ℕ} (d : Fin s → ℕ) (m : ℕ) {t : ℕ} (ht : t + 1 ≤ s) :
    prefSum d m (t + 1) =
      prefSum d m t + if d ⟨t, by omega⟩ ≤ m then m - d ⟨t, by omega⟩ + 1 else 0 := by
  let i₀ : Fin s := ⟨t, by omega⟩
  rw [prefSum, prefSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0 : (if i₀.1 < t ∧ d i₀ ≤ m then m - d i₀ + 1 else 0) = 0 := by
    simp [i₀]
  have h1 : (if i₀.1 < t + 1 ∧ d i₀ ≤ m then m - d i₀ + 1 else 0) =
      if d i₀ ≤ m then m - d i₀ + 1 else 0 := by
    simp [i₀]
  have hrest :
      (∑ i ∈ Finset.univ.erase i₀, if i.1 < t + 1 ∧ d i ≤ m then m - d i + 1 else 0) =
      ∑ i ∈ Finset.univ.erase i₀, if i.1 < t ∧ d i ≤ m then m - d i + 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i.1 ≠ t := fun he => (Finset.ne_of_mem_erase hi) (Fin.ext he)
    have hlt : i.1 < t + 1 ↔ i.1 < t := by omega
    simp [hlt]
  rw [h0, h1, hrest, zero_add, add_comm]

private lemma exists_row_hit_aux {s : ℕ} (d : Fin s → ℕ) (m : ℕ) :
    ∀ t : ℕ, t ≤ s → ∀ k : ℕ, k < min (prefSum d m t) (m + 1) →
      ∃ ρ : Row s d m, ρ.1.1 < t ∧ blockStart d m ρ.1 + ρ.2.1 = k
  | 0, _, k, hk => by
    rw [prefSum_zero] at hk
    omega
  | t + 1, ht, k, hk => by
    let i₀ : Fin s := ⟨t, by omega⟩
    by_cases hprev : k < min (prefSum d m t) (m + 1)
    · obtain ⟨ρ, hρt, hρk⟩ := exists_row_hit_aux d m t (by omega) k hprev
      exact ⟨ρ, Nat.lt_succ_of_lt hρt, hρk⟩
    · have hps := prefSum_succ d m ht
      change prefSum d m (t + 1) = prefSum d m t + if d i₀ ≤ m then m - d i₀ + 1 else 0 at hps
      have hd : d i₀ ≤ m := by
        by_contra hnot
        rw [if_neg hnot, add_zero] at hps
        omega
      rw [if_pos hd] at hps
      have hkm : k < m + 1 := lt_of_lt_of_le hk (min_le_right _ _)
      have hkpref : prefSum d m t ≤ k := by omega
      have hbi : blockStart d m i₀ ≤ k := (min_le_left _ _).trans hkpref
      let j := k - blockStart d m i₀
      have hj_lt : j < m - d i₀ + 1 := by
        dsimp only [j, blockStart]
        change k - min (prefSum d m t) (d i₀) < m - d i₀ + 1
        rcases le_total (prefSum d m t) (d i₀) with hle | hge
        · rw [min_eq_left hle]
          have : k < prefSum d m t + (m - d i₀ + 1) := by
            rw [← hps]
            exact lt_of_lt_of_le hk (min_le_left _ _)
          omega
        · rw [min_eq_right hge]
          omega
      refine ⟨⟨i₀, ⟨j, by rw [if_pos hd]; exact hj_lt⟩⟩, Nat.lt_succ_self t, ?_⟩
      change blockStart d m i₀ + j = k
      dsimp only [j]
      omega

private noncomputable def pick {s : ℕ} (d : Fin s → ℕ) (m : ℕ) (k : Fin (rankBound s d m)) :
    Row s d m :=
  Classical.choose <|
    exists_row_hit_aux d m s le_rfl k.1 (by
      rw [prefSum_full s d m]
      exact k.isLt)

private lemma pick_spec {s : ℕ} (d : Fin s → ℕ) (m : ℕ) (k : Fin (rankBound s d m)) :
    blockStart d m (pick d m k).1 + (pick d m k).2.1 = k.1 :=
  (Classical.choose_spec <|
    exists_row_hit_aux d m s le_rfl k.1 (by
      rw [prefSum_full s d m]
      exact k.isLt)).2

private lemma pick_injective {s : ℕ} (d : Fin s → ℕ) (m : ℕ) :
    Function.Injective (pick d m) := by
  intro k₁ k₂ h
  have h1 := pick_spec d m k₁
  have h2 := pick_spec d m k₂
  rw [h] at h1
  exact Fin.ext (h1.symm.trans h2)

private noncomputable def pickEquiv {s : ℕ} (d : Fin s → ℕ) (m : ℕ)
    (hle : rowCount s d m ≤ m + 1) :
    Fin (rankBound s d m) ≃ Row s d m :=
  Equiv.ofBijective (pick d m) <|
    (Fintype.bijective_iff_injective_and_card (pick d m)).mpr
      ⟨pick_injective d m, by rw [Fintype.card_fin, card_Row, rankBound, min_eq_left hle]⟩

/-! ## Section 3: Symbolic Submatrix, Minor Polynomial, and Nonvanishing -/

private noncomputable def symEntry (K : Type) [Field K] {s : ℕ} (d : Fin s → ℕ) (m : ℕ)
    (ρ : Row s d m) (c : ℕ) : MvPolynomial (Parameter 2 s d) K :=
  if h : ρ.2.1 ≤ c ∧ c - ρ.2.1 ≤ d ρ.1 then
    MvPolynomial.X ⟨ρ.1, ⟨exp2 (d ρ.1) (c - ρ.2.1), exp2_degree h.2⟩⟩
  else 0

private noncomputable def subM (K : Type) [Field K] (s : ℕ) (d : Fin s → ℕ) (m : ℕ) :
    Matrix (Fin (rankBound s d m)) (Fin (rankBound s d m)) (MvPolynomial (Parameter 2 s d) K) :=
  fun k c => symEntry K d m (pick d m k) c.1

private noncomputable def minorPoly (K : Type) [Field K] (s : ℕ) (d : Fin s → ℕ) (m : ℕ) :
    MvPolynomial (Parameter 2 s d) K :=
  (subM K s d m).det

private lemma minorPoly_ne_zero (K : Type) [Field K] (s : ℕ) (d : Fin s → ℕ) (m : ℕ) :
    minorPoly K s d m ≠ 0 := by
  let a₀ : Parameter 2 s d → K := fun z =>
    if z.2.val 1 = blockStart d m z.1 then 1 else 0
  have hmat : ((MvPolynomial.eval a₀ : MvPolynomial (Parameter 2 s d) K →+* K).mapMatrix
      (subM K s d m)) = (1 : Matrix (Fin (rankBound s d m)) (Fin (rankBound s d m)) K) := by
    ext k c
    change MvPolynomial.eval a₀ (symEntry K d m (pick d m k) c.1) =
      (1 : Matrix (Fin (rankBound s d m)) (Fin (rankBound s d m)) K) k c
    have hspec := pick_spec d m k
    have hb := blockStart_le d m (pick d m k).1
    by_cases hkc : k = c
    · subst hkc
      have hcond : (pick d m k).2.1 ≤ k.1 ∧ k.1 - (pick d m k).2.1 ≤ d (pick d m k).1 := by
        omega
      rw [symEntry, dif_pos hcond, MvPolynomial.eval_X]
      dsimp only [a₀]
      rw [exp2_apply_one, if_pos (by omega), Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hkc]
      dsimp only [symEntry]
      by_cases hcond : (pick d m k).2.1 ≤ c.1 ∧ c.1 - (pick d m k).2.1 ≤ d (pick d m k).1
      · rw [dif_pos hcond, MvPolynomial.eval_X]
        dsimp only [a₀]
        rw [exp2_apply_one, if_neg]
        intro heq
        apply hkc
        exact Fin.ext (by omega)
      · rw [dif_neg hcond, map_zero]
  have heval : MvPolynomial.eval a₀ (minorPoly K s d m) = 1 := by
    change (MvPolynomial.eval a₀ : MvPolynomial (Parameter 2 s d) K →+* K)
      (subM K s d m).det = 1
    rw [RingHom.map_det, hmat, Matrix.det_one]
  intro hzero
  rw [hzero, map_zero] at heval
  exact zero_ne_one heval

/-! ## Section 4: Row Polynomials and Ideal Homogeneous Components -/

private noncomputable def rowPoly {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    (f : Fin s → MvPolynomial (Fin 2) K) (m : ℕ) (ρ : Row s d m) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.monomial (exp2 (m - d ρ.1) ρ.2.1) (1 : K) * f ρ.1

private lemma rowPoly_mem_ideal {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    (f : Fin s → MvPolynomial (Fin 2) K) (m : ℕ) (ρ : Row s d m) :
    rowPoly f m ρ ∈ Ideal.span (Set.range f) :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ρ.1, rfl⟩)

private lemma rowPoly_isHomogeneous {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    {f : Fin s → MvPolynomial (Fin 2) K} (hhom : ∀ i, (f i).IsHomogeneous (d i))
    (m : ℕ) (ρ : Row s d m) :
    (rowPoly f m ρ).IsHomogeneous m := by
  have h1 : (MvPolynomial.monomial (exp2 (m - d ρ.1) ρ.2.1) (1 : K)).IsHomogeneous (m - d ρ.1) :=
    MvPolynomial.isHomogeneous_monomial _ (exp2_degree (row_j_le ρ))
  have hsum := h1.mul (hhom ρ.1)
  have hdeg : m - d ρ.1 + d ρ.1 = m := Nat.sub_add_cancel (row_deg_le ρ)
  rwa [hdeg] at hsum

private lemma coeff_rowPoly {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    {a : Parameter 2 s d → K} {f : Fin s → MvPolynomial (Fin 2) K}
    (hcoef : ∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z)
    (m : ℕ) (ρ : Row s d m) {c : ℕ} (hc : c ≤ m) :
    (rowPoly f m ρ).coeff (exp2 m c) = MvPolynomial.eval a (symEntry K d m ρ c) := by
  rw [rowPoly, coeff_monomial_one_mul]
  have hle_iff : exp2 (m - d ρ.1) ρ.2.1 ≤ exp2 m c ↔
      ρ.2.1 ≤ c ∧ c - ρ.2.1 ≤ d ρ.1 := by
    have hd := row_deg_le ρ
    have hj := row_j_le ρ
    rw [Finsupp.le_def, Fin.forall_fin_two]
    simp only [exp2_apply_zero, exp2_apply_one]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
  dsimp only [symEntry]
  by_cases hcond : ρ.2.1 ≤ c ∧ c - ρ.2.1 ≤ d ρ.1
  · have hle : exp2 (m - d ρ.1) ρ.2.1 ≤ exp2 m c := hle_iff.mpr hcond
    have hsub : exp2 m c - exp2 (m - d ρ.1) ρ.2.1 = exp2 (d ρ.1) (c - ρ.2.1) := by
      have hd := row_deg_le ρ
      have hj := row_j_le ρ
      ext i
      fin_cases i
      · change (exp2 m c) 0 - (exp2 (m - d ρ.1) ρ.2.1) 0 = (exp2 (d ρ.1) (c - ρ.2.1)) 0
        simp only [exp2_apply_zero]; omega
      · change (exp2 m c) 1 - (exp2 (m - d ρ.1) ρ.2.1) 1 = (exp2 (d ρ.1) (c - ρ.2.1)) 1
        simp only [exp2_apply_one]
    rw [if_pos hle, dif_pos hcond, hsub, MvPolynomial.eval_X]
    exact hcoef ⟨ρ.1, ⟨exp2 (d ρ.1) (c - ρ.2.1), exp2_degree hcond.2⟩⟩
  · rw [if_neg (mt hle_iff.mp hcond), dif_neg hcond, map_zero]

private lemma homogeneousComponent_eq_sum_rowPoly {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    {f : Fin s → MvPolynomial (Fin 2) K} (hhom : ∀ i, (f i).IsHomogeneous (d i))
    {h : MvPolynomial (Fin 2) K} (hhI : h ∈ Ideal.span (Set.range f)) (m : ℕ) :
    ∃ w : Row s d m → K,
      MvPolynomial.homogeneousComponent m h = ∑ ρ : Row s d m, w ρ • rowPoly f m ρ := by
  rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hhI
  obtain ⟨g, rfl⟩ := hhI
  let w : Row s d m → K := fun ρ => (g ρ.1).coeff (exp2 (m - d ρ.1) ρ.2.1)
  refine ⟨w, ?_⟩
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he
  · rw [MvPolynomial.coeff_sum]
    simp only [smul_eq_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    change ((g i * f i).coeff e) =
      ∑ j : Fin (if d i ≤ m then m - d i + 1 else 0),
        (g i).coeff (exp2 (m - d i) j.1) * (rowPoly f m ⟨i, j⟩).coeff e
    by_cases hdi : d i ≤ m
    · rw [MvPolynomial.coeff_mul]
      have hfilt1 :
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (g i).coeff p.1 * (f i).coeff p.2) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).filter (fun p => p.1.degree = m - d i),
            (g i).coeff p.1 * (f i).coeff p.2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hpd : p.1.degree = m - d i
        · rw [if_pos hpd]
        · rw [if_neg hpd]
          have hfp2 : (f i).coeff p.2 = 0 := by
            apply (hhom i).coeff_eq_zero
            intro hdeg2
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            have hdegs : p.1.degree + p.2.degree = e.degree := by
              rw [← hp, map_add]
            omega
          rw [hfp2, mul_zero]
      have hfilt2 :
          (∑ j : Fin (m - d i + 1),
            (g i).coeff (exp2 (m - d i) j.1) *
              (MvPolynomial.monomial (exp2 (m - d i) j.1) (1 : K) * f i).coeff e) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m - d i + 1) => exp2 (m - d i) j.1 ≤ e),
            (g i).coeff (exp2 (m - d i) j.1) * (f i).coeff (e - exp2 (m - d i) j.1) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_monomial_one_mul]
        split_ifs <;> simp
      have hrow_eq :
          (∑ j : Fin (if d i ≤ m then m - d i + 1 else 0),
            (g i).coeff (exp2 (m - d i) j.1) * (rowPoly f m ⟨i, j⟩).coeff e) =
          ∑ j : Fin (m - d i + 1),
            (g i).coeff (exp2 (m - d i) j.1) *
              (MvPolynomial.monomial (exp2 (m - d i) j.1) (1 : K) * f i).coeff e := by
        let eFin : Fin (m - d i + 1) ≃ Fin (if d i ≤ m then m - d i + 1 else 0) :=
          ⟨Fin.cast (if_pos hdi).symm, Fin.cast (if_pos hdi), fun _ => rfl, fun _ => rfl⟩
        rw [← Equiv.sum_comp eFin]
        apply Finset.sum_congr rfl
        intro j _
        rfl
      rw [hfilt1, hrow_eq, hfilt2]
      symm
      refine Finset.sum_bij
        (fun j _ => (exp2 (m - d i) j.1, e - exp2 (m - d i) j.1))
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hj.2), ?_⟩
        exact exp2_degree (Nat.lt_succ_iff.mp j.isLt)
      · intro j₁ _ j₂ _ heq
        have h1 := congrArg (fun p : Exponent 2 × Exponent 2 => p.1 1) heq
        simp only [exp2_apply_one] at h1
        exact Fin.ext h1
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hdeg1 := exponent2_degree p.1
        let j : Fin (m - d i + 1) := ⟨p.1 1, by omega⟩
        have hp1 : exp2 (m - d i) j.1 = p.1 := by
          dsimp only [j]
          rw [← hp.2]
          exact (exponent2_eq_exp2 p.1).symm
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hp1, ← hp.1]
          exact le_self_add
        · ext k
          · exact congrArg (fun x : Exponent 2 => x k) hp1
          · rw [hp1, ← hp.1]
            simp
      · intro j _
        rfl
    · have hlhs : (g i * f i).coeff e = 0 := by
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨p1, p2⟩ hp
        have hfp2 : (f i).coeff p2 = 0 := by
          apply (hhom i).coeff_eq_zero
          intro hdeg2
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have hdegs : p1.degree + p2.degree = e.degree := by
            rw [← hp, map_add]
          omega
        rw [hfp2, mul_zero]
      have hrhs :
          (∑ j : Fin (if d i ≤ m then m - d i + 1 else 0),
            (g i).coeff (exp2 (m - d i) j.1) * (rowPoly f m ⟨i, j⟩).coeff e) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact False.elim (hdi (row_deg_le ⟨i, j⟩))
      rw [hlhs, hrhs]
  · rw [MvPolynomial.coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro ρ _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, (rowPoly_isHomogeneous hhom m ρ).coeff_eq_zero he,
      mul_zero]

/-! ## Section 5: Consequences of Nonvanishing Minor Polynomial -/

private lemma isUnit_eval_subM_det {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    {a : Parameter 2 s d → K} {m : ℕ} (hdet : MvPolynomial.eval a (minorPoly K s d m) ≠ 0) :
    IsUnit ((MvPolynomial.eval a : MvPolynomial (Parameter 2 s d) K →+* K).mapMatrix
      (subM K s d m)).det := by
  rw [← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr hdet

private lemma mem_initialExponents_of_lt_rankBound {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    {a : Parameter 2 s d → K} {f : Fin s → MvPolynomial (Fin 2) K}
    (hhom : ∀ i, (f i).IsHomogeneous (d i))
    (hcoef : ∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z)
    {m : ℕ} (hdet : MvPolynomial.eval a (minorPoly K s d m) ≠ 0)
    (k : Fin (rankBound s d m)) :
    exp2 m k.1 ∈ initialExponents (Ideal.span (Set.range f)) := by
  let A : Matrix (Fin (rankBound s d m)) (Fin (rankBound s d m)) K :=
    (MvPolynomial.eval a : MvPolynomial (Parameter 2 s d) K →+* K).mapMatrix (subM K s d m)
  have hunit : IsUnit A.det := isUnit_eval_subM_det hdet
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  let gk : MvPolynomial (Fin 2) K :=
    ∑ t : Fin (rankBound s d m), A⁻¹ k t • rowPoly f m (pick d m t)
  have hgk_mem : gk ∈ Ideal.span (Set.range f) := by
    apply Ideal.sum_mem
    intro t _
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (rowPoly_mem_ideal f m (pick d m t))
  have hgk_hom : gk.IsHomogeneous m := by
    apply MvPolynomial.IsHomogeneous.sum
    intro t _
    rw [MvPolynomial.smul_eq_C_mul]
    exact (rowPoly_isHomogeneous hhom m (pick d m t)).C_mul _
  have hgk_coeff : ∀ c : Fin (rankBound s d m),
      gk.coeff (exp2 m c.1) = if k = c then 1 else 0 := by
    intro c
    have hc_le : c.1 ≤ m := by
      have := c.isLt
      have : rankBound s d m ≤ m + 1 := min_le_right _ _
      omega
    calc
      gk.coeff (exp2 m c.1)
          = ∑ t : Fin (rankBound s d m), A⁻¹ k t * (rowPoly f m (pick d m t)).coeff (exp2 m c.1) := by
            simp [gk, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      _ = ∑ t : Fin (rankBound s d m), A⁻¹ k t * A t c := by
            apply Finset.sum_congr rfl
            intro t _
            rw [coeff_rowPoly hcoef m (pick d m t) hc_le]
            rfl
      _ = (A⁻¹ * A) k c := by rfl
      _ = (1 : Matrix (Fin (rankBound s d m)) (Fin (rankBound s d m)) K) k c := by rw [hmul]
      _ = if k = c then 1 else 0 := by
            by_cases hkc : k = c
            · subst hkc; simp
            · simp [hkc]
  have hk_supp : exp2 m k.1 ∈ gk.support := by
    rw [MvPolynomial.mem_support_iff, hgk_coeff k, if_pos rfl]
    exact one_ne_zero
  refine ⟨gk, hgk_mem, exp2 m k.1, hk_supp, ?_, le_rfl⟩
  intro c hc_supp
  have hc_deg : c.degree = m := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hc_supp) (hgk_hom.coeff_eq_zero hne)
  have hc_lt : c 1 ≤ m := by
    have := exponent2_degree c
    omega
  have hc_eq : c = exp2 m (c 1) := by
    rw [← hc_deg]
    exact exponent2_eq_exp2 c
  have hk_le : k.1 ≤ c 1 := by
    by_contra hlt
    push Not at hlt
    let cFin : Fin (rankBound s d m) := ⟨c 1, lt_trans hlt k.isLt⟩
    have hcoeff0 : gk.coeff c = 0 := by
      have hce : c = exp2 m cFin.1 := hc_eq
      rw [hce, hgk_coeff cFin, if_neg (Fin.ne_of_val_ne (ne_of_gt hlt))]
    exact (MvPolynomial.mem_support_iff.mp hc_supp) hcoeff0
  rcases hk_le.eq_or_lt with heq | hlt
  · left
    rw [← heq] at hc_eq
    exact hc_eq
  · right
    rw [degRevLexLT_iff_fin2 (by rw [hc_deg, exp2_degree (by
      have := k.isLt
      have : rankBound s d m ≤ m + 1 := min_le_right _ _
      omega)])]
    simpa [exp2_apply_one] using hlt

private lemma lt_rankBound_of_mem_initialExponents {K : Type} [Field K] {s : ℕ} {d : Fin s → ℕ}
    {a : Parameter 2 s d → K} {f : Fin s → MvPolynomial (Fin 2) K}
    (hhom : ∀ i, (f i).IsHomogeneous (d i))
    (hcoef : ∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z)
    {m : ℕ} (hle : rowCount s d m ≤ m + 1)
    (hdet : MvPolynomial.eval a (minorPoly K s d m) ≠ 0)
    {e : Exponent 2} (hdeg : e.degree = m)
    (heI : e ∈ initialExponents (Ideal.span (Set.range f))) :
    e 1 < rankBound s d m := by
  obtain ⟨h, hhI, b, hb_supp, hb_max, hbe⟩ := heI
  let h' : MvPolynomial (Fin 2) K := MvPolynomial.monomial (e - b) (1 : K) * h
  have hh'I : h' ∈ Ideal.span (Set.range f) := Ideal.mul_mem_left _ _ hhI
  have hh'_e : h'.coeff e ≠ 0 := by
    dsimp only [h']
    rw [coeff_monomial_one_mul, if_pos tsub_le_self, tsub_tsub_cancel_of_le hbe]
    exact MvPolynomial.mem_support_iff.mp hb_supp
  have hh'_max : ∀ c ∈ h'.support, c = e ∨ degRevLexLT c e := by
    intro c hc_supp
    have hcmul := MvPolynomial.mem_support_iff.mp hc_supp
    dsimp only [h'] at hcmul
    rw [coeff_monomial_one_mul] at hcmul
    split_ifs at hcmul with hle_sub
    · have hc'_supp : c - (e - b) ∈ h.support := MvPolynomial.mem_support_iff.mpr hcmul
      rcases hb_max _ hc'_supp with heq | hlt
      · left
        calc
          c = (e - b) + (c - (e - b)) := (add_tsub_cancel_of_le hle_sub).symm
          _ = (e - b) + b := by rw [heq]
          _ = e := tsub_add_cancel_of_le hbe
      · right
        have hlt' := (degRevLexLT_add_left_iff (c - (e - b)) b (e - b)).mpr hlt
        rwa [add_tsub_cancel_of_le hle_sub, tsub_add_cancel_of_le hbe] at hlt'
    · exact absurd rfl hcmul
  let hm : MvPolynomial (Fin 2) K := MvPolynomial.homogeneousComponent m h'
  have hhm_e : hm.coeff e ≠ 0 := by
    dsimp only [hm]
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg]
    exact hh'_e
  have hhm_ne : hm ≠ 0 := by
    intro hzero
    rw [hzero, MvPolynomial.coeff_zero] at hhm_e
    exact hhm_e rfl
  obtain ⟨w, hhm_eq⟩ := homogeneousComponent_eq_sum_rowPoly hhom hh'I m
  let eqv := pickEquiv d m hle
  let u : Fin (rankBound s d m) → K := fun t => w (eqv t)
  have hhm_eq' : hm = ∑ t : Fin (rankBound s d m), u t • rowPoly f m (pick d m t) := by
    dsimp only [hm]
    rw [hhm_eq, ← Equiv.sum_comp eqv]
    rfl
  have hu_ne : u ≠ 0 := by
    intro huz
    apply hhm_ne
    rw [hhm_eq', huz]
    simp
  let A : Matrix (Fin (rankBound s d m)) (Fin (rankBound s d m)) K :=
    (MvPolynomial.eval a : MvPolynomial (Parameter 2 s d) K →+* K).mapMatrix (subM K s d m)
  have hunit : IsUnit A.det := isUnit_eval_subM_det hdet
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have huA_ne : Matrix.vecMul u A ≠ 0 := by
    intro hzero
    apply hu_ne
    calc
      u = Matrix.vecMul u 1 := (Matrix.vecMul_one u).symm
      _ = Matrix.vecMul u (A * A⁻¹) := by rw [hmul]
      _ = Matrix.vecMul (Matrix.vecMul u A) A⁻¹ := (Matrix.vecMul_vecMul u A A⁻¹).symm
      _ = 0 := by rw [hzero]; simp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (rankBound s d m), Matrix.vecMul u A c₀ ≠ 0 := by
    by_contra! hall
    exact huA_ne (funext hall)
  have hc₀_le : c₀.1 ≤ m := by
    have := c₀.isLt
    have : rankBound s d m ≤ m + 1 := min_le_right _ _
    omega
  have hhm_c₀ : hm.coeff (exp2 m c₀.1) ≠ 0 := by
    have hcoeff : hm.coeff (exp2 m c₀.1) = Matrix.vecMul u A c₀ := by
      rw [hhm_eq', MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_smul, smul_eq_mul]
      calc
        ∑ t : Fin (rankBound s d m), u t * (rowPoly f m (pick d m t)).coeff (exp2 m c₀.1)
            = ∑ t : Fin (rankBound s d m), u t * A t c₀ := by
              apply Finset.sum_congr rfl
              intro t _
              rw [coeff_rowPoly hcoef m (pick d m t) hc₀_le]
              rfl
        _ = Matrix.vecMul u A c₀ := by rfl
    rwa [hcoeff]
  have hc₀_supp : exp2 m c₀.1 ∈ h'.support := by
    rw [MvPolynomial.mem_support_iff]
    dsimp only [hm] at hhm_c₀
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (exp2_degree hc₀_le)] at hhm_c₀
    exact hhm_c₀
  rcases hh'_max _ hc₀_supp with heq | hlt
  · rw [← heq, exp2_apply_one]
    exact c₀.isLt
  · rw [degRevLexLT_iff_fin2 (by rw [exp2_degree hc₀_le, hdeg]), exp2_apply_one] at hlt
    exact lt_trans hlt c₀.isLt

/-! ## Section 6: Putting `P` Together & Proving `exists_open_wrl` -/

private theorem exists_open_wrl (K : Type) [Field K] (s : ℕ) (hs : 2 ≤ s) (d : Fin s → ℕ) :
    ∃ P : MvPolynomial (Parameter 2 s d) K, P ≠ 0 ∧
      ∀ (a : Parameter 2 s d → K) (f : Fin s → MvPolynomial (Fin 2) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z) →
        WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f))) := by
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let M : ℕ := d i₀ + d i₁
  have hM_row : M + 1 ≤ rowCount s d M := by
    have hsub : ({i₀, i₁} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset
      (f := fun i : Fin s => if d i ≤ M then M - d i + 1 else 0) hsub
    rw [Finset.sum_pair hi₀₁, if_pos (by dsimp [M]; omega),
      if_pos (by dsimp [M]; omega)] at hsum
    change d i₀ + d i₁ - d i₀ + 1 + (d i₀ + d i₁ - d i₁ + 1) ≤ rowCount s d M at hsum
    omega
  have hM_rank : rankBound s d M = M + 1 := min_eq_right hM_row
  let P : MvPolynomial (Parameter 2 s d) K :=
    ∏ m ∈ Finset.range (M + 1), minorPoly K s d m
  have hP_ne : P ≠ 0 := by
    dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    intro m _
    exact minorPoly_ne_zero K s d m
  refine ⟨P, hP_ne, fun a f ha hhom hcoef => ?_⟩
  have hdet_all : ∀ m ≤ M, MvPolynomial.eval a (minorPoly K s d m) ≠ 0 := by
    intro m hm
    rw [map_prod, Finset.prod_ne_zero_iff] at ha
    exact ha m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  intro e₁ he₁ _ e₂ hdeg hlt
  let m := e₁.degree
  have he₂_deg : e₂.degree = m := hdeg.symm
  have he₂_lt : e₂ 1 < e₁ 1 := (degRevLexLT_iff_fin2 hdeg).mp hlt
  by_cases hm : m ≤ M
  · have hdet_m := hdet_all m hm
    have he₂_lt_rk : e₂ 1 < rankBound s d m := by
      by_cases hrc : m + 1 ≤ rowCount s d m
      · have hrk : rankBound s d m = m + 1 := min_eq_right hrc
        rw [hrk]
        have := exponent2_degree e₂
        omega
      · push Not at hrc
        have he₁_lt_rk :=
          lt_rankBound_of_mem_initialExponents hhom hcoef hrc.le hdet_m rfl he₁
        exact lt_trans he₂_lt he₁_lt_rk
    have he₂_eq : e₂ = exp2 m (e₂ 1) := by
      rw [← he₂_deg]
      exact exponent2_eq_exp2 e₂
    rw [he₂_eq]
    exact mem_initialExponents_of_lt_rankBound hhom hcoef hdet_m ⟨e₂ 1, he₂_lt_rk⟩
  · push Not at hm
    let k₀ := min (e₂ 1) M
    have hk₀_lt : k₀ < rankBound s d M := by
      rw [hM_rank]
      exact Nat.lt_succ_of_le (min_le_right _ _)
    have hmemM : exp2 M k₀ ∈ initialExponents (Ideal.span (Set.range f)) :=
      mem_initialExponents_of_lt_rankBound hhom hcoef (hdet_all M le_rfl) ⟨k₀, hk₀_lt⟩
    have hle : exp2 M k₀ ≤ e₂ := by
      have hdeg2 := exponent2_degree e₂
      rw [Finsupp.le_def, Fin.forall_fin_two]
      simp only [exp2_apply_zero, exp2_apply_one]
      exact ⟨by dsimp only [k₀]; omega, min_le_left _ _⟩
    exact initialExponents_upward (Ideal.span (Set.range f)) hmemM hle

end OMA.P_arxiv_2501_17383_R1_H2

theorem OMA.solution : OMA.R_arxiv_2501_17383_R1.H2 := by
  intro K _ _ s hs d _ _
  exact OMA.R_arxiv_2501_17383_R1.dense_of_exists d
    (OMA.P_arxiv_2501_17383_R1_H2.exists_open_wrl K s hs d)
