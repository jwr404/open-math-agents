import OMAReductions.R_mo_314983_R2

namespace OMA.P_mo_314983_R2_H1

open OMA.S_mo_314983

private noncomputable def pos (a : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)

private def ori (a b c : Fin 2 → ℤ) : ℚ :=
  ((b 0 : ℚ) - a 0) * ((c 1 : ℚ) - a 1) - ((b 1 : ℚ) - a 1) * ((c 0 : ℚ) - a 0)

private def gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
  (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0

private noncomputable def posQ (a : Fin 2 → ℚ) : Plane :=
  WithLp.toLp 2 fun c => (a c : ℝ)

private def oriQ (a b c : Fin 2 → ℚ) : ℚ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def genQ {n : ℕ} (q : Fin n → Fin 2 → ℚ) : Prop :=
  (∀ i j, i ≠ j → q i 0 ≠ q j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → oriQ (q i) (q j) (q k) ≠ 0

private lemma posQ_apply (a : Fin 2 → ℚ) (c : Fin 2) :
    posQ a c = (a c : ℝ) := rfl

private lemma oriQ_swap23 (a b c : Fin 2 → ℚ) :
    oriQ a c b = -oriQ a b c := by
  unfold oriQ
  ring

private lemma oriQ_cyc (a b c : Fin 2 → ℚ) :
    oriQ c a b = oriQ a b c := by
  unfold oriQ
  ring

/-! ## Section 1: Orientation & General Position Properties for `q : Fin n → Fin 2 → ℚ` -/

private lemma posQ_injective_of_genQ {n : ℕ} {q : Fin n → Fin 2 → ℚ} (hq : genQ q) :
    Function.Injective (posQ ∘ q) := by
  intro i j hij
  by_contra hne
  have h0 : posQ (q i) 0 = posQ (q j) 0 := congr_arg (fun x : Plane => x 0) hij
  simp only [posQ_apply] at h0
  exact hq.1 i j hne (Rat.cast_injective h0)

private lemma disjoint_openSegment_range_of_genQ {n : ℕ} {q : Fin n → Fin 2 → ℚ}
    (hq : genQ q) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (openSegment ℝ (posQ (q i)) (posQ (q j))) (Set.range (posQ ∘ q)) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, b, ha, hb, hab, hzab⟩ ⟨k, hzk⟩
  have h0 : a * (q i 0 : ℝ) + b * (q j 0 : ℝ) = (q k 0 : ℝ) := by
    have hz0 := congr_arg (fun x : Plane => x 0) (hzab.trans hzk.symm)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, posQ_apply] using hz0
  have h1 : a * (q i 1 : ℝ) + b * (q j 1 : ℝ) = (q k 1 : ℝ) := by
    have hz1 := congr_arg (fun x : Plane => x 1) (hzab.trans hzk.symm)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, posQ_apply] using hz1
  by_cases hki : k = i
  · subst hki
    have hdiff : b * ((q j 0 : ℝ) - (q k 0 : ℝ)) = 0 := by linear_combination h0 - (q k 0 : ℝ) * hab
    rcases mul_eq_zero.mp hdiff with hb0 | hx0
    · exact hb.ne' hb0
    · exact hq.1 k j hij (Rat.cast_injective (eq_of_sub_eq_zero hx0).symm)
  · by_cases hkj : k = j
    · subst hkj
      have hdiff : a * ((q i 0 : ℝ) - (q k 0 : ℝ)) = 0 := by linear_combination h0 - (q k 0 : ℝ) * hab
      rcases mul_eq_zero.mp hdiff with ha0 | hx0
      · exact ha.ne' ha0
      · exact hq.1 i k hij (Rat.cast_injective (eq_of_sub_eq_zero hx0))
    · have horiR : ((oriQ (q i) (q j) (q k) : ℚ) : ℝ) = 0 := by
        unfold oriQ
        push_cast
        linear_combination
          ((q j 1 : ℝ) - (q i 1 : ℝ)) * h0 - ((q j 0 : ℝ) - (q i 0 : ℝ)) * h1 -
            ((q j 1 : ℝ) * (q i 0 : ℝ) - (q j 0 : ℝ) * (q i 1 : ℝ)) * hab
      exact hq.2 i j k hij (Ne.symm hki) (Ne.symm hkj) (Rat.cast_eq_zero.mp horiR)

private lemma not_inter_adjacent_of_genQ {n : ℕ} {q : Fin n → Fin 2 → ℚ} (hq : genQ q)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ (openSegment ℝ (posQ (q i)) (posQ (q j)) ∩
        openSegment ℝ (posQ (q i)) (posQ (q l))).Nonempty := by
  rintro ⟨z, ⟨a, b, _ha, hb, hab, hzab⟩, ⟨c, d, _hc, _hd, hcd, hzcd⟩⟩
  have heq : a • posQ (q i) + b • posQ (q j) = c • posQ (q i) + d • posQ (q l) :=
    hzab.trans hzcd.symm
  have h0 : a * (q i 0 : ℝ) + b * (q j 0 : ℝ) = c * (q i 0 : ℝ) + d * (q l 0 : ℝ) := by
    have heq0 := congr_arg (fun x : Plane => x 0) heq
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, posQ_apply] using heq0
  have h1 : a * (q i 1 : ℝ) + b * (q j 1 : ℝ) = c * (q i 1 : ℝ) + d * (q l 1 : ℝ) := by
    have heq1 := congr_arg (fun x : Plane => x 1) heq
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, posQ_apply] using heq1
  have hx_eq : b * ((q j 0 : ℝ) - (q i 0 : ℝ)) = d * ((q l 0 : ℝ) - (q i 0 : ℝ)) := by
    linear_combination h0 - (q i 0 : ℝ) * (hab - hcd)
  have hy_eq : b * ((q j 1 : ℝ) - (q i 1 : ℝ)) = d * ((q l 1 : ℝ) - (q i 1 : ℝ)) := by
    linear_combination h1 - (q i 1 : ℝ) * (hab - hcd)
  have horiR : b * ((oriQ (q i) (q j) (q l) : ℚ) : ℝ) = 0 := by
    unfold oriQ
    push_cast
    linear_combination
      ((q l 1 : ℝ) - (q i 1 : ℝ)) * hx_eq - ((q l 0 : ℝ) - (q i 0 : ℝ)) * hy_eq
  rcases mul_eq_zero.mp horiR with hb0 | hori0
  · exact hb.ne' hb0
  · exact hq.2 i j l hij hil hjl (Rat.cast_eq_zero.mp hori0)

/-! ## Section 2: Compactness & Positive Separation `δ > 0` for `p : Fin n → Plane` -/

private lemma isCompact_segment' (x y : Plane) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image ℝ x y]
  refine isCompact_Icc.image ?_
  fun_prop

private lemma exists_pos_dist_of_disjoint_segment {x y u v : Plane}
    (h : Disjoint (segment ℝ x y) (segment ℝ u v)) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ segment ℝ x y, ∀ b ∈ segment ℝ u v, d ≤ dist a b := by
  have hS_comp : IsCompact (segment ℝ x y ×ˢ segment ℝ u v) :=
    (isCompact_segment' x y).prod (isCompact_segment' u v)
  have hS_ne : (segment ℝ x y ×ˢ segment ℝ u v).Nonempty :=
    ⟨(x, u), left_mem_segment ℝ x y, left_mem_segment ℝ u v⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_dist.continuousOn
  have hne : z₀.1 ≠ z₀.2 := by
    intro heq
    rw [Set.mem_prod] at hz₀_mem
    exact Set.disjoint_left.mp h hz₀_mem.1 (heq ▸ hz₀_mem.2)
  refine ⟨dist z₀.1 z₀.2, dist_pos.mpr hne, fun a ha b hb => ?_⟩
  exact @hz₀_min (a, b) ⟨ha, hb⟩

private lemma exists_uniform_sep {n : ℕ} (p : Fin n → Plane) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ i j k l : Fin n, Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) →
        ∀ a ∈ segment ℝ (p i) (p j), ∀ b ∈ segment ℝ (p k) (p l), δ ≤ dist a b := by
  classical
  let f : ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ := fun t =>
    if h : Disjoint (segment ℝ (p t.1.1) (p t.1.2)) (segment ℝ (p t.2.1) (p t.2.2))
    then (exists_pos_dist_of_disjoint_segment h).choose
    else 1
  let S : Finset ℝ := insert 1 (Finset.univ.image f)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, ?_⟩
  · rw [Finset.lt_min'_iff S hS]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact one_pos
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr_img
      dsimp only [f]
      split_ifs with h
      · exact (exists_pos_dist_of_disjoint_segment h).choose_spec.1
      · exact one_pos
  · intro i j k l hdisj a ha b hb
    have hmem : f ((i, j), (k, l)) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))
    have hmin : S.min' hS ≤ f ((i, j), (k, l)) := Finset.min'_le S _ hmem
    have hspec : f ((i, j), (k, l)) ≤ dist a b := by
      dsimp only [f]
      rw [dif_pos hdisj]
      exact (exists_pos_dist_of_disjoint_segment hdisj).choose_spec.2 a ha b hb
    exact hmin.trans hspec

/-! ## Section 3: Closed-Segment Disjointness & Perturbation Preservation -/

private lemma mem_segment_iff_endpoints_or_open {x y z : Plane} (hz : z ∈ segment ℝ x y) :
    z = x ∨ z = y ∨ z ∈ openSegment ℝ x y := by
  obtain ⟨a, b, ha, hb, hab, hzeq⟩ := hz
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    right; left
    simpa using hzeq.symm
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      left
      simpa using hzeq.symm
    · right; right
      exact ⟨a, b, ha_pos, hb_pos, hab, hzeq⟩

private lemma disjoint_segment_of_noncrossing {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → Plane} (hp : IsOnePlaneDrawing G p) {i j k l : Fin n}
    (hij : G.Adj i j) (hkl : G.Adj k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hnc : ¬ (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty) :
    Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have he1 := (hp.2 s(i, j) hij).1
  have he2 := (hp.2 s(k, l) hkl).1
  rcases mem_segment_iff_endpoints_or_open hz1 with rfl | rfl | hz1o <;>
    rcases mem_segment_iff_endpoints_or_open hz2 with heqz | heqz | hz2o
  · exact hik (hp.1 heqz)
  · exact hil (hp.1 heqz)
  · exact Set.disjoint_left.mp he2 hz2o ⟨i, rfl⟩
  · exact hjk (hp.1 heqz)
  · exact hjl (hp.1 heqz)
  · exact Set.disjoint_left.mp he2 hz2o ⟨j, rfl⟩
  · exact Set.disjoint_left.mp he1 hz1o ⟨k, heqz.symm⟩
  · exact Set.disjoint_left.mp he1 hz1o ⟨l, heqz.symm⟩
  · exact hnc ⟨z, hz1o, hz2o⟩

private lemma exists_near_mem_segment {x x' y y' z : Plane} {r : ℝ}
    (hx : dist x' x < r) (hy : dist y' y < r) (hz : z ∈ segment ℝ x' y') :
    ∃ w ∈ segment ℝ x y, dist z w < r := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : (a • x' + b • y') - (a • x + b • y) = a • (x' - x) + b • (y' - y) := by
    simp only [smul_sub]
    abel
  rw [hsub]
  have htri : ‖a • (x' - x) + b • (y' - y)‖ ≤ ‖a • (x' - x)‖ + ‖b • (y' - y)‖ := norm_add_le _ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    ← dist_eq_norm, ← dist_eq_norm] at htri
  let M := max (dist x' x) (dist y' y)
  have hM : M < r := max_lt hx hy
  have h1 : a * dist x' x ≤ a * M := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h2 : b * dist y' y ≤ b * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
  have hsum : a * M + b * M = M := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma disjoint_segment_of_perturbation {n : ℕ} {p p' : Fin n → Plane} {δ : ℝ}
    (hnear : ∀ v, dist (p' v) (p v) < δ / 2) {i j k l : Fin n}
    (hsep : ∀ a ∈ segment ℝ (p i) (p j), ∀ b ∈ segment ℝ (p k) (p l), δ ≤ dist a b) :
    Disjoint (segment ℝ (p' i) (p' j)) (segment ℝ (p' k) (p' l)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨w1, hw1, hzw1⟩ := exists_near_mem_segment (hnear i) (hnear j) hz1
  obtain ⟨w2, hw2, hzw2⟩ := exists_near_mem_segment (hnear k) (hnear l) hz2
  have htri : dist w1 w2 ≤ dist w1 z + dist z w2 := dist_triangle w1 z w2
  rw [dist_comm w1 z] at htri
  have hle := hsep w1 hw1 w2 hw2
  linarith

private lemma dist_posQ_lt_of_coord_lt {a : Fin 2 → ℚ} {x : Plane} {δ : ℝ}
    (hδ : 0 < δ) (h0 : |(a 0 : ℝ) - x 0| < δ / 4) (h1 : |(a 1 : ℝ) - x 1| < δ / 4) :
    dist (posQ a) x < δ / 2 := by
  have hsq : dist (posQ a) x ^ 2 < (δ / 2) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    change dist ((a 0 : ℚ) : ℝ) (x 0) ^ 2 + dist ((a 1 : ℚ) : ℝ) (x 1) ^ 2 < (δ / 2) ^ 2
    rw [Real.dist_eq, Real.dist_eq]
    nlinarith [abs_nonneg ((a 0 : ℝ) - x 0), abs_nonneg ((a 1 : ℝ) - x 1)]
  have hnn : 0 ≤ dist (posQ a) x := dist_nonneg
  nlinarith

/-! ## Section 4: Greedy Construction of Rational General-Position Approximation -/

private lemma exists_rat_btwn_not_mem (S : Finset ℚ) :
    ∀ {a b : ℝ}, a < b → ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b ∧ r ∉ S := by
  induction S using Finset.induction with
  | empty =>
    intro a b hab
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    exact ⟨r, har, hrb, Finset.notMem_empty r⟩
  | @insert x S hx ih =>
    intro a b hab
    rcases le_or_gt (x : ℝ) a with hxa | hax
    · obtain ⟨r, har, hrb, hrS⟩ := ih hab
      refine ⟨r, har, hrb, ?_⟩
      rw [Finset.mem_insert]
      rintro (rfl | hrS')
      · linarith
      · exact hrS hrS'
    · obtain ⟨r, har, hrmin, hrS⟩ := ih (lt_min hax hab)
      have hrx : (r : ℝ) < (x : ℝ) := lt_of_lt_of_le hrmin (min_le_left _ _)
      have hrb : (r : ℝ) < b := lt_of_lt_of_le hrmin (min_le_right _ _)
      refine ⟨r, har, hrb, ?_⟩
      rw [Finset.mem_insert]
      rintro (rfl | hrS')
      · exact lt_irrefl _ hrx
      · exact hrS hrS'

private lemma exists_rat_gen_near :
    ∀ (n : ℕ) (p : Fin n → Plane) {ε : ℝ}, 0 < ε →
      ∃ q : Fin n → Fin 2 → ℚ, genQ q ∧ ∀ i c, |(q i c : ℝ) - p i c| < ε
  | 0, _p, _ε, _hε =>
    ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | n + 1, p, ε, hε => by
    obtain ⟨q₀, hq₀, hnear₀⟩ :=
      exists_rat_gen_near n (fun i : Fin n => p i.castSucc) hε
    have hx_lt : p (Fin.last n) 0 - ε < p (Fin.last n) 0 + ε := by linarith
    obtain ⟨x, hax, hbx, hx_nmem⟩ :=
      exists_rat_btwn_not_mem (Finset.univ.image (fun j : Fin n => q₀ j 0)) hx_lt
    let forbY : Fin n × Fin n → ℚ := fun jk =>
      q₀ jk.1 1 + (q₀ jk.2 1 - q₀ jk.1 1) * (x - q₀ jk.1 0) / (q₀ jk.2 0 - q₀ jk.1 0)
    have hy_lt : p (Fin.last n) 1 - ε < p (Fin.last n) 1 + ε := by linarith
    obtain ⟨y, hay, hby, hy_nmem⟩ :=
      exists_rat_btwn_not_mem (Finset.univ.image forbY) hy_lt
    have hx_ne : ∀ j : Fin n, q₀ j 0 ≠ x := by
      intro j hj
      exact hx_nmem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have h_ori_last : ∀ j k : Fin n, j ≠ k → oriQ (q₀ j) (q₀ k) ![x, y] ≠ 0 := by
      intro j k hjk hori
      have hden : q₀ k 0 - q₀ j 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq₀.1 j k hjk))
      have hy_eq : y = forbY (j, k) := by
        apply sub_eq_zero.mp
        have hmul : (y - forbY (j, k)) * (q₀ k 0 - q₀ j 0) = 0 := by
          dsimp only [forbY]
          unfold oriQ at hori
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hori
          field_simp [hden]
          linear_combination hori
        exact (mul_eq_zero.mp hmul).resolve_right hden
      exact hy_nmem (Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, hy_eq.symm⟩)
    let q : Fin (n + 1) → Fin 2 → ℚ := Fin.snoc q₀ ![x, y]
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro j' _; simpa [q] using (hx_ne j').symm
      · intro i' j
        refine Fin.lastCases ?_ ?_ j
        · intro _; simpa [q] using hx_ne i'
        · intro j' hij'
          simp only [q, Fin.snoc_castSucc]
          exact hq₀.1 i' j' (fun h => hij' (congrArg Fin.castSucc h))
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · intro k hij _ _; exact absurd rfl hij
        · intro j' k
          refine Fin.lastCases ?_ ?_ k
          · intro _ hik _; exact absurd rfl hik
          · intro k' _ _ hjk'
            simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
            rw [oriQ_cyc]
            exact h_ori_last j' k' (fun h => hjk' (congrArg Fin.castSucc h))
      · intro i' j
        refine Fin.lastCases ?_ ?_ j
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · intro _ _ hjk; exact absurd rfl hjk
          · intro k' _ hik' _
            simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
            rw [oriQ_swap23]
            exact neg_ne_zero.mpr (h_ori_last i' k' (fun h => hik' (congrArg Fin.castSucc h)))
        · intro j' k
          refine Fin.lastCases ?_ ?_ k
          · intro hij' _ _
            simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
            exact h_ori_last i' j' (fun h => hij' (congrArg Fin.castSucc h))
          · intro k' hij' hik' hjk'
            simp only [q, Fin.snoc_castSucc]
            exact hq₀.2 i' j' k'
              (fun h => hij' (congrArg Fin.castSucc h))
              (fun h => hik' (congrArg Fin.castSucc h))
              (fun h => hjk' (congrArg Fin.castSucc h))
    · intro i c
      refine Fin.lastCases ?_ ?_ i
      · fin_cases c
        · simpa [q, abs_sub_lt_iff] using ⟨by linarith, by linarith⟩
        · simpa [q, abs_sub_lt_iff] using ⟨by linarith, by linarith⟩
      · intro i'
        simpa [q] using hnear₀ i' c

/-! ## Section 5: Perturbed Rational Drawing Satisfies `IsOnePlaneDrawing` -/

private lemma exists_rat_gen_onePlaneDrawing {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) :
    ∃ q : Fin n → Fin 2 → ℚ, genQ q ∧ IsOnePlaneDrawing G (posQ ∘ q) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_uniform_sep p
  obtain ⟨q, hq, hnear_coord⟩ := exists_rat_gen_near n p (by linarith : 0 < δ / 4)
  let p' : Fin n → Plane := posQ ∘ q
  have hnear : ∀ v, dist (p' v) (p v) < δ / 2 :=
    fun v => dist_posQ_lt_of_coord_lt hδ (hnear_coord v 0) (hnear_coord v 1)
  refine ⟨q, hq, posQ_injective_of_genQ hq, ?_⟩
  intro e he
  refine Sym2.ind (fun i j hij => ?_) e he
  have hij_ne : i ≠ j := hij.ne
  refine ⟨disjoint_openSegment_range_of_genQ hq hij_ne, ?_⟩
  have hsub :
      {f ∈ G.edgeSet | f ≠ s(i, j) ∧ (edgeInterior p' s(i, j) ∩ edgeInterior p' f).Nonempty} ⊆
        {f ∈ G.edgeSet | f ≠ s(i, j) ∧ (edgeInterior p s(i, j) ∩ edgeInterior p f).Nonempty} := by
    intro f hf
    rcases hf with ⟨hfE, hfne, hfint⟩
    refine ⟨hfE, hfne, ?_⟩
    by_contra hnc
    revert hfE hfne hfint hnc
    refine Sym2.ind (fun k l hkl hne hfp hfp_orig => ?_) f
    dsimp only [p', Function.comp_apply, edgeInterior, Sym2.lift_mk] at hfp
    have hkl_ne : k ≠ l := hkl.ne
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h => hne (by subst h; rfl)
      exact not_inter_adjacent_of_genQ hq hij_ne hkl_ne hjl hfp
    · by_cases hil : i = l
      · subst hil
        have hjk : j ≠ k := fun h => hne (by subst h; exact Sym2.eq_swap)
        have hfp' : (openSegment ℝ (posQ (q i)) (posQ (q j)) ∩
            openSegment ℝ (posQ (q i)) (posQ (q k))).Nonempty := by
          simpa only [openSegment_symm ℝ (posQ (q k)) (posQ (q i))] using hfp
        exact not_inter_adjacent_of_genQ hq hij_ne hkl_ne.symm hjk hfp'
      · by_cases hjk : j = k
        · subst hjk
          have hfp' : (openSegment ℝ (posQ (q j)) (posQ (q i)) ∩
              openSegment ℝ (posQ (q j)) (posQ (q l))).Nonempty := by
            simpa only [openSegment_symm ℝ (posQ (q i)) (posQ (q j))] using hfp
          exact not_inter_adjacent_of_genQ hq hij_ne.symm hkl_ne hil hfp'
        · by_cases hjl : j = l
          · subst hjl
            have hfp' : (openSegment ℝ (posQ (q j)) (posQ (q i)) ∩
                openSegment ℝ (posQ (q j)) (posQ (q k))).Nonempty := by
              simpa only [openSegment_symm ℝ (posQ (q i)) (posQ (q j)),
                openSegment_symm ℝ (posQ (q k)) (posQ (q j))] using hfp
            exact not_inter_adjacent_of_genQ hq hij_ne.symm hkl_ne.symm hik hfp'
          · have hdisj_orig : Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) :=
              disjoint_segment_of_noncrossing hp hij hkl hik hil hjk hjl hfp_orig
            have hdisj_pert : Disjoint (segment ℝ (p' i) (p' j)) (segment ℝ (p' k) (p' l)) :=
              disjoint_segment_of_perturbation hnear (hsep i j k l hdisj_orig)
            obtain ⟨z, hz1, hz2⟩ := hfp
            exact Set.disjoint_left.mp hdisj_pert
              (openSegment_subset_segment ℝ _ _ hz1)
              (openSegment_subset_segment ℝ _ _ hz2)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hp.2 s(i, j) hij).2

/-! ## Section 6: Scaling Rational Coordinates to Integral Coordinates -/

private lemma edgeInterior_smul {n : ℕ} (p : Fin n → Plane) (d : ℝ) (e : Sym2 (Fin n)) :
    edgeInterior (fun i => d • p i) e = (fun x => d • x) '' edgeInterior p e := by
  refine Sym2.ind (fun i j => ?_) e
  ext z
  simp only [edgeInterior, Sym2.lift_mk, Set.mem_image, openSegment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • p i + b • p j, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    simp only [smul_add, smul_comm d]
  · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    simp only [smul_add, smul_comm d]

private lemma isOnePlaneDrawing_smul {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Plane}
    {d : ℝ} (hd : d ≠ 0) (hp : IsOnePlaneDrawing G p) :
    IsOnePlaneDrawing G (fun i => d • p i) := by
  have hinj_d : Function.Injective (fun x : Plane => d • x) := smul_right_injective Plane hd
  refine ⟨fun i j hij => hp.1 (hinj_d hij), ?_⟩
  intro e he
  have hrange : Set.range (fun i => d • p i) = (fun x => d • x) '' Set.range p := by
    ext z
    simp [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rw [edgeInterior_smul, hrange]
    exact Set.disjoint_image_of_injective hinj_d (hp.2 e he).1
  · have hset :
        {f ∈ G.edgeSet | f ≠ e ∧
          (edgeInterior (fun i => d • p i) e ∩ edgeInterior (fun i => d • p i) f).Nonempty} =
        {f ∈ G.edgeSet | f ≠ e ∧ (edgeInterior p e ∩ edgeInterior p f).Nonempty} := by
      ext f
      simp only [Set.mem_ofPred_eq, edgeInterior_smul, ← Set.image_inter hinj_d, Set.image_nonempty]
    rw [hset]
    exact (hp.2 e he).2

end OMA.P_mo_314983_R2_H1

theorem OMA.solution : OMA.R_mo_314983_R2.H1 := by
  intro n G p hp
  dsimp only
  change ∃ B : Fin n → Fin 2 → ℤ,
    OMA.P_mo_314983_R2_H1.gen B ∧
    OMA.S_mo_314983.IsOnePlaneDrawing G (OMA.P_mo_314983_R2_H1.pos ∘ B)
  obtain ⟨q, hq, hq_draw⟩ := OMA.P_mo_314983_R2_H1.exists_rat_gen_onePlaneDrawing hp
  let D : ℕ := ∏ i : Fin n, (q i 0).den * (q i 1).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Nat.mul_pos (q i 0).pos (q i 1).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let B : Fin n → Fin 2 → ℤ := fun i c => (q i c).num * ((D / (q i c).den : ℕ) : ℤ)
  have hB_eq : ∀ i c, (B i c : ℚ) = (D : ℚ) * q i c := by
    intro i c
    have hdvd_i : (q i 0).den * (q i 1).den ∣ D :=
      Finset.dvd_prod_of_mem (fun k => (q k 0).den * (q k 1).den) (Finset.mem_univ i)
    have hdvd : (q i c).den ∣ D := by
      fin_cases c
      · exact dvd_trans (dvd_mul_right _ _) hdvd_i
      · exact dvd_trans (dvd_mul_left _ _) hdvd_i
    have hq_den_ne : ((q i c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i c).pos.ne'
    have hmul : ((D / (q i c).den : ℕ) : ℚ) * ((q i c).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    dsimp only [B]
    push_cast
    calc
      ((q i c).num : ℚ) * ((D / (q i c).den : ℕ) : ℚ)
          = (((q i c).num : ℚ) / ((q i c).den : ℚ)) *
              (((D / (q i c).den : ℕ) : ℚ) * ((q i c).den : ℚ)) := by
            field_simp [hq_den_ne]
      _ = q i c * (D : ℚ) := by rw [Rat.num_div_den, hmul]
      _ = (D : ℚ) * q i c := mul_comm _ _
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [hB_eq i 0, hB_eq j 0]
    exact fun h => hq.1 i j hij (mul_left_cancel₀ hD_ne h)
  · intro i j k hij hik hjk
    have hori_eq : OMA.P_mo_314983_R2_H1.ori (B i) (B j) (B k) =
        (D : ℚ) * (D : ℚ) * OMA.P_mo_314983_R2_H1.oriQ (q i) (q j) (q k) := by
      unfold OMA.P_mo_314983_R2_H1.ori OMA.P_mo_314983_R2_H1.oriQ
      rw [hB_eq i 0, hB_eq i 1, hB_eq j 0, hB_eq j 1, hB_eq k 0, hB_eq k 1]
      ring
    rw [hori_eq]
    exact mul_ne_zero (mul_ne_zero hD_ne hD_ne) (hq.2 i j k hij hik hjk)
  · have hpos_eq : (OMA.P_mo_314983_R2_H1.pos ∘ B) =
        fun i => (D : ℝ) • OMA.P_mo_314983_R2_H1.posQ (q i) := by
      funext i
      ext c
      change ((B i c : ℚ) : ℝ) = (D : ℝ) * (q i c : ℝ)
      rw [hB_eq i c]
      push_cast
      rfl
    rw [hpos_eq]
    exact OMA.P_mo_314983_R2_H1.isOnePlaneDrawing_smul
      (Nat.cast_ne_zero.mpr hD_pos.ne') hq_draw
