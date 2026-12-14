import OMAReductions.R_mo_233369_R1

namespace OMA.P_mo_233369_R1_H1

open Filter Topology OMA.S_mo_233369

private lemma exists_diag_ge {S : Type} {P : ℝ → S → S → ℝ} (hP : IsTransitionFunction P)
    (K : Finset S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k ∈ K, (5 / 6 : ℝ) ≤ P h k k := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, fun _ _ _ _ hk => (Finset.notMem_empty _ hk).elim⟩
  | @insert a s _ ih =>
    obtain ⟨δ₁, hδ₁, hs⟩ := ih
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ Set.Ioi 0 → dist (P t a a) 1 < 1 / 6 :=
      eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp (hP.standard a)) (1 / 6) (by norm_num))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, ha⟩ := hev
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
    intro h hh hδ k hk
    rcases Finset.mem_insert.mp hk with rfl | hks
    · have hdist : dist h 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh]
        exact lt_of_le_of_lt (hδ.trans (min_le_right _ _)) (by linarith)
      have hpa := ha hdist hh
      rw [Real.dist_eq, abs_sub_lt_iff] at hpa
      linarith
    · exact hs h hh (hδ.trans (min_le_left _ _)) k hks

private lemma finset_sum_tsum {S : Type} (K : Finset S) (g : S → S → ℝ)
    (hg : ∀ l ∈ K, Summable (g l)) :
    (∑ l ∈ K, ∑' k, g l k) = ∑' k, ∑ l ∈ K, g l k := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [tsum_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ih (fun l hl => hg l (Finset.mem_insert_of_mem hl))]
    have hsa : Summable (fun k => ∑ l ∈ s, g l k) :=
      summable_sum fun l hl => hg l (Finset.mem_insert_of_mem hl)
    rw [← (hg a (Finset.mem_insert_self a s)).tsum_add hsa]
    congr 1
    ext k
    rw [Finset.sum_insert has]

theorem main_aux : OMA.R_mo_233369_R1.H1 := by
  classical
  intro S _ P hP K
  obtain ⟨δ, hδ, hdiag⟩ := exists_diag_ge hP K
  refine ⟨δ, hδ, fun h hh hhδ u v hu hv hcore hEq => ?_⟩
  let w : S → ℝ := fun k => u k - v k
  have hw : Summable w := hu.sub hv
  have hw_abs : Summable (fun k => |w k|) := hw.abs
  have hP_le_one : ∀ k l : S, P h k l ≤ 1 := fun k l =>
    (Summable.le_tsum (hP.summable h hh.le k) l
      (fun j _ => hP.nonneg h hh.le k j)).trans_eq (hP.stochastic h hh.le k)
  have huP : ∀ l : S, Summable (fun k => u k * P h k l) := by
    intro l
    refine Summable.of_norm_bounded hu.abs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg h hh.le k l)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hP_le_one k l)
  have hvP : ∀ l : S, Summable (fun k => v k * P h k l) := by
    intro l
    refine Summable.of_norm_bounded hv.abs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg h hh.le k l)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hP_le_one k l)
  have hwP_eq : ∀ l k : S, w k * P h k l = u k * P h k l - v k * P h k l := fun l k => by
    dsimp only [w]
    ring
  have hwP : ∀ l : S, Summable (fun k => w k * P h k l) := by
    intro l
    simpa only [← hwP_eq l] using (huP l).sub (hvP l)
  have hwP_zero : ∀ l : S, (∑' k, w k * P h k l) = 0 := by
    intro l
    simp_rw [hwP_eq l]
    rw [(huP l).tsum_sub (hvP l), hEq l, sub_self]
  let diag : S → S → ℝ := fun l k => if k = l then w l * P h l l else 0
  let off : S → S → ℝ := fun l k => if k = l then 0 else w k * P h k l
  let offAbs : S → S → ℝ := fun l k => if k = l then 0 else |w k| * P h k l
  have hdiag_sum : ∀ l : S, Summable (diag l) := fun l =>
    summable_of_ne_finset_zero (s := {l}) fun k hk =>
      if_neg (by simpa [Finset.mem_singleton] using hk)
  have hoff_eq : ∀ l k : S, off l k = w k * P h k l - diag l k := fun l k => by
    dsimp only [off, diag]
    split_ifs with hkl
    · rw [hkl, sub_self]
    · rw [sub_zero]
  have hoff : ∀ l : S, Summable (off l) := fun l => by
    simpa only [← hoff_eq l] using (hwP l).sub (hdiag_sum l)
  have hoff_abs_eq : ∀ l k : S, |off l k| = offAbs l k := fun l k => by
    dsimp only [off, offAbs]
    split_ifs
    · exact abs_zero
    · rw [abs_mul, abs_of_nonneg (hP.nonneg h hh.le k l)]
  have hoffAbs : ∀ l : S, Summable (offAbs l) := fun l => by
    simpa only [hoff_abs_eq l] using (hoff l).abs
  have hpt : ∀ l : S, |w l| * P h l l ≤ ∑' k, offAbs l k := by
    intro l
    have htsum_off : (∑' k, off l k) = -(w l * P h l l) := by
      simp_rw [hoff_eq l]
      rw [(hwP l).tsum_sub (hdiag_sum l), hwP_zero l, zero_sub]
      congr 1
      dsimp only [diag]
      rw [tsum_eq_single l (fun k hkl => if_neg hkl), if_pos rfl]
    have hnorm := norm_tsum_le_tsum_norm (hoff l).norm
    simp only [Real.norm_eq_abs, hoff_abs_eq l, htsum_off, abs_neg, abs_mul,
      abs_of_nonneg (hP.nonneg h hh.le l l)] at hnorm
    exact hnorm
  have hLHS : (5 / 6 : ℝ) * ∑ l ∈ K, |w l| ≤ ∑ l ∈ K, |w l| * P h l l := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hdiag h hh hhδ l hl) (abs_nonneg _)
  have hMid1 : ∑ l ∈ K, |w l| * P h l l ≤ ∑' k, ∑ l ∈ K, offAbs l k := by
    calc ∑ l ∈ K, |w l| * P h l l
        ≤ ∑ l ∈ K, ∑' k, offAbs l k := Finset.sum_le_sum fun l _ => hpt l
      _ = ∑' k, ∑ l ∈ K, offAbs l k := finset_sum_tsum K offAbs fun l _ => hoffAbs l
  have hrow : ∀ k : S, (∑ l ∈ K, offAbs l k) ≤
      |w k| - if k ∈ K then (5 / 6 : ℝ) * |w k| else 0 := by
    intro k
    have hfac : (∑ l ∈ K, offAbs l k) = |w k| * ∑ l ∈ K, if k = l then (0 : ℝ) else P h k l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [offAbs]
      split_ifs <;> ring
    have hsumP : ∑ l ∈ K, P h k l ≤ 1 :=
      (Summable.sum_le_tsum K (fun l _ => hP.nonneg h hh.le k l)
        (hP.summable h hh.le k)).trans_eq (hP.stochastic h hh.le k)
    rw [hfac]
    by_cases hk : k ∈ K
    · rw [if_pos hk]
      have hite : ∑ l ∈ K, (if k = l then P h k l else 0) = P h k k := by
        rw [Finset.sum_eq_single k (fun l _ hlk => if_neg hlk.symm) (fun h => (h hk).elim),
          if_pos rfl]
      have hsplit : (∑ l ∈ K, if k = l then (0 : ℝ) else P h k l) + P h k k =
          ∑ l ∈ K, P h k l := by
        conv_lhs => rw [← hite, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> ring
      have hdiagk : (5 / 6 : ℝ) ≤ P h k k := hdiag h hh hhδ k hk
      have hrem : (∑ l ∈ K, if k = l then (0 : ℝ) else P h k l) ≤ 1 / 6 := by linarith
      calc |w k| * ∑ l ∈ K, (if k = l then (0 : ℝ) else P h k l)
          ≤ |w k| * (1 / 6) := mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
        _ = |w k| - (5 / 6 : ℝ) * |w k| := by ring
    · rw [if_neg hk, sub_zero]
      have hsum_eq : (∑ l ∈ K, if k = l then (0 : ℝ) else P h k l) = ∑ l ∈ K, P h k l := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [if_neg (by rintro rfl; exact hk hl)]
      rw [hsum_eq]
      exact mul_le_of_le_one_right (abs_nonneg _) hsumP
  have hcoreTerm_sum : Summable (fun k => if k ∈ K then (5 / 6 : ℝ) * |w k| else 0) :=
    summable_of_ne_finset_zero (s := K) fun k hk => if_neg hk
  have hoffAbs_sum : Summable (fun k => ∑ l ∈ K, offAbs l k) :=
    summable_sum fun l _ => hoffAbs l
  have hMid2 : (∑' k, ∑ l ∈ K, offAbs l k) ≤ (∑' k, |w k|) - (5 / 6 : ℝ) * ∑ k ∈ K, |w k| := by
    have hle := hoffAbs_sum.tsum_le_tsum hrow (hw_abs.sub hcoreTerm_sum)
    have hsub := hw_abs.tsum_sub hcoreTerm_sum
    have hcore_tsum : (∑' k, if k ∈ K then (5 / 6 : ℝ) * |w k| else 0) =
        (5 / 6 : ℝ) * ∑ k ∈ K, |w k| := by
      rw [tsum_eq_sum (s := K) (fun k hk => if_neg hk), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos hk]
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ K, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htsum_nn : 0 ≤ ∑' k, |w k| := tsum_nonneg fun _ => abs_nonneg _
  have hzero : (∑' k, |w k|) = 0 := by linarith
  funext k
  have hle_k : |w k| ≤ ∑' j, |w j| :=
    Summable.le_tsum hw_abs k fun _ _ => abs_nonneg _
  have habs0 : |w k| = 0 := le_antisymm (hle_k.trans hzero.le) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

end OMA.P_mo_233369_R1_H1

theorem OMA.solution : OMA.R_mo_233369_R1.H1 :=
  OMA.P_mo_233369_R1_H1.main_aux
