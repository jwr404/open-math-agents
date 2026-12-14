import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.S_arxiv_2609_27836

namespace OMA.P_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1_H2

/-! ## Verbatim local definitions matching the parent reduction -/

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])

private lemma occupation_sum {m n : ℕ} (v : Fin n → Fin m) : ∑ i, occupation v i = n := by
  unfold occupation
  simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ v

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def rootedEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w

private noncomputable def highTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 3) n) : ℝ :=
  if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w

private noncomputable def highEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w

/-! ## Interval counting, path dropping/lifting, and single-block predicate -/

private lemma card_fin_Ico {n a b : ℕ} (_hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun k : Fin n => a ≤ k.val ∧ k.val < b).card = b - a := by
  have him :
      ((Finset.univ.filter fun k : Fin n => a ≤ k.val ∧ k.val < b).image Fin.val) =
        Finset.Ico a b := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hm
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]

private def dropPath {r n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (r + 3) n) : OMA.S_arxiv_2609_27836.Path (r + 2) n :=
  fun t => ⟨(w t).val - 1, by have := (w t).isLt; omega⟩

private noncomputable def qOf {r n : ℕ} (u : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℕ := by
  classical
  exact if h : ∃ m, extendPath u m ≠ 0 then Nat.find h else 0

private noncomputable def liftPath {r L n : ℕ} (u : OMA.S_arxiv_2609_27836.Path (r + 2) n) (k : Fin (L + 1)) :
    OMA.S_arxiv_2609_27836.Path (r + 3) n :=
  fun t =>
    if t.val < qOf u - (k.val + 1) then 0
    else if t.val < qOf u then 1
    else ⟨(u t).val + 1, by have := (u t).isLt; omega⟩

private structure HasBlock {r n : ℕ} (p q : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 3) n) : Prop where
  hp : 1 ≤ p
  hpq : p < q
  hqn : q ≤ n
  hzero : ∀ t : Fin (n + 1), t.val < p → w t = 0
  hone : ∀ t : Fin (n + 1), p ≤ t.val → t.val < q → w t = 1
  hge : ∀ t : Fin (n + 1), q ≤ t.val → 2 ≤ (w t).val

/-! ## Factorization of weights and tests on `HasBlock` paths -/

private lemma dropPath_zero_iff {r n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) (t : Fin (n + 1)) : dropPath w t = 0 ↔ t.val < q := by
  by_cases htp : t.val < p
  · have hw := hb.hzero t htp
    have hq : t.val < q := lt_trans htp hb.hpq
    simp [dropPath, hw, hq]
  · by_cases htq : t.val < q
    · have hw := hb.hone t (le_of_not_gt htp) htq
      simp [dropPath, hw, htq]
    · have hw := hb.hge t (le_of_not_gt htq)
      have hne : dropPath w t ≠ 0 := by
        intro hz
        have hv := congrArg Fin.val hz
        simp [dropPath] at hv
        omega
      simp [htq, hne]

private lemma dropPath_endpoints {r n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) :
    dropPath w 0 = 0 ∧ dropPath w (Fin.last n) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [dropPath_zero_iff hb 0]
    exact lt_of_lt_of_le (Nat.zero_lt_of_lt hb.hp) hb.hpq.le
  · rw [ne_eq, dropPath_zero_iff hb (Fin.last n), Fin.val_last]
    exact not_lt.mpr hb.hqn

private lemma qOf_dropPath {r n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) : qOf (dropPath w) = q := by
  classical
  have hex : ∃ m, extendPath (dropPath w) m ≠ 0 := by
    refine ⟨n, ?_⟩
    rw [show extendPath (dropPath w) n = dropPath w (Fin.last n) from
      extendPath_eq (dropPath w) (Fin.last n)]
    exact (dropPath_endpoints hb).2
  unfold qOf
  rw [dif_pos hex]
  apply le_antisymm
  · apply Nat.find_min'
    have hqn := hb.hqn
    rw [show extendPath (dropPath w) q = dropPath w ⟨q, Nat.lt_succ_of_le hqn⟩ from
      extendPath_eq (dropPath w) ⟨q, Nat.lt_succ_of_le hqn⟩,
      ne_eq, dropPath_zero_iff hb]
    exact lt_irrefl q
  · apply le_of_not_gt
    intro hlt
    have hspec := Nat.find_spec hex
    have hm : Nat.find hex ≤ n := le_trans hlt.le hb.hqn
    rw [show extendPath (dropPath w) (Nat.find hex) =
        dropPath w ⟨Nat.find hex, Nat.lt_succ_of_le hm⟩ from
      extendPath_eq (dropPath w) ⟨Nat.find hex, Nat.lt_succ_of_le hm⟩] at hspec
    exact hspec ((dropPath_zero_iff hb _).mpr hlt)

private lemma liftPath_dropPath {r L n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) (hlen : q - p ≤ L + 1) :
    liftPath (L := L) (dropPath w) ⟨q - p - 1, by have := hb.hpq; omega⟩ = w := by
  funext t
  have hq : qOf (dropPath w) = q := qOf_dropPath hb
  have hsub : q - ((q - p - 1) + 1) = p := by
    have := hb.hpq
    omega
  unfold liftPath
  rw [hq, hsub]
  by_cases htp : t.val < p
  · rw [if_pos htp, (hb.hzero t htp).symm]
  · rw [if_neg htp]
    by_cases htq : t.val < q
    · rw [if_pos htq, (hb.hone t (le_of_not_gt htp) htq).symm]
    · rw [if_neg htq]
      have hge := hb.hge t (le_of_not_gt htq)
      ext
      simp [dropPath]
      omega

private lemma leftCounts_one_of_hasBlock {r n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) : leftCounts w 1 = q - p := by
  have hfil :
      (Finset.univ.filter fun k : Fin n => w k.castSucc = 1) =
        Finset.univ.filter fun k : Fin n => p ≤ k.val ∧ k.val < q := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_cases hkp : k.val < p
      · have := hb.hzero k.castSucc hkp
        rw [this] at hk
        exact absurd (congrArg Fin.val hk) (by simp)
      · by_cases hkq : k.val < q
        · exact ⟨le_of_not_gt hkp, hkq⟩
        · have := hb.hge k.castSucc (le_of_not_gt hkq)
          have hv := congrArg Fin.val hk
          change (w k.castSucc).val = 1 at hv
          omega
    · rintro ⟨hkp, hkq⟩
      exact hb.hone k.castSucc hkp hkq
  unfold leftCounts occupation
  rw [hfil]
  exact card_fin_Ico hb.hpq.le hb.hqn

private lemma rightCounts_one_of_hasBlock {r n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) : rightCounts w 1 = q - p := by
  have hfil :
      (Finset.univ.filter fun k : Fin n => w k.succ = 1) =
        Finset.univ.filter fun k : Fin n => p - 1 ≤ k.val ∧ k.val < q - 1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp := hb.hp
    have hpq := hb.hpq
    constructor
    · intro hk
      by_cases hkp : k.val + 1 < p
      · have := hb.hzero k.succ hkp
        rw [this] at hk
        exact absurd (congrArg Fin.val hk) (by simp)
      · by_cases hkq : k.val + 1 < q
        · omega
        · have := hb.hge k.succ (le_of_not_gt hkq)
          have hv := congrArg Fin.val hk
          change (w k.succ).val = 1 at hv
          omega
    · intro h
      have hkp : p ≤ k.succ.val := by simp [Fin.val_succ]; omega
      have hkq : k.succ.val < q := by simp [Fin.val_succ]; omega
      exact hb.hone k.succ hkp hkq
  unfold rightCounts occupation
  rw [hfil, card_fin_Ico (by have := hb.hpq; omega) (by have := hb.hqn; omega)]
  have := hb.hp
  have := hb.hpq
  omega

private lemma counts_shift_of_dropPath {r n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (r + 3) n) (s : Fin (r + 1)) :
    leftCounts w s.succ.succ = leftCounts (dropPath w) s.succ ∧
      rightCounts w s.succ.succ = rightCounts (dropPath w) s.succ := by
  have heqv (t : Fin (n + 1)) : w t = s.succ.succ ↔ dropPath w t = s.succ := by
    simp [Fin.ext_iff, dropPath]
  constructor
  · simp [leftCounts, occupation, heqv]
  · simp [rightCounts, occupation, heqv]

private lemma degree_of_hasBlock {r n p q : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) : degree w = degree (dropPath w) + 1 := by
  have hw0 : (w 0).val = 0 := congrArg Fin.val (hb.hzero 0 (by simp; have := hb.hp; omega))
  have hu0 : (dropPath w 0).val = 0 := congrArg Fin.val (dropPath_endpoints hb).1
  have hedge (k : Fin n) :
      rise (w k.castSucc) (w k.succ) =
        rise (dropPath w k.castSucc) (dropPath w k.succ) + if k.val = p - 1 then 1 else 0 := by
    have hp := hb.hp
    have hpq := hb.hpq
    by_cases h1 : k.val + 1 < p
    · have ha := hb.hzero k.castSucc (by simp; omega)
      have hb' := hb.hzero k.succ (by simp; omega)
      have hua : dropPath w k.castSucc = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
      have hub : dropPath w k.succ = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
      have hne : k.val ≠ p - 1 := by omega
      simp [rise, ha, hb', hua, hub, hne]
    · by_cases h2 : k.val = p - 1
      · have ha := hb.hzero k.castSucc (by simp; omega)
        have hb' := hb.hone k.succ (by simp; omega) (by simp; omega)
        have hua : dropPath w k.castSucc = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
        have hub : dropPath w k.succ = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
        simp [rise, ha, hb', hua, hub, h2]
      · have hkp : p ≤ k.val := by omega
        have ha1 : 1 ≤ (w k.castSucc).val := by
          by_cases hkq : k.val < q
          · exact le_of_eq (congrArg Fin.val (hb.hone k.castSucc hkp hkq)).symm
          · exact le_trans (by decide) (hb.hge k.castSucc (le_of_not_gt hkq))
        have hb1 : 1 ≤ (w k.succ).val := by
          have hkps : p ≤ k.succ.val := by simp [Fin.val_succ]; omega
          by_cases hkq : k.succ.val < q
          · exact le_of_eq (congrArg Fin.val (hb.hone k.succ hkps hkq)).symm
          · exact le_trans (by decide) (hb.hge k.succ (le_of_not_gt hkq))
        have hlt : w k.castSucc < w k.succ ↔ dropPath w k.castSucc < dropPath w k.succ := by
          change (w k.castSucc).val < (w k.succ).val ↔ (w k.castSucc).val - 1 < (w k.succ).val - 1
          omega
        simp [rise, hlt, h2]
  unfold degree
  rw [hw0, hu0, zero_add, zero_add]
  simp_rw [hedge, Finset.sum_add_distrib]
  have hp_mem : (⟨p - 1, by have := hb.hp; have := hb.hpq; have := hb.hqn; omega⟩ : Fin n) ∈
      (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hsum_ite :
      (∑ k : Fin n, if k.val = p - 1 then 1 else 0) = 1 := by
    have heq (k : Fin n) :
        (if k.val = p - 1 then 1 else 0) =
          if k = ⟨p - 1, by have := hb.hp; have := hb.hpq; have := hb.hqn; omega⟩ then 1 else 0 := by
      simp [Fin.ext_iff]
    simp_rw [heq]
    rw [Finset.sum_ite_eq', if_pos hp_mem]
  rw [hsum_ite]

private lemma residual_prod_of_hasBlock {r n p q : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) :
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) =
      a * (1 - a) ^ (q - p - 1) *
        ∏ k : Fin n, residual a 0 (dropPath w k.castSucc) (dropPath w k.succ) := by
  have hp := hb.hp
  have hpq := hb.hpq
  have hqn := hb.hqn
  have hedge (k : Fin n) :
      residual a 0 (w k.castSucc) (w k.succ) =
        (if k.val = p - 1 then a else 1) *
          (if p ≤ k.val ∧ k.val < q - 1 then 1 - a else 1) *
          residual a 0 (dropPath w k.castSucc) (dropPath w k.succ) := by
    by_cases h1 : k.val + 1 < p
    · have ha := hb.hzero k.castSucc (by simp; omega)
      have hb' := hb.hzero k.succ (by simp; omega)
      have hua : dropPath w k.castSucc = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
      have hub : dropPath w k.succ = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
      have hn1 : k.val ≠ p - 1 := by omega
      have hn2 : ¬ (p ≤ k.val ∧ k.val < q - 1) := by omega
      simp [residual, ha, hb', hua, hub, hn1, hn2]
    · by_cases h2 : k.val = p - 1
      · have ha := hb.hzero k.castSucc (by simp; omega)
        have hb' := hb.hone k.succ (by simp; omega) (by simp; omega)
        have hua : dropPath w k.castSucc = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
        have hub : dropPath w k.succ = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
        have hn2 : ¬ (p ≤ k.val ∧ k.val < q - 1) := by omega
        rw [if_pos h2, if_neg hn2, mul_one]
        simp [residual, ha, hb', hua, hub]
      · have hkp : p ≤ k.val := by omega
        by_cases h3 : k.val < q - 1
        · have ha := hb.hone k.castSucc hkp (by simp; omega)
          have hb' := hb.hone k.succ (by simp; omega) (by simp; omega)
          have hua : dropPath w k.castSucc = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
          have hub : dropPath w k.succ = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
          simp [residual, ha, hb', hua, hub, h2, hkp, h3]
        · have hkq : q - 1 ≤ k.val := by omega
          have hns : ¬ (p ≤ k.val ∧ k.val < q - 1) := by omega
          rw [if_neg h2, if_neg hns, one_mul, one_mul]
          by_cases h4 : k.val = q - 1
          · have ha := hb.hone k.castSucc hkp (by simp; omega)
            have hge := hb.hge k.succ (by simp [Fin.val_succ]; omega)
            have hua : dropPath w k.castSucc = 0 := (dropPath_zero_iff hb _).mpr (by simp; omega)
            have hub : dropPath w k.succ ≠ 0 := by
              rw [ne_eq, dropPath_zero_iff hb]
              simp [Fin.val_succ]
              omega
            have h1val : (1 : Fin (r + 3)).val = 1 := by
              simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ (r + 1)))]
            have hneq_w : w k.castSucc ≠ w k.succ := by
              intro h
              have hv := congrArg Fin.val h
              rw [ha, h1val] at hv
              omega
            have hneq_u : dropPath w k.castSucc ≠ dropPath w k.succ := by
              rw [hua]
              exact hub.symm
            have hup : (w k.succ).val = (w k.castSucc).val + 1 ↔
                (dropPath w k.succ).val = (dropPath w k.castSucc).val + 1 := by
              rw [ha, hua]
              change (w k.succ).val = (1 : Fin (r + 3)).val + 1 ↔ (w k.succ).val - 1 = 0 + 1
              rw [h1val]
              omega
            have hdown_w : (w k.castSucc).val ≠ (w k.succ).val + 1 := by
              rw [ha, h1val]
              omega
            have hdown_u : (dropPath w k.castSucc).val ≠ (dropPath w k.succ).val + 1 := by
              rw [hua]; simp
            simp [residual, hneq_w, hneq_u, hdown_w, hdown_u, hup]
          · have hkq' : q ≤ k.val := by omega
            have ha := hb.hge k.castSucc (by simp; omega)
            have hb' := hb.hge k.succ (by simp [Fin.val_succ]; omega)
            have hup : (w k.succ).val = (w k.castSucc).val + 1 ↔
                (dropPath w k.succ).val = (dropPath w k.castSucc).val + 1 := by
              change _ ↔ (w k.succ).val - 1 = (w k.castSucc).val - 1 + 1
              omega
            have hdown : (w k.castSucc).val = (w k.succ).val + 1 ↔
                (dropPath w k.castSucc).val = (dropPath w k.succ).val + 1 := by
              change _ ↔ (w k.castSucc).val - 1 = (w k.succ).val - 1 + 1
              omega
            have heqv : w k.castSucc = w k.succ ↔ dropPath w k.castSucc = dropPath w k.succ := by
              simp [Fin.ext_iff, dropPath]
              omega
            have hu_pos : 0 < (dropPath w k.castSucc).val := by
              change 0 < (w k.castSucc).val - 1
              omega
            have hw_pos : 0 < (w k.castSucc).val := by omega
            simp only [residual, hup, hdown, heqv, hw_pos, hu_pos, if_true]
            split_ifs <;> ring
  simp_rw [hedge, Finset.prod_mul_distrib]
  have hp_mem : (⟨p - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hprod1 : (∏ k : Fin n, if k.val = p - 1 then a else 1) = a := by
    have heq (k : Fin n) :
        (if k.val = p - 1 then a else 1) =
          if k = (⟨p - 1, by omega⟩ : Fin n) then a else 1 := by
      simp [Fin.ext_iff]
    simp_rw [heq]
    rw [Finset.prod_ite_eq', if_pos hp_mem]
  have hprod2 : (∏ k : Fin n, if p ≤ k.val ∧ k.val < q - 1 then 1 - a else 1) =
      (1 - a) ^ (q - p - 1) := by
    rw [← Finset.prod_filter, Finset.prod_const, card_fin_Ico (by omega) (by omega),
      show q - 1 - p = q - p - 1 by omega]
  rw [hprod1, hprod2]

private lemma countTest_succ_shift {r L : ℕ} {a : ℝ}
    {kw : Counts (r + 3)} {ku : Counts (r + 2)}
    (hbound : kw 1 ≤ L + 1) (hshift : ∀ i : Fin (r + 1), kw i.succ.succ = ku i.succ) :
    countTest (r + 1) a L kw = shallow a (upperBound r) ^ kw 1 * countTest r a L ku := by
  have hlast : kw (Fin.last (r + 2)) = ku (Fin.last (r + 1)) := by
    simpa [Fin.succ_last] using hshift (Fin.last r)
  have hex : (∃ i : Fin (r + 2), L + 1 < kw i.succ) ↔ ∃ i : Fin (r + 1), L + 1 < ku i.succ := by
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ (fun j hj => ⟨j, by rwa [← hshift j]⟩) i hi
      intro h0
      exact absurd h0 (not_lt.mpr (by simpa using hbound))
    · rintro ⟨j, hj⟩
      exact ⟨j.succ, by rwa [hshift j]⟩
  unfold countTest
  by_cases hcond : ku (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < ku i.succ
  · have hcondw : kw (Fin.last (r + 2)) = 0 ∨ ∃ i : Fin (r + 2), L + 1 < kw i.succ := by
      rwa [hlast, hex]
    rw [if_pos hcondw, if_pos hcond, mul_zero]
  · have hcondw : ¬ (kw (Fin.last (r + 2)) = 0 ∨ ∃ i : Fin (r + 2), L + 1 < kw i.succ) := by
      rwa [hlast, hex]
    rw [if_neg hcondw, if_neg hcond, hlast, Fin.prod_univ_succ]
    have h0 :
        shallow a (upperBound ((r + 1) - 1 - (0 : Fin (r + 1)).val)) ^
            kw (0 : Fin (r + 1)).succ.castSucc =
          shallow a (upperBound r) ^ kw 1 := by
      simp
    have hrest :
        (∏ j : Fin r,
            shallow a (upperBound ((r + 1) - 1 - (j.succ : Fin (r + 1)).val)) ^
              kw j.succ.succ.castSucc) =
          ∏ j : Fin r, shallow a (upperBound (r - 1 - j.val)) ^ ku j.succ.castSucc := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hidx : (r + 1) - 1 - (j.succ : Fin (r + 1)).val = r - 1 - j.val := by
        simp [Fin.val_succ]
        omega
      have hval : kw (j.succ : Fin (r + 1)).succ.castSucc = ku j.succ.castSucc := by
        have hfin1 : (j.succ : Fin (r + 1)).succ.castSucc = (j.castSucc : Fin (r + 1)).succ.succ := by
          ext; simp
        have hfin2 : (j.succ.castSucc : Fin (r + 2)) = (j.castSucc : Fin (r + 1)).succ := by
          ext; simp
        rw [hfin1, hfin2]
        exact hshift (j.castSucc : Fin (r + 1))
      rw [hidx, hval]
    rw [h0, hrest]
    ring

private lemma testDiff_of_hasBlock {r L n p q : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) (hlen : q - p ≤ L + 1) :
    testDiff (r + 1) a L w = shallow a (upperBound r) ^ (q - p) * testDiff r a L (dropPath w) := by
  have hl1 : leftCounts w 1 = q - p := leftCounts_one_of_hasBlock hb
  have hr1 : rightCounts w 1 = q - p := rightCounts_one_of_hasBlock hb
  have hcl := countTest_succ_shift (a := a) (L := L)
    (kw := leftCounts w) (ku := leftCounts (dropPath w))
    (hl1.le.trans hlen) (fun s => (counts_shift_of_dropPath w s).1)
  have hcr := countTest_succ_shift (a := a) (L := L)
    (kw := rightCounts w) (ku := rightCounts (dropPath w))
    (hr1.le.trans hlen) (fun s => (counts_shift_of_dropPath w s).2)
  rw [hl1] at hcl
  rw [hr1] at hcr
  unfold testDiff
  rw [hcl, hcr]
  ring

private lemma highTerm_of_hasBlock {r L n p q : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    (hb : HasBlock p q w) (hlen : q - p ≤ L + 1) :
    highTerm r a L w =
      a * (1 - a) ^ (q - p - 1) * (shallow a (upperBound r) ^ 2) ^ (q - p) *
        rootedTerm r a L (dropPath w) := by
  have hw0 : w 0 = 0 := hb.hzero 0 (by simp; have := hb.hp; omega)
  have hwn1 : w (Fin.last n) ≠ 1 := by
    intro h
    have hge := hb.hge (Fin.last n) (by simp [hb.hqn])
    have hv := congrArg Fin.val h
    change (w (Fin.last n)).val = 1 at hv
    omega
  have hwn0 : w (Fin.last n) ≠ 0 := by
    intro h
    have hge := hb.hge (Fin.last n) (by simp [hb.hqn])
    have hv := congrArg Fin.val h
    change (w (Fin.last n)).val = 0 at hv
    omega
  have hu := dropPath_endpoints hb
  have hdeg : degree w = r + 2 ↔ degree (dropPath w) = r + 1 := by
    rw [degree_of_hasBlock hb]
    omega
  unfold highTerm rootedTerm coefficient
  rw [if_neg hwn1, if_pos ⟨hw0, hwn0⟩, if_pos hu]
  by_cases hd : degree (dropPath w) = r + 1
  · rw [if_pos (hdeg.mpr hd), if_pos hd, residual_prod_of_hasBlock hb, testDiff_of_hasBlock hb hlen]
    ring
  · rw [if_neg (fun h => hd (hdeg.mp h)), if_neg hd, mul_zero]

/-! ## Support characterization for `rootedTerm` and `highTerm` -/

private lemma rootedTerm_support {r L n : ℕ} {a : ℝ}
    (hn : (r + 2) * (L + 1) < n) {u : OMA.S_arxiv_2609_27836.Path (r + 2) n} (hu : rootedTerm r a L u ≠ 0) :
    L + 2 ≤ qOf u ∧ qOf u ≤ n ∧ ∀ t : Fin (n + 1), u t = 0 ↔ t.val < qOf u := by
  classical
  have hend : u 0 = 0 ∧ u (Fin.last n) ≠ 0 := by
    by_contra h
    exact hu (by unfold rootedTerm; exact if_neg h)
  have hc : coefficient r a L u ≠ 0 := by
    simpa [rootedTerm, hend] using hu
  have hdeg : degree u = r + 1 := by
    by_contra h
    exact hc (by simp [coefficient, h])
  have hadm : admissible u := by
    by_contra h
    have hz := residual_prod_eq_zero (a := a) u h 0
    simp [coefficient, hz] at hc
  have hdiff : testDiff r a L u ≠ 0 := by
    by_contra h
    simp [coefficient, h] at hc
  obtain ⟨j_top, hj_top⟩ := top_of_nonzeroDiff u hdiff
  obtain ⟨hmono, hanti⟩ := leading_mountain u hadm hdeg hj_top
  have hlast_eq : extendPath u n = u (Fin.last n) := by
    simpa [Fin.val_last] using extendPath_eq u (Fin.last n)
  have hex : ∃ m, extendPath u m ≠ 0 := by
    refine ⟨n, ?_⟩
    rw [hlast_eq]
    exact hend.2
  have hq_def : qOf u = Nat.find hex := by simp [qOf, hex]
  have hqn : qOf u ≤ n := by
    rw [hq_def]
    apply Nat.find_min'
    rw [hlast_eq]
    exact hend.2
  have hqpos : 1 ≤ qOf u := by
    by_contra h0
    have hz : qOf u = 0 := by omega
    have hsp := Nat.find_spec hex
    rw [← hq_def, hz, show extendPath u 0 = u 0 from extendPath_eq u 0] at hsp
    exact hsp hend.1
  have hqj : qOf u ≤ j_top.val := by
    rw [hq_def]
    apply Nat.find_min'
    rw [extendPath_eq u j_top, hj_top]
    simp
  have hzero_iff (t : Fin (n + 1)) : u t = 0 ↔ t.val < qOf u := by
    constructor
    · intro hut
      by_contra hge
      have hqle : qOf u ≤ t.val := le_of_not_gt hge
      have hqne : u ⟨qOf u, Nat.lt_succ_of_le hqn⟩ ≠ 0 := by
        have hsp := Nat.find_spec hex
        rw [← hq_def, extendPath_eq u ⟨qOf u, Nat.lt_succ_of_le hqn⟩] at hsp
        exact hsp
      rcases le_total t j_top with htj | hjt
      · have hqj' : (⟨qOf u, Nat.lt_succ_of_le hqn⟩ : Fin (n + 1)) ≤ j_top := hqj
        have hqle' : (⟨qOf u, Nat.lt_succ_of_le hqn⟩ : Fin (n + 1)) ≤ t := hqle
        have hm := hmono (Set.mem_Iic.mpr hqj') (Set.mem_Iic.mpr htj) hqle'
        rw [hut] at hm
        exact hqne (le_antisymm hm (Fin.zero_le _))
      · have hm := hanti (Set.mem_Ici.mpr hjt) (Set.mem_Ici.mpr (Fin.le_last j_top)) (Fin.le_last t)
        rw [hut] at hm
        exact hend.2 (le_antisymm hm (Fin.zero_le _))
    · intro hlt
      by_contra hne
      have hmin := Nat.find_min' hex (m := t.val) (by rwa [extendPath_eq u t])
      rw [← hq_def] at hmin
      omega
  have hl0 : leftCounts u 0 = qOf u := by
    have hfil :
        (Finset.univ.filter fun k : Fin n => u k.castSucc = 0) =
          Finset.univ.filter fun k : Fin n => 0 ≤ k.val ∧ k.val < qOf u := by
      ext k
      simp [hzero_iff]
    unfold leftCounts occupation
    rw [hfil, card_fin_Ico (Nat.zero_le _) hqn, Nat.sub_zero]
  have hr0 : rightCounts u 0 = qOf u - 1 := by
    have hfil :
        (Finset.univ.filter fun k : Fin n => u k.succ = 0) =
          Finset.univ.filter fun k : Fin n => 0 ≤ k.val ∧ k.val < qOf u - 1 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hzero_iff, Fin.val_succ]
      omega
    unfold rightCounts occupation
    rw [hfil, card_fin_Ico (Nat.zero_le _) (by omega), Nat.sub_zero]
  have hcount_bound (k : Counts (r + 2)) (hk : countTest r a L k ≠ 0) :
      (∑ i : Fin (r + 1), k i.succ) ≤ (r + 1) * (L + 1) := by
    have hle : ∀ i : Fin (r + 1), k i.succ ≤ L + 1 := by
      intro i
      by_contra hgt
      exact hk (if_pos (Or.inr ⟨i, lt_of_not_ge hgt⟩))
    calc
      (∑ i : Fin (r + 1), k i.succ) ≤ ∑ _i : Fin (r + 1), (L + 1) :=
        Finset.sum_le_sum fun i _ => hle i
      _ = (r + 1) * (L + 1) := by simp
  have hqL : L + 2 ≤ qOf u := by
    have hmul : (r + 2) * (L + 1) = (L + 1) + (r + 1) * (L + 1) := by ring
    by_cases hct : countTest r a L (leftCounts u) = 0
    · have hcr : countTest r a L (rightCounts u) ≠ 0 := by
        intro h
        exact hdiff (by simp [testDiff, hct, h])
      have hsum := occupation_sum (fun i : Fin n => u i.succ)
      change ∑ s : Fin (r + 2), rightCounts u s = n at hsum
      rw [Fin.sum_univ_succ, hr0] at hsum
      have hb := hcount_bound (rightCounts u) hcr
      omega
    · have hsum := occupation_sum (fun i : Fin n => u i.castSucc)
      change ∑ s : Fin (r + 2), leftCounts u s = n at hsum
      rw [Fin.sum_univ_succ, hl0] at hsum
      have hb := hcount_bound (leftCounts u) hct
      omega
  exact ⟨hqL, hqn, hzero_iff⟩

private lemma liftPath_hasBlock {r L n : ℕ} {a : ℝ}
    (hn : (r + 2) * (L + 1) < n) {u : OMA.S_arxiv_2609_27836.Path (r + 2) n} (hu : rootedTerm r a L u ≠ 0)
    (k : Fin (L + 1)) :
    HasBlock (qOf u - (k.val + 1)) (qOf u) (liftPath u k) ∧
      dropPath (liftPath u k) = u := by
  obtain ⟨hqL, hqn, hzero⟩ := rootedTerm_support hn hu
  have hp : 1 ≤ qOf u - (k.val + 1) := by omega
  have hpq : qOf u - (k.val + 1) < qOf u := by omega
  have hblock : HasBlock (qOf u - (k.val + 1)) (qOf u) (liftPath u k) := by
    refine ⟨hp, hpq, hqn, ?_, ?_, ?_⟩
    · intro t ht
      simp [liftPath, ht]
    · intro t hpt htq
      have hnpt : ¬ t.val < qOf u - (k.val + 1) := not_lt.mpr hpt
      simp [liftPath, hnpt, htq]
    · intro t hqt
      have hnt : ¬ t.val < qOf u := not_lt.mpr hqt
      have hnt' : ¬ t.val < qOf u - (k.val + 1) := not_lt.mpr (le_trans hpq.le hqt)
      have hut : u t ≠ 0 := by rwa [ne_eq, hzero t]
      have hut_pos : 1 ≤ (u t).val := Nat.pos_of_ne_zero fun h =>
        hut (Fin.ext h)
      simp only [liftPath, if_neg hnt', if_neg hnt]
      change 2 ≤ (u t).val + 1
      omega
  have hdrop : dropPath (liftPath u k) = u := by
    funext t
    by_cases hpt : t.val < qOf u - (k.val + 1)
    · have hut : u t = 0 := (hzero t).mpr (lt_trans hpt hpq)
      ext
      simp [dropPath, liftPath, hpt, hut]
    · by_cases hqt : t.val < qOf u
      · have hut : u t = 0 := (hzero t).mpr hqt
        ext
        simp [dropPath, liftPath, hpt, hqt, hut]
      · have hpt' : ¬ t.val < qOf u - (k.val + 1) := hpt
        ext
        simp [dropPath, liftPath, hpt', hqt]
  exact ⟨hblock, hdrop⟩

private lemma highTerm_support {r L n : ℕ} {a : ℝ}
    {w : OMA.S_arxiv_2609_27836.Path (r + 3) n} (hw : highTerm r a L w ≠ 0) :
    ∃ p q, HasBlock p q w ∧ q - p ≤ L + 1 := by
  classical
  have hwn1 : w (Fin.last n) ≠ 1 := by
    intro h
    exact hw (by unfold highTerm; exact if_pos h)
  have hrw : rootedTerm (r + 1) a L w ≠ 0 := by
    simpa [highTerm, hwn1] using hw
  have hend : w 0 = 0 ∧ w (Fin.last n) ≠ 0 := by
    by_contra h
    exact hrw (by unfold rootedTerm; exact if_neg h)
  have hc : coefficient (r + 1) a L w ≠ 0 := by
    simpa [rootedTerm, hend] using hrw
  have hdeg : degree w = r + 2 := by
    by_contra h
    exact hc (by simp [coefficient, h])
  have hadm : admissible w := by
    by_contra h
    have hz := residual_prod_eq_zero (a := a) w h 0
    simp [coefficient, hz] at hc
  have hdiff : testDiff (r + 1) a L w ≠ 0 := by
    by_contra h
    simp [coefficient, h] at hc
  obtain ⟨j_top, hj_top⟩ := top_of_nonzeroDiff w hdiff
  obtain ⟨hmono, hanti⟩ := leading_mountain w hadm hdeg hj_top
  have hwn2 : 2 ≤ (w (Fin.last n)).val := by
    have hv := (w (Fin.last n)).val
    have h0 : (w (Fin.last n)).val ≠ 0 := fun h => hend.2 (Fin.ext h)
    have h1 : (w (Fin.last n)).val ≠ 1 := fun h => hwn1 (Fin.ext h)
    omega
  have hlast_eq : extendPath w n = w (Fin.last n) := by
    simpa [Fin.val_last] using extendPath_eq w (Fin.last n)
  have hex1 : ∃ m, 1 ≤ (extendPath w m).val :=
    ⟨n, by rw [hlast_eq]; omega⟩
  have hex2 : ∃ m, 2 ≤ (extendPath w m).val :=
    ⟨n, by rw [hlast_eq]; exact hwn2⟩
  let p := Nat.find hex1
  let q := Nat.find hex2
  have hqn : q ≤ n := Nat.find_min' hex2 (by rw [hlast_eq]; exact hwn2)
  have hqj : q ≤ j_top.val :=
    Nat.find_min' hex2 (by rw [extendPath_eq w j_top, hj_top, Fin.val_last]; omega)
  have hqpos : 1 ≤ q := by
    by_contra h0
    have hsp : 2 ≤ (extendPath w q).val := Nat.find_spec hex2
    rw [show q = 0 by omega, show extendPath w 0 = w 0 from extendPath_eq w 0, hend.1] at hsp
    simp at hsp
  have hq_spec : 2 ≤ (w ⟨q, Nat.lt_succ_of_le hqn⟩).val := by
    have := Nat.find_spec hex2
    rwa [extendPath_eq w ⟨q, Nat.lt_succ_of_le hqn⟩] at this
  have hqpred : (w ⟨q - 1, by omega⟩).val < 2 := by
    have hlt := Nat.find_min hex2 (m := q - 1) (by omega)
    rw [extendPath_eq w ⟨q - 1, by omega⟩] at hlt
    exact lt_of_not_ge hlt
  have hstep := (hadm ⟨q - 1, by omega⟩).1
  have hqpred_eq : (w ⟨q - 1, by omega⟩).val = 1 := by
    have hcast : (⟨q - 1, by omega⟩ : Fin n).castSucc = ⟨q - 1, by omega⟩ := rfl
    have hsucc : (⟨q - 1, by omega⟩ : Fin n).succ = ⟨q, Nat.lt_succ_of_le hqn⟩ := by
      ext; simp; omega
    rw [hcast, hsucc] at hstep
    omega
  have hpq : p < q := by
    have hle : p ≤ q - 1 :=
      Nat.find_min' hex1 (by rw [extendPath_eq w ⟨q - 1, by omega⟩, hqpred_eq])
    omega
  have hppos : 1 ≤ p := by
    by_contra h0
    have hsp : 1 ≤ (extendPath w p).val := Nat.find_spec hex1
    rw [show p = 0 by omega, show extendPath w 0 = w 0 from extendPath_eq w 0, hend.1] at hsp
    simp at hsp
  have hp_spec : 1 ≤ (w ⟨p, by omega⟩).val := by
    have := Nat.find_spec hex1
    rwa [extendPath_eq w ⟨p, by omega⟩] at this
  have hblock : HasBlock p q w := by
    refine ⟨hppos, hpq, hqn, ?_, ?_, ?_⟩
    · intro t ht
      have hlt := Nat.find_min hex1 (m := t.val) ht
      rw [extendPath_eq w t] at hlt
      exact Fin.ext (by simp [Nat.lt_one_iff.mp (lt_of_not_ge hlt)])
    · intro t hpt htq
      have htj : t ≤ j_top := show t.val ≤ j_top.val by omega
      have hpt_fin : (⟨p, by omega⟩ : Fin (n + 1)) ≤ t := hpt
      have hpj : (⟨p, by omega⟩ : Fin (n + 1)) ≤ j_top := show p ≤ j_top.val by omega
      have hm : (w ⟨p, by omega⟩).val ≤ (w t).val :=
        hmono (Set.mem_Iic.mpr hpj) (Set.mem_Iic.mpr htj) hpt_fin
      have hlt := Nat.find_min hex2 (m := t.val) htq
      rw [extendPath_eq w t] at hlt
      have hwt : (w t).val = 1 := by omega
      exact Fin.ext (by simp [hwt])
    · intro t hqt
      rcases le_total t j_top with htj | hjt
      · have hq_fin : (⟨q, Nat.lt_succ_of_le hqn⟩ : Fin (n + 1)) ≤ t := hqt
        have hm : (w ⟨q, Nat.lt_succ_of_le hqn⟩).val ≤ (w t).val :=
          hmono (Set.mem_Iic.mpr hqj) (Set.mem_Iic.mpr htj) hq_fin
        omega
      · have hm : (w (Fin.last n)).val ≤ (w t).val :=
          hanti (Set.mem_Ici.mpr hjt) (Set.mem_Ici.mpr (Fin.le_last j_top)) (Fin.le_last t)
        omega
  have hlen : q - p ≤ L + 1 := by
    by_contra hgt
    have hl1 : L + 1 < leftCounts w 1 := by
      rw [leftCounts_one_of_hasBlock hblock]
      exact lt_of_not_ge hgt
    have hr1 : L + 1 < rightCounts w 1 := by
      rw [rightCounts_one_of_hasBlock hblock]
      exact lt_of_not_ge hgt
    have hcl : countTest (r + 1) a L (leftCounts w) = 0 :=
      if_pos (Or.inr ⟨0, hl1⟩)
    have hcr : countTest (r + 1) a L (rightCounts w) = 0 :=
      if_pos (Or.inr ⟨0, hr1⟩)
    exact hdiff (by simp [testDiff, hcl, hcr])
  exact ⟨p, q, hblock, hlen⟩

/-! ## Bijection and evaluation of `highEndEnergy` -/

private lemma geom_eval (a x : ℝ) (L : ℕ) :
    (∑ k : Fin (L + 1), a * (1 - a) ^ k.val * (x ^ 2) ^ (k.val + 1)) =
      a * oneBlock (1 - a) x L := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a * (1 - a) ^ k * (x ^ 2) ^ (k + 1))]
  have hterm (k : ℕ) :
      a * (1 - a) ^ k * (x ^ 2) ^ (k + 1) = (a * x ^ 2) * ((1 - a) * x ^ 2) ^ k := by
    rw [pow_succ, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  unfold oneBlock geom
  ring

private theorem target :
    ∀ (r : ℕ) (a : ℝ) (L n : ℕ), 0 < a → a < 1 → (r + 2) * (L + 1) < n →
      highEndEnergy r a L n =
        a * oneBlock (1 - a) (shallow a (upperBound r)) L * rootedEnergy r a L n := by
  intro r a L n _ha _ha1 hn
  classical
  let U : Finset (OMA.S_arxiv_2609_27836.Path (r + 2) n) := Finset.univ.filter fun u => rootedTerm r a L u ≠ 0
  let S : Finset (OMA.S_arxiv_2609_27836.Path (r + 3) n) :=
    (U ×ˢ (Finset.univ : Finset (Fin (L + 1)))).image fun x => liftPath x.1 x.2
  have hsub :
      highEndEnergy r a L n = ∑ w ∈ S, highTerm r a L w := by
    unfold highEndEnergy
    change (∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, highTerm r a L w) = ∑ w ∈ S, highTerm r a L w
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_
    by_contra hnz
    obtain ⟨p, q, hb, hlen⟩ := highTerm_support hnz
    have hu_nz : rootedTerm r a L (dropPath w) ≠ 0 := by
      intro hz
      have hfac := highTerm_of_hasBlock (a := a) hb hlen
      rw [hz, mul_zero] at hfac
      exact hnz hfac
    have hu_mem : dropPath w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_nz⟩
    let k₀ : Fin (L + 1) := ⟨q - p - 1, by have := hb.hpq; omega⟩
    have hlift : liftPath (dropPath w) k₀ = w :=
      liftPath_dropPath (L := L) hb hlen
    exact hw (Finset.mem_image.mpr
      ⟨(dropPath w, k₀),
        Finset.mem_product.mpr ⟨hu_mem, Finset.mem_univ _⟩, hlift⟩)
  have hinj :
      Set.InjOn (fun x : OMA.S_arxiv_2609_27836.Path (r + 2) n × Fin (L + 1) => liftPath x.1 x.2)
        ((U ×ˢ (Finset.univ : Finset (Fin (L + 1))) : Finset _) : Set _) := by
    rintro ⟨u₁, k₁⟩ hx₁ ⟨u₂, k₂⟩ hx₂ heq
    change liftPath u₁ k₁ = liftPath u₂ k₂ at heq
    have hu₁ : rootedTerm r a L u₁ ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx₁)).1).2
    have hu₂ : rootedTerm r a L u₂ ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx₂)).1).2
    obtain ⟨hb₁, hd₁⟩ := liftPath_hasBlock hn hu₁ k₁
    obtain ⟨hb₂, hd₂⟩ := liftPath_hasBlock hn hu₂ k₂
    have hu_eq : u₁ = u₂ := by
      rw [← hd₁, ← hd₂, heq]
    have hc₁ := leftCounts_one_of_hasBlock hb₁
    have hc₂ := leftCounts_one_of_hasBlock hb₂
    obtain ⟨hqL₁, _, _⟩ := rootedTerm_support hn hu₁
    obtain ⟨hqL₂, _, _⟩ := rootedTerm_support hn hu₂
    have hk_val : k₁.val = k₂.val := by
      have hcnt : leftCounts (liftPath u₁ k₁) 1 = leftCounts (liftPath u₂ k₂) 1 := by
        rw [heq]
      rw [hc₁, hc₂] at hcnt
      omega
    exact Prod.ext hu_eq (Fin.ext hk_val)
  have hprod :
      (∑ w ∈ S, highTerm r a L w) =
        ∑ u ∈ U, ∑ k : Fin (L + 1), highTerm r a L (liftPath u k) := by
    rw [Finset.sum_image hinj, Finset.sum_product]
  have hinner (u : OMA.S_arxiv_2609_27836.Path (r + 2) n) (hu : u ∈ U) :
      (∑ k : Fin (L + 1), highTerm r a L (liftPath u k)) =
        a * oneBlock (1 - a) (shallow a (upperBound r)) L * rootedTerm r a L u := by
    have hu_nz : rootedTerm r a L u ≠ 0 := (Finset.mem_filter.mp hu).2
    obtain ⟨hqL, _, _⟩ := rootedTerm_support hn hu_nz
    have hterm (k : Fin (L + 1)) :
        highTerm r a L (liftPath u k) =
          (a * (1 - a) ^ k.val * (shallow a (upperBound r) ^ 2) ^ (k.val + 1)) *
            rootedTerm r a L u := by
      obtain ⟨hb, hd⟩ := liftPath_hasBlock hn hu_nz k
      have hlen : qOf u - (qOf u - (k.val + 1)) ≤ L + 1 := by omega
      have hfac := highTerm_of_hasBlock (a := a) hb hlen
      rw [hd, show qOf u - (qOf u - (k.val + 1)) = k.val + 1 by omega,
        show k.val + 1 - 1 = k.val by omega] at hfac
      exact hfac
    simp_rw [hterm, ← Finset.sum_mul, geom_eval]
  rw [hsub, hprod, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hU : (∑ u ∈ U, rootedTerm r a L u) = rootedEnergy r a L n := by
    unfold U rootedEnergy
    exact Finset.sum_filter_ne_zero _
  rw [hU]

end OMA.P_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1_H2.target
