import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R3

open SimpleGraph

namespace OMA.P_aist_loebl_komlos_sos_conjecture_R3_H1

section TreeCenter

private lemma length_eq_dist_of_isPath {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have huniq : p = q.toPath := (hT.existsUnique_path u v).unique hp q.toPath.2
  have hle : (q.toPath : T.Walk u v).length ≤ q.length := by
    change q.bypass.length ≤ q.length
    simpa using q.darts_bypass_sublist_darts.length_le
  exact le_antisymm (by rw [huniq, ← hq]; exact hle) (T.dist_le p)

private lemma not_mem_support_of_first_ne {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u z w : V} (p : T.Walk r z) (hp : p.IsPath) (hru : p.getVert 1 = u)
    (hrz : r ≠ z) {x : V} (hrx : T.Adj r x) (q' : T.Walk x w) (hq : (Walk.cons hrx q').IsPath)
    (hxu : x ≠ u) : z ∉ (Walk.cons hrx q').support := by
  intro hz
  have hz' : z ∈ q'.support := by
    rcases List.mem_cons.mp hz with hzr | hz'
    · exact (hrz hzr.symm).elim
    · exact hz'
  have ht_path : ((Walk.cons hrx q').takeUntil z hz).IsPath := hq.takeUntil hz
  have huniq : (Walk.cons hrx q').takeUntil z hz = p :=
    (hT.existsUnique_path r z).unique ht_path hp
  have hcons := Walk.takeUntil_cons hz' hrz hrx
  have hv1 := congrArg (fun t => t.getVert 1) (hcons.symm.trans huniq)
  rw [hru] at hv1
  exact hxu (by simpa using hv1)

private lemma exists_center_of_diam_le_four {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (hT : T.IsTree) (hdiam : T.diam ≤ 4) : ∃ r : Fin (k + 1), ∀ v, T.dist r v ≤ 2 := by
  have hediam : T.ediam ≠ ⊤ := (T.connected_iff_ediam_ne_top).1 hT.connected
  have hle_diam : ∀ u v, T.dist u v ≤ T.diam := fun u v => T.dist_le_diam hediam
  by_cases h2 : T.diam ≤ 2
  · exact ⟨0, fun v => (hle_diam 0 v).trans h2⟩
  obtain ⟨a, b, hab_ed⟩ := T.exists_edist_eq_ediam_of_finite
  have hab : T.dist a b = T.diam := congrArg ENat.toNat hab_ed
  obtain ⟨p, _⟩ := hT.connected.exists_walk_length_eq_dist a b
  rcases p.toPath with ⟨P, hP⟩
  have hlen : P.length = T.diam := by
    rw [length_eq_dist_of_isPath hT P hP, hab]
  have h34 : T.diam = 3 ∨ T.diam = 4 := by omega
  rcases h34 with h3 | h4
  · rw [h3] at hlen
    rcases P with _ | ⟨h01, p1⟩
    · simp at hlen
    rcases p1 with _ | ⟨h12, p2⟩
    · simp at hlen
    rcases p2 with _ | ⟨h23, p3⟩
    · simp at hlen
    cases p3 with
    | cons _ _ => simp at hlen
    | nil =>
      rename_i v1 v2
      refine ⟨v1, fun w => ?_⟩
      by_contra hw
      have hw3 : 3 ≤ T.dist v1 w := by omega
      obtain ⟨q, _⟩ := hT.connected.exists_walk_length_eq_dist v1 w
      rcases q.toPath with ⟨Q, hQ⟩
      have hQ_len : Q.length = T.dist v1 w := length_eq_dist_of_isPath hT Q hQ
      rcases Q with _ | ⟨hrx, q'⟩
      · simp only [dist_self] at hw3
        omega
      rename_i x
      have hnodup := hP.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnodup
      have h10 : v1 ≠ a := h01.symm.ne
      have h02 : a ≠ v2 := hnodup.1.2.1
      have h12_ne : v1 ≠ v2 := h12.ne
      have h1b_ne : v1 ≠ b := hnodup.2.1.2
      have h2b_ne : v2 ≠ b := h23.ne
      by_cases hx0 : x = a
      · have hx2 : x ≠ v2 := hx0 ▸ h02
        have hv2_not : v2 ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h12 Walk.nil)
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [h12_ne])) rfl h12_ne hrx q' hQ hx2
        have hp13 : (Walk.cons h12 (Walk.cons h23 Walk.nil)).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2b_ne])) ?_
          simp [h12_ne, h1b_ne]
        have hb_not : b ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h12 (Walk.cons h23 Walk.nil))
            hp13 rfl h1b_ne hrx q' hQ hx2
        have hpath5 : (Walk.cons h23.symm (Walk.cons h12.symm (Walk.cons hrx q'))).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons hQ hv2_not) ?_
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨h2b_ne.symm, hb_not⟩
        have hlen5 := length_eq_dist_of_isPath hT _ hpath5
        have hdle := hle_diam b w
        simp only [Walk.length_cons] at hlen5 hQ_len
        omega
      · have ha_not : a ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h01.symm Walk.nil)
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [h10])) rfl h10 hrx q' hQ hx0
        have hpath4 : (Walk.cons h01 (Walk.cons hrx q')).IsPath := Walk.IsPath.cons hQ ha_not
        have hlen4 := length_eq_dist_of_isPath hT _ hpath4
        have hdle := hle_diam a w
        simp only [Walk.length_cons] at hlen4 hQ_len
        omega
  · rw [h4] at hlen
    rcases P with _ | ⟨h01, p1⟩
    · simp at hlen
    rcases p1 with _ | ⟨h12, p2⟩
    · simp at hlen
    rcases p2 with _ | ⟨h23, p3⟩
    · simp at hlen
    rcases p3 with _ | ⟨h34, p4⟩
    · simp at hlen
    cases p4 with
    | cons _ _ => simp at hlen
    | nil =>
      rename_i v1 v2 v3
      refine ⟨v2, fun w => ?_⟩
      by_contra hw
      have hw3 : 3 ≤ T.dist v2 w := by omega
      obtain ⟨q, _⟩ := hT.connected.exists_walk_length_eq_dist v2 w
      rcases q.toPath with ⟨Q, hQ⟩
      have hQ_len : Q.length = T.dist v2 w := length_eq_dist_of_isPath hT Q hQ
      rcases Q with _ | ⟨hrx, q'⟩
      · simp only [dist_self] at hw3
        omega
      rename_i x
      have hnodup := hP.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnodup
      have ha1_ne : a ≠ v1 := h01.ne
      have h12_ne : v1 ≠ v2 := h12.ne
      have h13_ne : v1 ≠ v3 := hnodup.2.1.2.1
      have h2a_ne : v2 ≠ a := Ne.symm hnodup.1.2.1
      have h23_ne : v2 ≠ v3 := h23.ne
      have h2b_ne : v2 ≠ b := hnodup.2.2.1.2
      have h3b_ne : v3 ≠ b := h34.ne
      by_cases hx1 : x = v1
      · have hx3 : x ≠ v3 := hx1 ▸ h13_ne
        have hv3_not : v3 ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h23 Walk.nil)
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [h23_ne])) rfl h23_ne hrx q' hQ hx3
        have hp2b : (Walk.cons h23 (Walk.cons h34 Walk.nil)).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h3b_ne])) ?_
          simp [h23_ne, h2b_ne]
        have hb_not : b ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h23 (Walk.cons h34 Walk.nil))
            hp2b rfl h2b_ne hrx q' hQ hx3
        have hpath5 : (Walk.cons h34.symm (Walk.cons h23.symm (Walk.cons hrx q'))).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons hQ hv3_not) ?_
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨h3b_ne.symm, hb_not⟩
        have hlen5 := length_eq_dist_of_isPath hT _ hpath5
        have hdle := hle_diam b w
        simp only [Walk.length_cons] at hlen5 hQ_len
        omega
      · have hv1_not : v1 ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h12.symm Walk.nil)
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [h12_ne.symm]))
            rfl h12_ne.symm hrx q' hQ hx1
        have hp2a : (Walk.cons h12.symm (Walk.cons h01.symm Walk.nil)).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [ha1_ne.symm])) ?_
          simp [h12_ne.symm, h2a_ne]
        have ha_not : a ∉ (Walk.cons hrx q').support :=
          not_mem_support_of_first_ne hT (Walk.cons h12.symm (Walk.cons h01.symm Walk.nil))
            hp2a rfl h2a_ne hrx q' hQ hx1
        have hpath5 : (Walk.cons h01 (Walk.cons h12 (Walk.cons hrx q'))).IsPath := by
          refine Walk.IsPath.cons (Walk.IsPath.cons hQ hv1_not) ?_
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨ha1_ne, ha_not⟩
        have hlen5 := length_eq_dist_of_isPath hT _ hpath5
        have hdle := hle_diam a w
        simp only [Walk.length_cons] at hlen5 hQ_len
        omega

end TreeCenter

section HostGraph

private lemma exists_good_root {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (m ℓ : ℕ) (hmk : 2 * m + ℓ ≤ k) :
    ∃ x : Fin n,
      m ≤ (G.neighborFinset x ∩ Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card ∧
      m + ℓ ≤ G.degree x := by
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  change n ≤ 2 * L.card at hL
  let S : Finset (Fin n) := Finset.univ \ L
  by_cases hgood : ∃ x ∈ L, m ≤ (G.neighborFinset x ∩ L).card
  · obtain ⟨x, hxL, hxm⟩ := hgood
    have hxk : k ≤ G.degree x := (Finset.mem_filter.mp hxL).2
    exact ⟨x, hxm, by omega⟩
  push Not at hgood
  have hL_pos : 0 < L.card := by omega
  have hm_pos : 1 ≤ m := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hL_pos
    have := hgood x0 hx0
    omega
  have hpart (x : Fin n) :
      G.degree x = (G.neighborFinset x ∩ L).card + (G.neighborFinset x ∩ S).card := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, S, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    · refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
      simp only [Finset.mem_inter, S, Finset.mem_sdiff] at hy1 hy2
      exact hy2.2.2 hy1.2
  have hL_deg_S : ∀ x ∈ L, k + 1 - m ≤ (G.neighborFinset x ∩ S).card := by
    intro x hxL
    have hxk : k ≤ G.degree x := (Finset.mem_filter.mp hxL).2
    have hxm : (G.neighborFinset x ∩ L).card < m := hgood x hxL
    have := hpart x
    omega
  have hsum_L : L.card * (k + 1 - m) ≤ ∑ x ∈ L, (G.neighborFinset x ∩ S).card := by
    calc L.card * (k + 1 - m) = ∑ _x ∈ L, (k + 1 - m) := by simp
      _ ≤ ∑ x ∈ L, (G.neighborFinset x ∩ S).card := Finset.sum_le_sum hL_deg_S
  have hdouble :
      ∑ x ∈ L, (G.neighborFinset x ∩ S).card = ∑ y ∈ S, (G.neighborFinset y ∩ L).card := by
    have h1 : ∀ x : Fin n, (G.neighborFinset x ∩ S).card =
        ∑ y ∈ S, if G.Adj x y then 1 else 0 := fun x => by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [G.mem_neighborFinset]
    have h2 : ∀ y : Fin n, (G.neighborFinset y ∩ L).card =
        ∑ x ∈ L, if G.Adj y x then 1 else 0 := fun y => by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [G.mem_neighborFinset]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have hS_le_L : S.card ≤ L.card := by
    have hLS : L.card + S.card = n := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_S : L.card * (k + 1 - m) ≤ ∑ y ∈ S, (G.neighborFinset y ∩ L).card :=
    hdouble ▸ hsum_L
  have hexS : ∃ y ∈ S, k + 1 - m ≤ (G.neighborFinset y ∩ L).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ y ∈ S, (G.neighborFinset y ∩ L).card ≤ S.card * (k - m) := by
      calc ∑ y ∈ S, (G.neighborFinset y ∩ L).card
          ≤ ∑ _y ∈ S, (k - m) := Finset.sum_le_sum fun y hy => Nat.le_of_lt_succ (by
              have := hno y hy; omega)
        _ = S.card * (k - m) := by simp
    have h1 : k - m < k + 1 - m := by omega
    have h2 : S.card * (k - m) ≤ L.card * (k - m) := Nat.mul_le_mul_right _ hS_le_L
    have h3 : L.card * (k - m) < L.card * (k + 1 - m) := Nat.mul_lt_mul_of_pos_left h1 hL_pos
    omega
  obtain ⟨y, _, hy⟩ := hexS
  have hy_deg : (G.neighborFinset y ∩ L).card ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  refine ⟨y, ?_, ?_⟩
  · exact le_trans (by omega) hy
  · exact le_trans (by omega) hy_deg

end HostGraph

section Embedding

private lemma extend_leaves {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (hL_deg : ∀ v ∈ L, k ≤ G.degree v)
    (r : Fin (k + 1)) (B W F : Finset (Fin (k + 1)))
    (hr_not_BW : r ∉ B ∪ W) (hr_not_F : r ∉ F)
    (hBW_disj : Disjoint B W) (hBWF_disj : Disjoint (B ∪ W) F)
    (parent : Fin (k + 1) → Fin (k + 1))
    (hparent : ∀ w ∈ F, parent w ∈ B ∧ parent w ≠ w)
    (x : Fin n) (SB SW : Finset (Fin n))
    (hSB_sub : SB ⊆ G.neighborFinset x ∩ L)
    (hSW_sub : SW ⊆ G.neighborFinset x \ SB)
    (eB : B ≃ SB) (eW : W ≃ SW)
    (s : Finset (Fin (k + 1))) (hsF : s ⊆ F) :
    ∃ f : Fin (k + 1) → Fin n,
      f r = x ∧
      (∀ (u : Fin (k + 1)) (hu : u ∈ B), f u = (eB ⟨u, hu⟩).1) ∧
      (∀ (w : Fin (k + 1)) (hw : w ∈ W), f w = (eW ⟨w, hw⟩).1) ∧
      Set.InjOn f ↑(insert r (B ∪ W ∪ s)) ∧
      ∀ w ∈ s, G.Adj (f (parent w)) (f w) := by
  induction s using Finset.induction_on with
  | empty =>
    let f0 : Fin (k + 1) → Fin n := fun v =>
      if hvB : v ∈ B then (eB ⟨v, hvB⟩).1
      else if hvW : v ∈ W then (eW ⟨v, hvW⟩).1
      else x
    have hrB : r ∉ B := fun h => hr_not_BW (Finset.mem_union_left W h)
    have hrW : r ∉ W := fun h => hr_not_BW (Finset.mem_union_right B h)
    refine ⟨f0, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f0, hrB, hrW]
    · intro u hu; simp [f0, hu]
    · intro w hw
      have hwB : w ∉ B := Finset.disjoint_right.mp hBW_disj hw
      simp [f0, hwB, hw]
    · intro a ha b hb hab
      simp only [Finset.union_empty, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_union] at ha hb
      have hSB_nx : ∀ z ∈ SB, G.Adj x z := fun z hz =>
        (G.mem_neighborFinset x z).mp (hSB_sub.trans Finset.inter_subset_left <| hz)
      have hSW_nx : ∀ z ∈ SW, G.Adj x z ∧ z ∉ SB := fun z hz => by
        have hz' := Finset.mem_sdiff.mp (hSW_sub hz)
        exact ⟨(G.mem_neighborFinset x z).mp hz'.1, hz'.2⟩
      have hx_nSB : x ∉ SB := fun hxSB => G.ne_of_adj (hSB_nx x hxSB) rfl
      have hx_nSW : x ∉ SW := fun hxSW => G.ne_of_adj (hSW_nx x hxSW).1 rfl
      rcases ha with rfl | haB | haW <;> rcases hb with rfl | hbB | hbW
      · rfl
      · have hf0a : f0 a = x := by simp [f0, hrB, hrW]
        have hf0b : f0 b ∈ SB := by simp [f0, hbB]
        rw [← hab, hf0a] at hf0b
        exact (hx_nSB hf0b).elim
      · have hf0a : f0 a = x := by simp [f0, hrB, hrW]
        have hf0b : f0 b ∈ SW := by
          have hbB' : b ∉ B := Finset.disjoint_right.mp hBW_disj hbW
          simp [f0, hbB', hbW]
        rw [← hab, hf0a] at hf0b
        exact (hx_nSW hf0b).elim
      · have hf0b : f0 b = x := by simp [f0, hrB, hrW]
        have hf0a : f0 a ∈ SB := by simp [f0, haB]
        rw [hab, hf0b] at hf0a
        exact (hx_nSB hf0a).elim
      · have hsub : (⟨a, haB⟩ : B) = ⟨b, hbB⟩ := eB.injective (Subtype.ext (by
          simpa [f0, haB, hbB] using hab))
        exact congrArg Subtype.val hsub
      · have hf0a : f0 a ∈ SB := by simp [f0, haB]
        have hf0b : f0 b ∈ SW := by
          have hbB' : b ∉ B := Finset.disjoint_right.mp hBW_disj hbW
          simp [f0, hbB', hbW]
        exact ((hSW_nx (f0 b) hf0b).2 (hab ▸ hf0a)).elim
      · have hf0b : f0 b = x := by simp [f0, hrB, hrW]
        have hf0a : f0 a ∈ SW := by
          have haB' : a ∉ B := Finset.disjoint_right.mp hBW_disj haW
          simp [f0, haB', haW]
        rw [hab, hf0b] at hf0a
        exact (hx_nSW hf0a).elim
      · have hf0b : f0 b ∈ SB := by simp [f0, hbB]
        have hf0a : f0 a ∈ SW := by
          have haB' : a ∉ B := Finset.disjoint_right.mp hBW_disj haW
          simp [f0, haB', haW]
        exact ((hSW_nx (f0 a) hf0a).2 (hab.symm ▸ hf0b)).elim
      · have haB' : a ∉ B := Finset.disjoint_right.mp hBW_disj haW
        have hbB' : b ∉ B := Finset.disjoint_right.mp hBW_disj hbW
        have hsub : (⟨a, haW⟩ : W) = ⟨b, hbW⟩ := eW.injective (Subtype.ext (by
          simpa [f0, haB', hbB', haW, hbW] using hab))
        exact congrArg Subtype.val hsub
    · intro w hw; simp at hw
  | @insert w0 s hw0_ns ih =>
    have hw0F : w0 ∈ F := hsF (Finset.mem_insert_self w0 s)
    have hsF' : s ⊆ F := fun z hz => hsF (Finset.mem_insert_of_mem hz)
    obtain ⟨f, hfr, hfB, hfW, hf_inj, hf_adj⟩ := ih hsF'
    let Dom : Finset (Fin (k + 1)) := insert r (B ∪ W ∪ s)
    have hw0_not_Dom : w0 ∉ Dom := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact hr_not_F hw0F
      · rcases Finset.mem_union.mp hmem with hBW | hs
        · exact Finset.disjoint_right.mp hBWF_disj hw0F hBW
        · exact hw0_ns hs
    have hDom_card : Dom.card ≤ k := by
      have hlt : Dom.card < (Finset.univ : Finset (Fin (k + 1))).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => hw0_not_Dom (h ▸ Finset.mem_univ w0)⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    let U : Finset (Fin n) := Dom.image f
    have hU_card : U.card ≤ k := Finset.card_image_le.trans hDom_card
    let u0 : Fin (k + 1) := parent w0
    have hu0B : u0 ∈ B := (hparent w0 hw0F).1
    have hu0_Dom : u0 ∈ Dom := Finset.mem_insert_of_mem (Finset.mem_union_left s
      (Finset.mem_union_left W hu0B))
    have hfu0_U : f u0 ∈ U := Finset.mem_image_of_mem f hu0_Dom
    have hfu0_L : f u0 ∈ L := by
      rw [hfB u0 hu0B]
      exact (hSB_sub.trans Finset.inter_subset_right) (eB ⟨u0, hu0B⟩).2
    have hfu0_deg : k ≤ (G.neighborFinset (f u0)).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hL_deg (f u0) hfu0_L
    have hfu0_not_nb : f u0 ∉ G.neighborFinset (f u0) := by
      simp [G.mem_neighborFinset]
    have h_inter_le : (G.neighborFinset (f u0) ∩ U).card ≤ k - 1 := by
      have hsub : G.neighborFinset (f u0) ∩ U ⊆ U.erase (f u0) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hz_nb, hz_U⟩
        refine Finset.mem_erase.mpr ⟨?_, hz_U⟩
        intro hzeq
        exact hfu0_not_nb (hzeq ▸ hz_nb)
      have h1 : (U.erase (f u0)).card = U.card - 1 := Finset.card_erase_of_mem hfu0_U
      have h2 : (G.neighborFinset (f u0) ∩ U).card ≤ (U.erase (f u0)).card :=
        Finset.card_le_card hsub
      omega
    have hk_pos : 1 ≤ k := by
      have hru0 : r ≠ u0 := fun h => hr_not_BW (Finset.mem_union_left W (h ▸ hu0B))
      have hdom_pos : 1 ≤ Dom.card := Finset.card_pos.mpr ⟨r, Finset.mem_insert_self r _⟩
      have hdom_two : 2 ≤ Dom.card :=
        Finset.one_lt_card.mpr ⟨r, Finset.mem_insert_self r _, u0, hu0_Dom, hru0⟩
      omega
    have h_diff_pos : 0 < (G.neighborFinset (f u0) \ U).card := by
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset (f u0)) U
      omega
    obtain ⟨z, hz_diff⟩ := Finset.card_pos.mp h_diff_pos
    obtain ⟨hz_nb, hz_nU⟩ := Finset.mem_sdiff.mp hz_diff
    let f' : Fin (k + 1) → Fin n := Function.update f w0 z
    have hr_ne_w0 : r ≠ w0 := fun h => hr_not_F (h ▸ hw0F)
    have hB_ne_w0 : ∀ u ∈ B, u ≠ w0 := fun u hu h =>
      Finset.disjoint_right.mp hBWF_disj hw0F (Finset.mem_union_left W (h ▸ hu))
    have hW_ne_w0 : ∀ w ∈ W, w ≠ w0 := fun w hw h =>
      Finset.disjoint_right.mp hBWF_disj hw0F (Finset.mem_union_right B (h ▸ hw))
    have hs_ne_w0 : ∀ w ∈ s, w ≠ w0 := fun w hw h => hw0_ns (h ▸ hw)
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · simp [f', Function.update_of_ne hr_ne_w0, hfr]
    · intro u hu; simp [f', Function.update_of_ne (hB_ne_w0 u hu), hfB u hu]
    · intro w hw; simp [f', Function.update_of_ne (hW_ne_w0 w hw), hfW w hw]
    · have hDom' : insert r (B ∪ W ∪ insert w0 s) = insert w0 Dom := by
        ext v; simp only [Dom, Finset.mem_insert, Finset.mem_union]; tauto
      rw [hDom']
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with haw0 | haDom <;> rcases hb with hbw0 | hbDom
      · exact haw0.trans hbw0.symm
      · subst haw0
        have hfa : f' a = z := by simp [f']
        have hb_ne : b ≠ a := fun h => hw0_not_Dom (h ▸ hbDom)
        have hfb : f' b = f b := Function.update_of_ne hb_ne z f
        rw [hfa, hfb] at hab
        exact (hz_nU (hab ▸ Finset.mem_image_of_mem f hbDom)).elim
      · subst hbw0
        have hfb : f' b = z := by simp [f']
        have ha_ne : a ≠ b := fun h => hw0_not_Dom (h ▸ haDom)
        have hfa : f' a = f a := Function.update_of_ne ha_ne z f
        rw [hfa, hfb] at hab
        exact (hz_nU (hab.symm ▸ Finset.mem_image_of_mem f haDom)).elim
      · have ha_ne : a ≠ w0 := fun h => hw0_not_Dom (h ▸ haDom)
        have hb_ne : b ≠ w0 := fun h => hw0_not_Dom (h ▸ hbDom)
        have hfa : f' a = f a := Function.update_of_ne ha_ne z f
        have hfb : f' b = f b := Function.update_of_ne hb_ne z f
        rw [hfa, hfb] at hab
        exact hf_inj haDom hbDom hab
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · have hpw : parent w ≠ w := (hparent w hw0F).2
        have hfw : f' w = z := by simp [f']
        have hfpw : f' (parent w) = f (parent w) := Function.update_of_ne hpw _ _
        rw [hfw, hfpw]
        exact (G.mem_neighborFinset (f u0) z).mp hz_nb
      · have hwF : w ∈ F := hsF' hws
        have hpw_ne : parent w ≠ w0 := hB_ne_w0 _ (hparent w hwF).1
        have hw_ne : w ≠ w0 := hs_ne_w0 w hws
        simp only [f', Function.update_of_ne hpw_ne, Function.update_of_ne hw_ne]
        exact hf_adj w hws

private lemma depth2_parent_exists {k : ℕ}
    (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin (k + 1)) :
    ∀ w ∈ (Finset.univ.filter fun w => T.dist r w = 2),
      ∃! u : Fin (k + 1),
        u ∈ ((T.neighborFinset r).filter fun u =>
          ∃ w ∈ (Finset.univ.filter fun w => T.dist r w = 2), T.Adj u w) ∧
        T.Adj u w := by
  let F := Finset.univ.filter fun w => T.dist r w = 2
  let B := (T.neighborFinset r).filter fun u => ∃ w ∈ F, T.Adj u w
  intro w hwF
  have hw2 : T.dist r w = 2 := (Finset.mem_filter.mp hwF).2
  obtain ⟨p, _⟩ := hT.connected.exists_walk_length_eq_dist r w
  rcases p.toPath with ⟨P, hP⟩
  have hP_len : P.length = 2 := by
    rw [length_eq_dist_of_isPath hT P hP, hw2]
  rcases P with _ | ⟨hru, p1⟩
  · simp at hP_len
  rcases p1 with _ | ⟨huw, p2⟩
  · simp at hP_len
  cases p2 with
  | cons _ _ => simp at hP_len
  | nil =>
    rename_i u0
    have hu0C : u0 ∈ T.neighborFinset r := (T.mem_neighborFinset r u0).mpr hru
    have hu0B : u0 ∈ B := Finset.mem_filter.mpr ⟨hu0C, w, hwF, huw⟩
    refine ⟨u0, ⟨hu0B, huw⟩, ?_⟩
    intro u1 ⟨hu1B, hu1w⟩
    have hu1C : u1 ∈ T.neighborFinset r := (Finset.mem_filter.mp hu1B).1
    have hru1 : T.Adj r u1 := (T.mem_neighborFinset r u1).mp hu1C
    have hrw_ne : r ≠ w := fun h => by subst h; simp at hw2
    have hp_alt : (Walk.cons hru1 (Walk.cons hu1w Walk.nil)).IsPath := by
      refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
      · simp [hu1w.ne]
      · simp [hru1.ne, hrw_ne]
    have huniq := (hT.existsUnique_path r w).unique hp_alt hP
    have hv1 := congrArg (fun t => t.getVert 1) huniq
    simpa using hv1

private lemma dist_root_le_two_embed {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin (k + 1)) (hr : ∀ v, T.dist r v ≤ 2) :
    Nonempty (T.Copy G) := by
  let C : Finset (Fin (k + 1)) := T.neighborFinset r
  let F : Finset (Fin (k + 1)) := Finset.univ.filter fun w => T.dist r w = 2
  let B : Finset (Fin (k + 1)) := C.filter fun u => ∃ w ∈ F, T.Adj u w
  let W : Finset (Fin (k + 1)) := C \ B
  have hF_parent_exists := depth2_parent_exists T hT r
  let parent : Fin (k + 1) → Fin (k + 1) := fun w =>
    if hw : w ∈ F then (hF_parent_exists w hw).exists.choose else r
  have hparent_mem : ∀ w ∈ F, parent w ∈ B ∧ T.Adj (parent w) w := fun w hw => by
    simp only [parent, dif_pos hw]
    exact (hF_parent_exists w hw).exists.choose_spec
  have hparent_full : ∀ w ∈ F, parent w ∈ B ∧ parent w ≠ w := fun w hw =>
    ⟨(hparent_mem w hw).1, (hparent_mem w hw).2.ne⟩
  have hF_adj_parent : ∀ w ∈ F, ∀ u, T.Adj u w → u = parent w := by
    intro w hw u huw
    have huC : u ∈ C := by
      have hstep := hT.dist_eq_dist_add_one_of_adj r huw
      have hw2 : T.dist r w = 2 := (Finset.mem_filter.mp hw).2
      have hru : T.dist r u ≤ 2 := hr u
      have hu1 : T.dist r u = 1 := by omega
      exact (T.mem_neighborFinset r u).mpr (T.dist_eq_one_iff_adj.mp hu1)
    have huB : u ∈ B := Finset.mem_filter.mpr ⟨huC, w, hw, huw⟩
    exact (hF_parent_exists w hw).unique ⟨huB, huw⟩ (hparent_mem w hw)
  have hmem_dist : ∀ v, v = r ∨ v ∈ B ∨ v ∈ W ∨ v ∈ F := by
    intro v
    have hv := hr v
    by_cases h0 : T.dist r v = 0
    · left; exact (hT.connected.dist_eq_zero_iff).mp h0 |>.symm
    · by_cases h1 : T.dist r v = 1
      · have hvC : v ∈ C := (T.mem_neighborFinset r v).mpr (T.dist_eq_one_iff_adj.mp h1)
        by_cases hvB : v ∈ B
        · right; left; exact hvB
        · right; right; left; exact Finset.mem_sdiff.mpr ⟨hvC, hvB⟩
      · have h2 : T.dist r v = 2 := by omega
        right; right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩
  have hdist_r : ∀ v ∈ B ∪ W, T.dist r v = 1 := by
    intro v hv
    have hvC : v ∈ C := by
      rcases Finset.mem_union.mp hv with hvB | hvW
      · exact (Finset.mem_filter.mp hvB).1
      · exact (Finset.mem_sdiff.mp hvW).1
    exact T.dist_eq_one_iff_adj.mpr ((T.mem_neighborFinset r v).mp hvC)
  have hr_not_BW : r ∉ B ∪ W := fun h => by
    have := hdist_r r h; simp at this
  have hr_not_F : r ∉ F := fun h => by
    have := (Finset.mem_filter.mp h).2; simp at this
  have hBW_disj : Disjoint B W := disjoint_sdiff_self_right
  have hBWF_disj : Disjoint (B ∪ W) F := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    have := hdist_r v hv1
    have := (Finset.mem_filter.mp hv2).2
    omega
  have huniv : insert r (B ∪ W ∪ F) = Finset.univ := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hmem_dist v with rfl | hvB | hvW | hvF
    · left; rfl
    · right; left; left; exact hvB
    · right; left; right; exact hvW
    · right; right; exact hvF
  have hcard_sum : B.card + W.card + F.card = k := by
    have h1 : (insert r (B ∪ W ∪ F)).card = 1 + (B ∪ W ∪ F).card := by
      rw [Finset.card_insert_of_notMem]
      · omega
      · intro h
        rcases Finset.mem_union.mp h with hBW | hF
        · exact hr_not_BW hBW
        · exact hr_not_F hF
    have h2 : (B ∪ W ∪ F).card = B.card + W.card + F.card := by
      rw [Finset.card_union_of_disjoint hBWF_disj, Finset.card_union_of_disjoint hBW_disj]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hB_le_F : B.card ≤ F.card := by
    have hsub : B ⊆ F.image parent := by
      intro u huB
      obtain ⟨_, w, hwF, huw⟩ := Finset.mem_filter.mp huB
      exact Finset.mem_image.mpr ⟨w, hwF, (hF_adj_parent w hwF u huw).symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2BW : 2 * B.card + W.card ≤ k := by omega
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hL_deg : ∀ v ∈ L, k ≤ G.degree v := fun _ hv => (Finset.mem_filter.mp hv).2
  obtain ⟨x, hxL_deg, hx_deg⟩ := exists_good_root hn G hL B.card W.card h2BW
  obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hxL_deg
  have hSW_avail : W.card ≤ (G.neighborFinset x \ SB).card := by
    have hSB_nx : SB ⊆ G.neighborFinset x := hSB_sub.trans Finset.inter_subset_left
    rw [Finset.card_sdiff_of_subset hSB_nx, G.card_neighborFinset_eq_degree, hSB_card]
    omega
  obtain ⟨SW, hSW_sub, hSW_card⟩ := Finset.exists_subset_card_eq hSW_avail
  let eB : B ≃ SB := Fintype.equivOfCardEq (by simp [hSB_card])
  let eW : W ≃ SW := Fintype.equivOfCardEq (by simp [hSW_card])
  obtain ⟨f, hfr, hfB, hfW, hf_inj, hf_adj⟩ :=
    extend_leaves G L hL_deg r B W F hr_not_BW hr_not_F hBW_disj hBWF_disj parent hparent_full
      x SB SW hSB_sub hSW_sub eB eW F Finset.Subset.rfl
  rw [huniv] at hf_inj
  refine ⟨⟨⟨f, ?_⟩, fun a b hab => hf_inj (by simp) (by simp) hab⟩⟩
  intro a b hab
  have hSB_nx : ∀ u (hu : u ∈ B), G.Adj x (f u) := fun u hu => by
    rw [hfB u hu]
    exact (G.mem_neighborFinset x _).mp (hSB_sub.trans Finset.inter_subset_left <| (eB ⟨u, hu⟩).2)
  have hSW_nx : ∀ w (hw : w ∈ W), G.Adj x (f w) := fun w hw => by
    rw [hfW w hw]
    exact (G.mem_neighborFinset x _).mp (Finset.mem_sdiff.mp (hSW_sub (eW ⟨w, hw⟩).2)).1
  have h_edge_aux : ∀ {u v : Fin (k + 1)}, T.Adj u v → T.dist r u < T.dist r v →
      G.Adj (f u) (f v) := by
    intro u v huv hlt
    have hv := hr v
    have hstep := hT.dist_eq_dist_add_one_of_adj r huv
    have hcase : (T.dist r u = 0 ∧ T.dist r v = 1) ∨ (T.dist r u = 1 ∧ T.dist r v = 2) := by
      omega
    rcases hcase with ⟨hu0, hv1⟩ | ⟨hu1, hv2⟩
    · have hur : u = r := (hT.connected.dist_eq_zero_iff).mp hu0 |>.symm
      subst hur
      rw [hfr]
      have hvC : v ∈ C := (T.mem_neighborFinset u v).mpr huv
      by_cases hvB : v ∈ B
      · exact hSB_nx v hvB
      · exact hSW_nx v (Finset.mem_sdiff.mpr ⟨hvC, hvB⟩)
    · have hvF : v ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩
      have hup : u = parent v := hF_adj_parent v hvF u huv
      subst hup
      exact hf_adj v hvF
  have hne : T.dist r a ≠ T.dist r b := hT.dist_ne_of_adj r hab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_edge_aux hab hlt
  · exact (h_edge_aux hab.symm hgt).symm

end Embedding

private theorem main_aux : OMA.R_aist_loebl_komlos_sos_conjecture_R3.H1 := by
  classical
  intro n k hn G _ hL T hT hdiam
  obtain ⟨r, hr⟩ := exists_center_of_diam_le_four hT hdiam
  exact dist_root_le_two_embed hn G hL T hT r hr

end OMA.P_aist_loebl_komlos_sos_conjecture_R3_H1

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R3.H1 :=
  OMA.P_aist_loebl_komlos_sos_conjecture_R3_H1.main_aux
