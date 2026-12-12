import OMAReductions.R_mo_257045_R1

namespace OMA.P_mo_257045_R1_H1

open SimpleGraph OMA.S_mo_257045

private def petPair : Fin 10 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {2, 4}
  | 3 => {3, 4}
  | 4 => {0, 4}
  | 5 => {1, 4}
  | 6 => {0, 3}
  | 7 => {1, 3}
  | 8 => {0, 2}
  | 9 => {1, 2}

private lemma petPair_card (i : Fin 10) : (petPair i).card = 2 := by
  fin_cases i <;> decide

private def petVert (i : Fin 10) : {s : Finset (Fin 5) // s.card = 2} :=
  ⟨petPair i, petPair_card i⟩

private lemma petVert_injective : Function.Injective petVert := by
  have h : ∀ i j : Fin 10, petPair i = petPair j → i = j := by decide
  intro i j hij
  exact h i j (congrArg Subtype.val hij)

private lemma card_sub2 : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
  decide

private lemma petVert_bijective : Function.Bijective petVert :=
  (Fintype.bijective_iff_injective_and_card petVert).mpr
    ⟨petVert_injective, by rw [Fintype.card_fin, card_sub2]⟩

private noncomputable def petEquiv : Fin 10 ≃ {s : Finset (Fin 5) // s.card = 2} :=
  Equiv.ofBijective petVert petVert_bijective

private def petFin : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun i j => Disjoint (petPair i) (petPair j)

private lemma petFin_adj_iff (i j : Fin 10) :
    petFin.Adj i j ↔ i ≠ j ∧ Disjoint (petPair i) (petPair j) := by
  simp only [petFin, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, h.elim id fun hd => hd.symm⟩,
    fun ⟨hne, h⟩ => ⟨hne, Or.inl h⟩⟩

private instance instDecidableRelPetFin : DecidableRel petFin.Adj :=
  fun i j => decidable_of_iff _ (petFin_adj_iff i j).symm

private lemma petFin_isReg : petFin.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

private noncomputable def petFinIso : petFin ≃g petersen where
  toEquiv := petEquiv
  map_rel_iff' {i j} := by
    simp only [petersen, SimpleGraph.fromRel_adj, petEquiv, Equiv.ofBijective_apply, petVert]
    rw [petFin_adj_iff]
    constructor
    · rintro ⟨hne, h⟩
      have hdis : Disjoint (petPair i) (petPair j) := h.elim id fun hd => hd.symm
      exact ⟨fun hij => hne (by subst hij; rfl), hdis⟩
    · rintro ⟨hne, hdis⟩
      exact ⟨petVert_injective.ne hne, Or.inl hdis⟩

private lemma petFin_no_3_cycle {a b c : Fin 10}
    (hab : petFin.Adj a b) (hbc : petFin.Adj b c) (hca : petFin.Adj c a) : False := by
  have d1 : Disjoint (petPair a) (petPair b) := (petFin_adj_iff a b).mp hab |>.2
  have d2 : Disjoint (petPair b) (petPair c) := (petFin_adj_iff b c).mp hbc |>.2
  have d3 : Disjoint (petPair c) (petPair a) := (petFin_adj_iff c a).mp hca |>.2
  have d123 : Disjoint (petPair a ∪ petPair b) (petPair c) :=
    Finset.disjoint_union_left.mpr ⟨d3.symm, d2⟩
  have hcard : (petPair a ∪ petPair b ∪ petPair c).card = 6 := by
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d1,
      petPair_card a, petPair_card b, petPair_card c]
  have hle : (petPair a ∪ petPair b ∪ petPair c).card ≤ Fintype.card (Fin 5) :=
    Finset.card_le_univ _
  simp only [Fintype.card_fin] at hle
  omega

private lemma petFin_no_4_cycle {a b c d : Fin 10} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : petFin.Adj a b) (hbc : petFin.Adj b c)
    (hcd : petFin.Adj c d) (hda : petFin.Adj d a) : False := by
  have d1 : Disjoint (petPair a) (petPair b) := (petFin_adj_iff a b).mp hab |>.2
  have d2 : Disjoint (petPair b) (petPair c) := (petFin_adj_iff b c).mp hbc |>.2
  have d3 : Disjoint (petPair c) (petPair d) := (petFin_adj_iff c d).mp hcd |>.2
  have d4 : Disjoint (petPair d) (petPair a) := (petFin_adj_iff d a).mp hda |>.2
  have hne_ac : petPair a ≠ petPair c := fun h => hac (petVert_injective (Subtype.ext h))
  have hne_bd : petPair b ≠ petPair d := fun h => hbd (petVert_injective (Subtype.ext h))
  have hc_ac : 3 ≤ (petPair a ∪ petPair c).card := by
    have hlt : petPair a ⊂ petPair a ∪ petPair c := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have hsub : petPair c ⊆ petPair a := heq ▸ Finset.subset_union_right
      exact hne_ac (Finset.eq_of_subset_of_card_le hsub
        (by rw [petPair_card a, petPair_card c])).symm
    have := Finset.card_lt_card hlt
    rw [petPair_card a] at this
    omega
  have hc_bd : 3 ≤ (petPair b ∪ petPair d).card := by
    have hlt : petPair b ⊂ petPair b ∪ petPair d := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have hsub : petPair d ⊆ petPair b := heq ▸ Finset.subset_union_right
      exact hne_bd (Finset.eq_of_subset_of_card_le hsub
        (by rw [petPair_card b, petPair_card d])).symm
    have := Finset.card_lt_card hlt
    rw [petPair_card b] at this
    omega
  have d_ac_bd : Disjoint (petPair a ∪ petPair c) (petPair b ∪ petPair d) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨d1, d4.symm⟩, ⟨d2.symm, d3⟩⟩
  have hle : ((petPair a ∪ petPair c) ∪ (petPair b ∪ petPair d)).card ≤ Fintype.card (Fin 5) :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint d_ac_bd] at hle
  simp only [Fintype.card_fin] at hle
  omega

private lemma petFin_girth : petFin.girth = 5 := by
  let w5 : petFin.Walk 0 0 :=
    Walk.cons (by decide : petFin.Adj 0 1)
      (Walk.cons (by decide : petFin.Adj 1 4)
        (Walk.cons (by decide : petFin.Adj 4 7)
          (Walk.cons (by decide : petFin.Adj 7 2)
            (Walk.cons (by decide : petFin.Adj 2 0) .nil))))
  have hw5 : w5.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [w5]⟩, by simp [w5], by simp [w5]⟩
  have hna : ¬ petFin.IsAcyclic := fun h => h _ hw5
  have hle5 : petFin.girth ≤ 5 := petFin.girth_le_length hw5
  obtain ⟨a, w, hw, hlen⟩ := petFin.exists_girth_eq_length.mpr hna
  have hge5 : 5 ≤ w.length := by
    have h3 : 3 ≤ w.length := hw.three_le_length
    cases w with
    | nil => simp at h3
    | @cons _ b _ h1 w1 =>
      cases w1 with
      | nil => simp at h3
      | @cons _ c _ h2 w2 =>
        cases w2 with
        | nil => simp at h3
        | @cons _ d _ h3' w3 =>
          cases w3 with
          | nil => exact (petFin_no_3_cycle h1 h2 h3').elim
          | @cons _ e _ h4 w4 =>
            cases w4 with
            | nil =>
              have hnodup := hw.support_nodup
              simp only [Walk.support_cons, List.tail_cons, Walk.support_nil, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                not_false_eq_true, and_true] at hnodup
              exact (petFin_no_4_cycle (Ne.symm hnodup.2.1.2) hnodup.1.2.1 h1 h2 h3' h4).elim
            | cons _ _ => simp
  omega

private lemma petFin_isRegGirth : IsRegGirth 3 5 10 petFin :=
  ⟨instDecidableRelPetFin, petFin_isReg, petFin_girth⟩

private lemma petFin_adj_cases (i j : Fin 10) (h : petFin.Adj i j) :
    let u := min i j
    let v := max i j
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
    (u = 1 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
    (u = 2 ∧ v = 7) ∨ (u = 3 ∧ v = 8) ∨ (u = 3 ∧ v = 9) ∨
    (u = 4 ∧ v = 7) ∨ (u = 4 ∧ v = 9) ∨ (u = 5 ∧ v = 6) ∨
    (u = 5 ∧ v = 8) ∨ (u = 6 ∧ v = 9) ∨ (u = 7 ∧ v = 8) := by
  revert i j
  decide

private lemma no_3_cycle {V : Type*} {G : SimpleGraph V} (hgi : G.girth = 5)
    {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z x) : False := by
  let p : G.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [p], ?_⟩
    · simp [p, h1.ne, h1.ne.symm, h2.ne, h3.ne, h3.ne.symm]
    · simp [p, h1.ne.symm, h2.ne, h3.ne]
  have hle := G.girth_le_length hp
  rw [hgi] at hle
  simp [p] at hle

private lemma no_4_cycle {V : Type*} {G : SimpleGraph V} (hgi : G.girth = 5)
    {x y z w : V} (hxz : x ≠ z) (hyw : y ≠ w)
    (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z w) (h4 : G.Adj w x) : False := by
  let p : G.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil)))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [p], ?_⟩
    · simp [p, h1.ne, h1.ne.symm, h2.ne, h3.ne, h4.ne, h4.ne.symm, hxz, hxz.symm, hyw]
    · simp [p, h1.ne.symm, h2.ne, h3.ne, h4.ne, hxz.symm, hyw]
  have hle := G.girth_le_length hp
  rw [hgi] at hle
  simp [p] at hle

private lemma layer2_adj_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hgi : G.girth = 5)
    {r a₁ a₂ a₃ b₁ c₁ b₂ c₂ b₃ c₃ : V}
    (ha1 : G.Adj r a₁) (ha2 : G.Adj r a₂) (ha3 : G.Adj r a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃)
    (hb1r : b₁ ≠ r) (hb1 : G.Adj a₁ b₁) (hc1 : G.Adj a₁ c₁)
    (hb2 : G.Adj a₂ b₂) (hc2 : G.Adj a₂ c₂)
    (hb3 : G.Adj a₃ b₃) (hc3 : G.Adj a₃ c₃) (hbc3 : b₃ ≠ c₃)
    (huniv : ∀ y : V, y = r ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ ∨
      y = b₁ ∨ y = c₁ ∨ y = b₂ ∨ y = c₂ ∨ y = b₃ ∨ y = c₃) :
    G.Adj b₁ b₂ ∨ G.Adj b₁ c₂ := by
  have hr_nb1 : G.Adj b₁ r → False := fun h => no_3_cycle hgi ha1 hb1 h
  have h_nb1_a2 : G.Adj b₁ a₂ → False := fun h =>
    no_4_cycle hgi ha12.symm hb1r.symm ha2.symm ha1 hb1 h
  have h_nb1_a3 : G.Adj b₁ a₃ → False := fun h =>
    no_4_cycle hgi ha13.symm hb1r.symm ha3.symm ha1 hb1 h
  have h_nb1_c1 : G.Adj b₁ c₁ → False := fun h => no_3_cycle hgi hb1 h hc1.symm
  have hsub : (G.neighborFinset b₁).erase a₁ ⊆ ({b₂, c₂, b₃, c₃} : Finset V) := by
    intro y hy
    have hya : y ≠ a₁ := (Finset.mem_erase.mp hy).1
    have hadj : G.Adj b₁ y := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hy).2
    rcases huniv y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hr_nb1 hadj).elim
    · exact (hya rfl).elim
    · exact (h_nb1_a2 hadj).elim
    · exact (h_nb1_a3 hadj).elim
    · exact (hadj.ne rfl).elim
    · exact (h_nb1_c1 hadj).elim
    · simp
    · simp
    · simp
    · simp
  have hcard : ((G.neighborFinset b₁).erase a₁).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hb1.symm),
      G.card_neighborFinset_eq_degree, hreg b₁]
  by_contra hnone
  push Not at hnone
  have hsub3 : (G.neighborFinset b₁).erase a₁ ⊆ ({b₃, c₃} : Finset V) := by
    intro y hy
    have := hsub hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl
    · exact (hnone.1 ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hy).2)).elim
    · exact (hnone.2 ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hy).2)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heq3 : (G.neighborFinset b₁).erase a₁ = ({b₃, c₃} : Finset V) :=
    Finset.eq_of_subset_of_card_le hsub3
      (by rw [hcard]; exact Finset.card_le_two)
  have hb1_b3 : G.Adj b₁ b₃ := by
    have hm : b₃ ∈ (G.neighborFinset b₁).erase a₁ := heq3 ▸ by simp
    exact (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hm).2
  have hb1_c3 : G.Adj b₁ c₃ := by
    have hm : c₃ ∈ (G.neighborFinset b₁).erase a₁ := heq3 ▸ by simp
    exact (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hm).2
  have hb1_a3 : b₁ ≠ a₃ := fun heq => no_3_cycle hgi ha1 (heq ▸ hb1) ha3.symm
  exact no_4_cycle hgi hb1_a3 hbc3 hb1_b3 hb3.symm hc3 hb1_c3.symm

private lemma oriented_iso {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hgi : G.girth = 5)
    {r a₁ a₂ a₃ b₁ c₁ b₂ c₂ b₃ c₃ : Fin n}
    (ha1 : G.Adj r a₁) (ha2 : G.Adj r a₂) (ha3 : G.Adj r a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb1 : G.Adj a₁ b₁) (hc1 : G.Adj a₁ c₁) (hbc1 : b₁ ≠ c₁)
    (hb2 : G.Adj a₂ b₂) (hc2 : G.Adj a₂ c₂) (hbc2 : b₂ ≠ c₂)
    (hb3 : G.Adj a₃ b₃) (hc3 : G.Adj a₃ c₃) (hbc3 : b₃ ≠ c₃)
    (hb1_c2 : G.Adj b₁ c₂) (hb1_c3 : G.Adj b₁ c₃)
    (hbij : Function.Bijective ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃]) :
    Nonempty (G ≃g petersen) := by
  let e : Fin 10 ≃ Fin n := Equiv.ofBijective ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] hbij
  have huniv : ∀ y : Fin n, y = r ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ ∨
      y = b₁ ∨ y = c₁ ∨ y = b₂ ∨ y = c₂ ∨ y = b₃ ∨ y = c₃ := by
    intro y
    obtain ⟨i, rfl⟩ := hbij.2 y
    fin_cases i <;> simp
  have ha1_c2 : a₁ ≠ c₂ := fun heq => no_3_cycle hgi ha1 (heq ▸ hc2.symm) ha2.symm
  have ha1_c3 : a₁ ≠ c₃ := fun heq => no_3_cycle hgi ha1 (heq ▸ hc3.symm) ha3.symm
  have hc1_r : c₁ ≠ r := fun h => by
    have he := hbij.1 (show ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] 5 =
      ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] 0 from h)
    simp at he
  have hb2_r : b₂ ≠ r := fun h => by
    have he := hbij.1 (show ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] 6 =
      ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] 0 from h)
    simp at he
  have hc2_r : c₂ ≠ r := fun h => by
    have he := hbij.1 (show ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] 7 =
      ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃] 0 from h)
    simp at he
  have hc1_b2 : G.Adj c₁ b₂ := by
    have huniv' : ∀ y : Fin n, y = r ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ ∨
        y = c₁ ∨ y = b₁ ∨ y = b₂ ∨ y = c₂ ∨ y = b₃ ∨ y = c₃ := by
      intro y; rcases huniv y with h | h | h | h | h | h | h | h | h | h <;> simp [h]
    rcases layer2_adj_dichotomy hreg hgi ha1 ha2 ha3 ha12 ha13 hc1_r hc1 hb1 hb2 hc2 hb3 hc3 hbc3 huniv'
      with h | h
    · exact h
    · exact (no_4_cycle hgi ha1_c2 hbc1 hb1 hb1_c2 h.symm hc1.symm).elim
  have hc1_b3 : G.Adj c₁ b₃ := by
    have huniv' : ∀ y : Fin n, y = r ∨ y = a₁ ∨ y = a₃ ∨ y = a₂ ∨
        y = c₁ ∨ y = b₁ ∨ y = b₃ ∨ y = c₃ ∨ y = b₂ ∨ y = c₂ := by
      intro y; rcases huniv y with h | h | h | h | h | h | h | h | h | h <;> simp [h]
    rcases layer2_adj_dichotomy hreg hgi ha1 ha3 ha2 ha13 ha12 hc1_r hc1 hb1 hb3 hc3 hb2 hc2 hbc2 huniv'
      with h | h
    · exact h
    · exact (no_4_cycle hgi ha1_c3 hbc1 hb1 hb1_c3 h.symm hc1.symm).elim
  have hc2_b3 : G.Adj c₂ b₃ := by
    have huniv' : ∀ y : Fin n, y = r ∨ y = a₂ ∨ y = a₃ ∨ y = a₁ ∨
        y = c₂ ∨ y = b₂ ∨ y = b₃ ∨ y = c₃ ∨ y = b₁ ∨ y = c₁ := by
      intro y; rcases huniv y with h | h | h | h | h | h | h | h | h | h <;> simp [h]
    rcases layer2_adj_dichotomy hreg hgi ha2 ha3 ha1 ha23 ha12.symm hc2_r hc2 hb2 hb3 hc3 hb1 hc1 hbc1 huniv'
      with h | h
    · exact h
    · exact (no_3_cycle hgi hb1_c2 h hb1_c3.symm).elim
  have hb2_c3 : G.Adj b₂ c₃ := by
    have huniv' : ∀ y : Fin n, y = r ∨ y = a₂ ∨ y = a₃ ∨ y = a₁ ∨
        y = b₂ ∨ y = c₂ ∨ y = b₃ ∨ y = c₃ ∨ y = b₁ ∨ y = c₁ := by
      intro y; rcases huniv y with h | h | h | h | h | h | h | h | h | h <;> simp [h]
    rcases layer2_adj_dichotomy hreg hgi ha2 ha3 ha1 ha23 ha12.symm hb2_r hb2 hc2 hb3 hc3 hb1 hc1 hbc1 huniv'
      with h | h
    · exact (no_3_cycle hgi hc1_b2 h hc1_b3.symm).elim
    · exact h
  have hmap_le : ∀ {i j : Fin 10}, i ≤ j → petFin.Adj i j → G.Adj (e i) (e j) := by
    intro i j hij hadj
    have hcases := petFin_adj_cases i j hadj
    rw [min_eq_left hij, max_eq_right hij] at hcases
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha1
    · exact ha2
    · exact ha3
    · exact hb1
    · exact hc1
    · exact hb2
    · exact hc2
    · exact hb3
    · exact hc3
    · exact hb1_c2
    · exact hb1_c3
    · exact hc1_b2
    · exact hc1_b3
    · exact hb2_c3
    · exact hc2_b3
  have hmap : ∀ i j : Fin 10, petFin.Adj i j → G.Adj (e i) (e j) := by
    intro i j hadj
    rcases le_total i j with hij | hji
    · exact hmap_le hij hadj
    · exact (hmap_le hji hadj.symm).symm
  have hadj_iff (i j : Fin 10) : G.Adj (e i) (e j) ↔ petFin.Adj i j := by
    constructor
    · intro hGij
      have hsub : (petFin.neighborFinset i).map e.toEmbedding ⊆ G.neighborFinset (e i) := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
        exact (G.mem_neighborFinset _ _).mpr (hmap i k ((petFin.mem_neighborFinset _ _).mp hk))
      have hcard : G.neighborFinset (e i) = (petFin.neighborFinset i).map e.toEmbedding := by
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [Finset.card_map, G.card_neighborFinset_eq_degree, hreg (e i),
          petFin.card_neighborFinset_eq_degree, petFin_isReg i]
      have hmem : e j ∈ (petFin.neighborFinset i).map e.toEmbedding := by
        rw [← hcard]
        exact (G.mem_neighborFinset _ _).mpr hGij
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hmem
      have : k = j := e.injective hkj
      subst k
      exact (petFin.mem_neighborFinset _ _).mp hk
    · exact hmap i j
  let iso : petFin ≃g G := { toEquiv := e, map_rel_iff' := hadj_iff _ _ }
  exact ⟨iso.symm.trans petFinIso⟩

end OMA.P_mo_257045_R1_H1

theorem OMA.solution : OMA.R_mo_257045_R1.H1 := by
  intro n G hCage hConn
  obtain ⟨⟨dG, hreg, hgi⟩, hmin⟩ := hCage
  let : DecidableRel G.Adj := dG
  obtain ⟨r⟩ := hConn.nonempty
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hNa⟩ :=
    Finset.card_eq_three.mp ((G.card_neighborFinset_eq_degree r).trans (hreg r))
  have ha1 : G.Adj r a₁ := (G.mem_neighborFinset _ _).mp (by rw [hNa]; simp)
  have ha2 : G.Adj r a₂ := (G.mem_neighborFinset _ _).mp (by rw [hNa]; simp)
  have ha3 : G.Adj r a₃ := (G.mem_neighborFinset _ _).mp (by rw [hNa]; simp)
  have extract_two (a : Fin n) (ha : G.Adj r a) :
      ∃ b c : Fin n, b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧
        (G.neighborFinset a).erase r = {b, c} := by
    have hcard : ((G.neighborFinset a).erase r).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ha.symm),
        G.card_neighborFinset_eq_degree, hreg a]
    obtain ⟨b, c, hbc, hN⟩ := Finset.card_eq_two.mp hcard
    have hmb : b ∈ (G.neighborFinset a).erase r := by rw [hN]; simp
    have hmc : c ∈ (G.neighborFinset a).erase r := by rw [hN]; simp
    exact ⟨b, c, hbc, (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hmb).2,
      (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hmc).2, hN⟩
  obtain ⟨b₁, c₁, hbc1, hb1, hc1, hN1⟩ := extract_two a₁ ha1
  obtain ⟨b₂, c₂, hbc2, hb2, hc2, hN2⟩ := extract_two a₂ ha2
  obtain ⟨b₃, c₃, hbc3, hb3, hc3, hN3⟩ := extract_two a₃ ha3
  have hb1_r : b₁ ≠ r := (Finset.mem_erase.mp (by rw [hN1]; simp : b₁ ∈ (G.neighborFinset a₁).erase r)).1
  have hc1_r : c₁ ≠ r := (Finset.mem_erase.mp (by rw [hN1]; simp : c₁ ∈ (G.neighborFinset a₁).erase r)).1
  have hb2_r : b₂ ≠ r := (Finset.mem_erase.mp (by rw [hN2]; simp : b₂ ∈ (G.neighborFinset a₂).erase r)).1
  have hc2_r : c₂ ≠ r := (Finset.mem_erase.mp (by rw [hN2]; simp : c₂ ∈ (G.neighborFinset a₂).erase r)).1
  have hb3_r : b₃ ≠ r := (Finset.mem_erase.mp (by rw [hN3]; simp : b₃ ∈ (G.neighborFinset a₃).erase r)).1
  have hc3_r : c₃ ≠ r := (Finset.mem_erase.mp (by rw [hN3]; simp : c₃ ∈ (G.neighborFinset a₃).erase r)).1
  have ne_a_of_adj {a u v : Fin n} (hra : G.Adj r a) (hru : G.Adj r u)
      (hau : a ≠ u) (huv : G.Adj u v) : a ≠ v := by
    intro heq
    subst heq
    exact OMA.P_mo_257045_R1_H1.no_3_cycle hgi hra huv.symm hru.symm
  have ne_child_child {a u x y : Fin n} (hra : G.Adj r a) (hru : G.Adj r u)
      (hau : a ≠ u) (hxr : x ≠ r) (hax : G.Adj a x) (huy : G.Adj u y) : x ≠ y := by
    intro heq
    subst heq
    exact OMA.P_mo_257045_R1_H1.no_4_cycle hgi hau hxr.symm hra.symm hru huy hax.symm
  let verts : Fin 10 → Fin n := ![r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃]
  have hverts_inj : Function.Injective verts := by
    let L : List (Fin n) := [r, a₁, a₂, a₃, b₁, c₁, b₂, c₂, b₃, c₃]
    have hL_len : L.length = 10 := rfl
    have hverts_L : ∀ i : Fin 10, verts i = L[i.1]'(hL_len.symm ▸ i.2) := by
      intro i; fin_cases i <;> rfl
    have hL : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨ha1.ne, ha2.ne, ha3.ne, hb1_r.symm, hc1_r.symm,
          hb2_r.symm, hc2_r.symm, hb3_r.symm, hc3_r.symm⟩,
        ⟨ha12, ha13, hb1.ne, hc1.ne,
          ne_a_of_adj ha1 ha2 ha12 hb2, ne_a_of_adj ha1 ha2 ha12 hc2,
          ne_a_of_adj ha1 ha3 ha13 hb3, ne_a_of_adj ha1 ha3 ha13 hc3⟩,
        ⟨ha23, ne_a_of_adj ha2 ha1 ha12.symm hb1, ne_a_of_adj ha2 ha1 ha12.symm hc1,
          hb2.ne, hc2.ne, ne_a_of_adj ha2 ha3 ha23 hb3, ne_a_of_adj ha2 ha3 ha23 hc3⟩,
        ⟨ne_a_of_adj ha3 ha1 ha13.symm hb1, ne_a_of_adj ha3 ha1 ha13.symm hc1,
          ne_a_of_adj ha3 ha2 ha23.symm hb2, ne_a_of_adj ha3 ha2 ha23.symm hc2,
          hb3.ne, hc3.ne⟩,
        ⟨hbc1, ne_child_child ha1 ha2 ha12 hb1_r hb1 hb2,
          ne_child_child ha1 ha2 ha12 hb1_r hb1 hc2,
          ne_child_child ha1 ha3 ha13 hb1_r hb1 hb3,
          ne_child_child ha1 ha3 ha13 hb1_r hb1 hc3⟩,
        ⟨ne_child_child ha1 ha2 ha12 hc1_r hc1 hb2,
          ne_child_child ha1 ha2 ha12 hc1_r hc1 hc2,
          ne_child_child ha1 ha3 ha13 hc1_r hc1 hb3,
          ne_child_child ha1 ha3 ha13 hc1_r hc1 hc3⟩,
        ⟨hbc2, ne_child_child ha2 ha3 ha23 hb2_r hb2 hb3,
          ne_child_child ha2 ha3 ha23 hb2_r hb2 hc3⟩,
        ⟨ne_child_child ha2 ha3 ha23 hc2_r hc2 hb3,
          ne_child_child ha2 ha3 ha23 hc2_r hc2 hc3⟩,
        hbc3⟩
    intro i j hij
    rw [hverts_L i, hverts_L j] at hij
    exact Fin.ext ((hL.getElem_inj_iff (hi := hL_len.symm ▸ i.2) (hj := hL_len.symm ▸ j.2)).mp hij)
  have hn_ge : 10 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective verts hverts_inj
  have hn_le : n ≤ 10 := by
    by_contra! hlt
    exact hmin 10 hlt OMA.P_mo_257045_R1_H1.petFin OMA.P_mo_257045_R1_H1.petFin_isRegGirth
  have hn : n = 10 := le_antisymm hn_le hn_ge
  have hbij : Function.Bijective verts :=
    (Fintype.bijective_iff_injective_and_card verts).mpr
      ⟨hverts_inj, by simp [hn]⟩
  have huniv : ∀ y : Fin n, y = r ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ ∨
      y = b₁ ∨ y = c₁ ∨ y = b₂ ∨ y = c₂ ∨ y = b₃ ∨ y = c₃ := by
    intro y
    obtain ⟨i, rfl⟩ := hbij.2 y
    fin_cases i <;> simp [verts]
  have hd2 : G.Adj b₁ b₂ ∨ G.Adj b₁ c₂ :=
    OMA.P_mo_257045_R1_H1.layer2_adj_dichotomy hreg hgi ha1 ha2 ha3 ha12 ha13 hb1_r
      hb1 hc1 hb2 hc2 hb3 hc3 hbc3 huniv
  have hd3 : G.Adj b₁ b₃ ∨ G.Adj b₁ c₃ := by
    have huniv' : ∀ y : Fin n, y = r ∨ y = a₁ ∨ y = a₃ ∨ y = a₂ ∨
        y = b₁ ∨ y = c₁ ∨ y = b₃ ∨ y = c₃ ∨ y = b₂ ∨ y = c₂ := by
      intro y; rcases huniv y with h | h | h | h | h | h | h | h | h | h <;> simp [h]
    exact OMA.P_mo_257045_R1_H1.layer2_adj_dichotomy hreg hgi ha1 ha3 ha2 ha13 ha12 hb1_r
      hb1 hc1 hb3 hc3 hb2 hc2 hbc2 huniv'
  have swap_bij {x y u v : Fin n} (hb : Function.Bijective ![r, a₁, a₂, a₃, b₁, c₁, x, y, u, v]) :
      Function.Bijective ![r, a₁, a₂, a₃, b₁, c₁, y, x, u, v] := by
    have he : ![r, a₁, a₂, a₃, b₁, c₁, y, x, u, v] =
        ![r, a₁, a₂, a₃, b₁, c₁, x, y, u, v] ∘ Equiv.swap (6 : Fin 10) 7 := by
      funext k; fin_cases k <;> rfl
    exact he ▸ hb.comp (Equiv.swap (6 : Fin 10) 7).bijective
  have swap_bij3 {x y u v : Fin n} (hb : Function.Bijective ![r, a₁, a₂, a₃, b₁, c₁, x, y, u, v]) :
      Function.Bijective ![r, a₁, a₂, a₃, b₁, c₁, x, y, v, u] := by
    have he : ![r, a₁, a₂, a₃, b₁, c₁, x, y, v, u] =
        ![r, a₁, a₂, a₃, b₁, c₁, x, y, u, v] ∘ Equiv.swap (8 : Fin 10) 9 := by
      funext k; fin_cases k <;> rfl
    exact he ▸ hb.comp (Equiv.swap (8 : Fin 10) 9).bijective
  rcases hd2 with hb1_b2 | hb1_c2 <;> rcases hd3 with hb1_b3 | hb1_c3
  · exact OMA.P_mo_257045_R1_H1.oriented_iso hreg hgi ha1 ha2 ha3 ha12 ha13 ha23
      hb1 hc1 hbc1 hc2 hb2 hbc2.symm hc3 hb3 hbc3.symm hb1_b2 hb1_b3
      (swap_bij3 (swap_bij hbij))
  · exact OMA.P_mo_257045_R1_H1.oriented_iso hreg hgi ha1 ha2 ha3 ha12 ha13 ha23
      hb1 hc1 hbc1 hc2 hb2 hbc2.symm hb3 hc3 hbc3 hb1_b2 hb1_c3
      (swap_bij hbij)
  · exact OMA.P_mo_257045_R1_H1.oriented_iso hreg hgi ha1 ha2 ha3 ha12 ha13 ha23
      hb1 hc1 hbc1 hb2 hc2 hbc2 hc3 hb3 hbc3.symm hb1_c2 hb1_b3
      (swap_bij3 hbij)
  · exact OMA.P_mo_257045_R1_H1.oriented_iso hreg hgi ha1 ha2 ha3 ha12 ha13 ha23
      hb1 hc1 hbc1 hb2 hc2 hbc2 hb3 hc3 hbc3 hb1_c2 hb1_c3 hbij
