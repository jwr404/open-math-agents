import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1
import Mathlib

namespace Erdos723Eq12H2

open scoped Classical

abbrev P := Fin 12 × Fin 12

def tr (f : Fin 10 → P → Fin 12) (M : Finset P) : Prop :=
  M.card = 12 ∧ ∀ i : Fin 10, Set.InjOn (f i) M

def Orth (f : Fin 10 → P → Fin 12) (x y : P) : Prop :=
  ∀ i : Fin 10, f i x ≠ f i y

noncomputable def N (f : Fin 10 → P → Fin 12) (x : P) : Finset P :=
  Finset.univ.filter (fun y => Orth f x y)

noncomputable def Line (f : Fin 10 → P → Fin 12) (i : Fin 10) (a : Fin 12) : Finset P :=
  Finset.univ.filter (fun x => f i x = a)

private lemma exists_T (f : Fin 10 → P → Fin 12) :
    ∃ S : Finset (Finset P), ∀ M : Finset P, M ∈ S ↔ tr f M :=
  ⟨Finset.univ.filter (tr f), by simp⟩

noncomputable def T (f : Fin 10 → P → Fin 12) : Finset (Finset P) :=
  (exists_T f).choose

lemma mem_T_iff (f : Fin 10 → P → Fin 12) (M : Finset P) :
    M ∈ T f ↔ tr f M :=
  (exists_T f).choose_spec M

noncomputable def Tx (f : Fin 10 → P → Fin 12) (x : P) : Finset (Finset P) :=
  (T f).filter (fun M => x ∈ M)

lemma mem_Tx_iff (f : Fin 10 → P → Fin 12) (x : P) (M : Finset P) :
    M ∈ Tx f x ↔ tr f M ∧ x ∈ M := by
  simp only [Tx, Finset.mem_filter, mem_T_iff]

def Reg (f : Fin 10 → P → Fin 12) (x : P) : Prop :=
  2 ≤ (Tx f x).card

noncomputable def R (f : Fin 10 → P → Fin 12) : Finset P :=
  Finset.univ.filter (Reg f)

section Helpers

lemma card_P_univ : (Finset.univ : Finset P).card = 144 := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

lemma card_sdiff_add_card_inter_self {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card + (A ∩ B).card = A.card := by
  have hd : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [← Finset.card_union_of_disjoint hd, Finset.sdiff_union_inter]

lemma double_count {α β : Type*} (s : Finset α) (t : Finset β) (p : α → β → Prop) :
    ∑ a ∈ s, (t.filter (fun b => p a b)).card = ∑ b ∈ t, (s.filter (fun a => p a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma exists_two_of_two_le_card {α : Type*} {s : Finset α} (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hcard : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

end Helpers

section Net

variable {f : Fin 10 → P → Fin 12}
  (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))

include hf

lemma pair_bijective {i j : Fin 10} (hij : i ≠ j) :
    Function.Bijective (fun x : P => (f i x, f j x)) :=
  ⟨hf i j hij, Finite.injective_iff_surjective.mp (hf i j hij)⟩

lemma exists_unique_pair {i j : Fin 10} (hij : i ≠ j) (a b : Fin 12) :
    ∃! x : P, f i x = a ∧ f j x = b := by
  obtain ⟨x, hx⟩ := (pair_bijective hf hij).2 (a, b)
  refine ⟨x, ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  exact hf i j hij ((Prod.ext hy1 hy2).trans hx.symm)

omit hf in
lemma other_idx (i : Fin 10) : ∃ j : Fin 10, i ≠ j := by
  by_cases h : i = 0
  · exact ⟨1, by subst h; decide⟩
  · exact ⟨0, h⟩

lemma card_line (i : Fin 10) (a : Fin 12) : (Line f i a).card = 12 := by
  obtain ⟨j, hij⟩ := other_idx i
  refine (Finset.card_bij (fun x _ => f j x) ?_ ?_ ?_).trans (Fintype.card_fin 12)
  · intro _ _; exact Finset.mem_univ _
  · intro x hx y hy hxy
    simp only [Line, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hf i j hij (Prod.ext (hx.trans hy.symm) hxy)
  · intro b _
    obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := exists_unique_pair hf hij a b
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hx2⟩

omit hf in
lemma tr_surj {M : Finset P} (hM : tr f M) (i : Fin 10) (a : Fin 12) :
    ∃! x ∈ M, f i x = a := by
  have hbij : Function.Bijective (fun x : M => f i x.1) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact Subtype.ext (hM.2 i hx hy hxy)
    · rw [Fintype.card_coe, hM.1, Fintype.card_fin]
  obtain ⟨⟨x, hx⟩, hxa⟩ := hbij.2 a
  refine ⟨x, ⟨hx, hxa⟩, ?_⟩
  rintro y ⟨hy, hya⟩
  exact hM.2 i hy hx (hya.trans hxa.symm)

omit hf in
lemma orth_symm {x y : P} (h : Orth f x y) : Orth f y x :=
  fun i => (h i).symm

omit hf in
lemma orth_ne {x y : P} (h : Orth f x y) : x ≠ y :=
  fun he => h 0 (congrArg (f 0) he)

omit hf in
lemma orth_of_mem_tr {M : Finset P} {x y : P} (hM : tr f M) (hx : x ∈ M) (hy : y ∈ M)
    (hne : x ≠ y) : Orth f x y := by
  intro i hfi
  exact hne (hM.2 i hx hy hfi)

omit hf in
lemma mem_N_iff {x y : P} : y ∈ N f x ↔ Orth f x y := by
  simp [N]

omit hf in
lemma mem_N_comm {x y : P} : x ∈ N f y ↔ y ∈ N f x := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨orth_symm, orth_symm⟩

omit hf in
lemma not_mem_N_self (x : P) : x ∉ N f x := by
  rw [mem_N_iff]
  exact fun h => h 0 rfl

lemma card_N (x : P) : (N f x).card = 33 := by
  have hcompl : (N f x)ᶜ =
      insert x (Finset.univ.biUnion fun i : Fin 10 => (Line f i (f i x)).erase x) := by
    ext y
    rw [Finset.mem_compl, mem_N_iff, Finset.mem_insert, Finset.mem_biUnion]
    by_cases hyx : y = x
    · rw [hyx]
      exact ⟨fun _ => Or.inl rfl, fun _ h => h 0 rfl⟩
    · constructor
      · intro hnot
        simp only [Orth, not_forall, not_not] at hnot
        obtain ⟨i, hi⟩ := hnot
        refine Or.inr ⟨i, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hyx, ?_⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩
      · rintro (rfl | ⟨i, _, hi⟩)
        · exact (hyx rfl).elim
        · simp only [Finset.mem_erase, Line, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          intro horth
          exact horth i hi.2.symm
  have hnot : x ∉ Finset.univ.biUnion fun i : Fin 10 => (Line f i (f i x)).erase x := by
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10))
      (fun i => (Line f i (f i x)).erase x) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [Finset.mem_erase, Line, Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
    exact hyi.1 (hf i j hij (Prod.ext hyi.2 hyj.2))
  have hsum : ((Finset.univ : Finset (Fin 10)).biUnion
      (fun i => (Line f i (f i x)).erase x)).card = 110 := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ i : Fin 10, ((Line f i (f i x)).erase x).card = 11 := by
      intro i
      have hx : x ∈ Line f i (f i x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hx, card_line hf i (f i x)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcc : ((N f x)ᶜ).card = 111 := by
    rw [hcompl, Finset.card_insert_of_notMem hnot, hsum]
  have htotal := Finset.card_add_card_compl (N f x)
  rw [← Finset.card_univ, card_P_univ, hcc] at htotal
  omega

lemma card_line_inter_N {x : P} {i : Fin 10} {a : Fin 12} (ha : f i x ≠ a) :
    (Line f i a ∩ N f x).card = 3 := by
  have hdiff : (Line f i a \ N f x).card = 9 := by
    have hbij : ((Finset.univ : Finset (Fin 10)).erase i).card = (Line f i a \ N f x).card := by
      refine Finset.card_bij
        (fun j hj => (exists_unique_pair hf (Finset.ne_of_mem_erase hj).symm a (f j x)).choose)
        ?_ ?_ ?_
      · intro j hj
        have hspec := (exists_unique_pair hf (Finset.ne_of_mem_erase hj).symm a (f j x)).choose_spec.1
        simp only [Finset.mem_sdiff, Line, Finset.mem_filter, Finset.mem_univ, true_and, N]
        refine ⟨hspec.1, ?_⟩
        intro horth
        exact horth j hspec.2.symm
      · intro j₁ hj₁ j₂ hj₂ hzeq
        by_contra hjne
        have hs1 := (exists_unique_pair hf (Finset.ne_of_mem_erase hj₁).symm a (f j₁ x)).choose_spec.1
        have hs2 := (exists_unique_pair hf (Finset.ne_of_mem_erase hj₂).symm a (f j₂ x)).choose_spec.1
        have hzx : (exists_unique_pair hf (Finset.ne_of_mem_erase hj₁).symm a (f j₁ x)).choose = x := by
          apply hf j₁ j₂ hjne
          apply Prod.ext hs1.2
          rw [hzeq]
          exact hs2.2
        exact ha (by rw [← hs1.1, hzx])
      · intro z hz
        simp only [Finset.mem_sdiff, Line, Finset.mem_filter, Finset.mem_univ, true_and, N] at hz
        rcases hz with ⟨hza, hnot⟩
        simp only [Orth, not_forall, not_not] at hnot
        obtain ⟨j, hj⟩ := hnot
        have hji : j ≠ i := by
          rintro rfl
          exact ha (hj.trans hza)
        have hmem : j ∈ (Finset.univ : Finset (Fin 10)).erase i :=
          Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
        exact ⟨j, hmem, ((exists_unique_pair hf hji.symm a (f j x)).choose_spec.2 z ⟨hza, hj.symm⟩).symm⟩
    have herase : ((Finset.univ : Finset (Fin 10)).erase i).card = 9 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hbij, herase]
  have hsum := card_sdiff_add_card_inter_self (Line f i a) (N f x)
  rw [card_line hf i a, hdiff] at hsum
  omega

lemma card_N_inter_N {x y : P} (hxy : Orth f x y) : (N f x ∩ N f y).card = 12 := by
  have hyx : y ∈ N f x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  have hsplit : N f x \ N f y =
      insert y (Finset.univ.biUnion fun j : Fin 10 => (Line f j (f j y) ∩ N f x).erase y) := by
    ext z
    rw [Finset.mem_sdiff, mem_N_iff, mem_N_iff, Finset.mem_insert, Finset.mem_biUnion]
    by_cases hzy : z = y
    · rw [hzy]
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hxy, fun h => h 0 rfl⟩⟩
    · constructor
      · rintro ⟨hxz, hnot⟩
        simp only [Orth, not_forall, not_not] at hnot
        obtain ⟨j, hj⟩ := hnot
        refine Or.inr ⟨j, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hzy, Finset.mem_inter.mpr ⟨?_, mem_N_iff.mpr hxz⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩
      · rintro (rfl | ⟨j, _, hmem⟩)
        · exact (hzy rfl).elim
        · simp only [Finset.mem_erase, Finset.mem_inter, Line, Finset.mem_filter, Finset.mem_univ,
            true_and, mem_N_iff] at hmem
          refine ⟨hmem.2.2, ?_⟩
          intro horth
          exact horth j hmem.2.1.symm
  have hnot : y ∉ Finset.univ.biUnion fun j : Fin 10 => (Line f j (f j y) ∩ N f x).erase y := by
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10))
      (fun j => (Line f j (f j y) ∩ N f x).erase y) := by
    intro j₁ _ j₂ _ hjne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_erase, Finset.mem_inter, Line, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz1 hz2
    exact hz1.1 (hf j₁ j₂ hjne (Prod.ext hz1.2.1 hz2.2.1))
  have hsum : ((Finset.univ : Finset (Fin 10)).biUnion
      (fun j => (Line f j (f j y) ∩ N f x).erase y)).card = 20 := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ j : Fin 10, ((Line f j (f j y) ∩ N f x).erase y).card = 2 := by
      intro j
      have hyline : y ∈ Line f j (f j y) ∩ N f x :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hyx⟩
      rw [Finset.card_erase_of_mem hyline, card_line_inter_N hf (hxy j)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsdiff : (N f x \ N f y).card = 21 := by
    rw [hsplit, Finset.card_insert_of_notMem hnot, hsum]
  have htotal := card_sdiff_add_card_inter_self (N f x) (N f y)
  rw [card_N hf x, hsdiff] at htotal
  omega

lemma card_tr_inter_N {M : Finset P} {x : P} (hM : tr f M) (hx : x ∉ M) :
    (M ∩ N f x).card = 2 := by
  have hsdiff : (M \ N f x).card = 10 := by
    have hbij : (Finset.univ : Finset (Fin 10)).card = (M \ N f x).card := by
      refine Finset.card_bij
        (fun i _ => (tr_surj hM i (f i x)).choose) ?_ ?_ ?_
      · intro i _
        have hspec := (tr_surj hM i (f i x)).choose_spec.1
        rw [Finset.mem_sdiff, mem_N_iff]
        refine ⟨hspec.1, ?_⟩
        intro horth
        exact horth i hspec.2.symm
      · intro i _ j _ heq
        by_contra hij
        have hi := (tr_surj hM i (f i x)).choose_spec.1
        have hj := (tr_surj hM j (f j x)).choose_spec.1
        have hzx : (tr_surj hM i (f i x)).choose = x := by
          apply hf i j hij
          apply Prod.ext hi.2
          rw [heq]
          exact hj.2
        exact hx (hzx ▸ hi.1)
      · intro y hy
        rw [Finset.mem_sdiff, mem_N_iff] at hy
        rcases hy with ⟨hyM, hnot⟩
        simp only [Orth, not_forall, not_not] at hnot
        obtain ⟨i, hi⟩ := hnot
        exact ⟨i, Finset.mem_univ _, ((tr_surj hM i (f i x)).choose_spec.2 y ⟨hyM, hi.symm⟩).symm⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hsum := card_sdiff_add_card_inter_self M (N f x)
  rw [hM.1, hsdiff] at hsum
  omega

lemma card_tr_inter_le_one {M₁ M₂ : Finset P} (h1 : tr f M₁) (h2 : tr f M₂) (hne : M₁ ≠ M₂) :
    (M₁ ∩ M₂).card ≤ 1 := by
  by_contra hlt
  have hge : 2 ≤ (M₁ ∩ M₂).card := by omega
  obtain ⟨x₁, hx1, x₂, hx2, hxne⟩ := exists_two_of_two_le_card hge
  rw [Finset.mem_inter] at hx1 hx2
  have horth : Orth f x₁ x₂ := orth_of_mem_tr h1 hx1.1 hx2.1 hxne
  let A₁ := (M₁.erase x₁).erase x₂
  let A₂ := (M₂.erase x₁).erase x₂
  have hx2_1 : x₂ ∈ M₁.erase x₁ := Finset.mem_erase.mpr ⟨hxne.symm, hx2.1⟩
  have hx2_2 : x₂ ∈ M₂.erase x₁ := Finset.mem_erase.mpr ⟨hxne.symm, hx2.2⟩
  have hA1 : A₁.card = 10 := by
    dsimp [A₁]
    rw [Finset.card_erase_of_mem hx2_1, Finset.card_erase_of_mem hx1.1, h1.1]
  have hA2 : A₂.card = 10 := by
    dsimp [A₂]
    rw [Finset.card_erase_of_mem hx2_2, Finset.card_erase_of_mem hx1.2, h2.1]
  have hsub1 : A₁ ⊆ N f x₁ ∩ N f x₂ := by
    intro y hy
    simp only [A₁, Finset.mem_erase] at hy
    rw [Finset.mem_inter, mem_N_iff, mem_N_iff]
    exact ⟨orth_of_mem_tr h1 hx1.1 hy.2.2 hy.2.1.symm, orth_of_mem_tr h1 hx2.1 hy.2.2 hy.1.symm⟩
  have hsub2 : A₂ ⊆ N f x₁ ∩ N f x₂ := by
    intro y hy
    simp only [A₂, Finset.mem_erase] at hy
    rw [Finset.mem_inter, mem_N_iff, mem_N_iff]
    exact ⟨orth_of_mem_tr h2 hx1.2 hy.2.2 hy.2.1.symm, orth_of_mem_tr h2 hx2.2 hy.2.2 hy.1.symm⟩
  have hunion : (A₁ ∪ A₂).card ≤ 12 := by
    calc (A₁ ∪ A₂).card ≤ (N f x₁ ∩ N f x₂).card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      _ = 12 := card_N_inter_N hf horth
  have hiu := Finset.card_union_add_card_inter A₁ A₂
  have hinterA : 8 ≤ (A₁ ∩ A₂).card := by omega
  have hdisj : Disjoint (A₁ ∩ A₂) ({x₁, x₂} : Finset P) := by
    rw [Finset.disjoint_left]
    intro y hy
    simp only [A₁, A₂, Finset.mem_inter, Finset.mem_erase] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hy.1.2.1 rfl
    · exact hy.1.1 rfl
  have hinter_sub : (A₁ ∩ A₂) ∪ ({x₁, x₂} : Finset P) ⊆ M₁ ∩ M₂ := by
    intro y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy | hy
    · simp only [A₁, A₂, Finset.mem_inter, Finset.mem_erase] at hy
      exact Finset.mem_inter.mpr ⟨hy.1.2.2, hy.2.2.2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact Finset.mem_inter.mpr (by assumption)
  have hpair : ({x₁, x₂} : Finset P).card = 2 := Finset.card_pair hxne
  have hinter_big : 10 ≤ (M₁ ∩ M₂).card := by
    calc 10 ≤ (A₁ ∩ A₂).card + 2 := by omega
      _ = ((A₁ ∩ A₂) ∪ {x₁, x₂}).card := by rw [Finset.card_union_of_disjoint hdisj, hpair]
      _ ≤ (M₁ ∩ M₂).card := Finset.card_le_card hinter_sub
  have hsdiff_small : (M₂ \ M₁).card ≤ 2 := by
    have hsum := card_sdiff_add_card_inter_self M₂ M₁
    rw [h2.1, Finset.inter_comm] at hsum
    omega
  have hnsub : ¬ M₁ ⊆ M₂ := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [h1.1, h2.1]))
  obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hnsub
  let g : Fin 10 → ↥(M₂ \ M₁) := fun i =>
    let v := (tr_surj h2 i (f i u)).choose
    have hv := (tr_surj h2 i (f i u)).choose_spec.1
    ⟨v, Finset.mem_sdiff.mpr ⟨hv.1, fun hv1 => hu2 (h1.2 i hv1 hu1 hv.2 ▸ hv.1)⟩⟩
  have hcard_lt : Fintype.card ↥(M₂ \ M₁) < Fintype.card (Fin 10) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have hgi : (g i).1 ∈ M₂ \ M₁ := (g i).2
  have hfi : f i (g i).1 = f i u := (tr_surj h2 i (f i u)).choose_spec.1.2
  have hfj : f j (g i).1 = f j u := by
    have heqv : (g i).1 = (g j).1 := congrArg Subtype.val hge
    rw [heqv]
    exact (tr_surj h2 j (f j u)).choose_spec.1.2
  have hgu : (g i).1 = u := hf i j hij (Prod.ext hfi hfj)
  rw [hgu] at hgi
  exact (Finset.mem_sdiff.mp hgi).2 hu1

omit hf in
lemma erase_subset_N {M : Finset P} {x : P} (hM : tr f M) (hx : x ∈ M) : M.erase x ⊆ N f x := by
  intro y hy
  rw [Finset.mem_erase] at hy
  rw [mem_N_iff]
  exact orth_of_mem_tr hM hx hy.2 hy.1.symm

lemma Tx_pairwiseDisjoint_erase (x : P) :
    Set.PairwiseDisjoint (Tx f x : Set (Finset P)) (fun M => M.erase x) := by
  intro M₁ h1 M₂ h2 hne
  rw [Finset.mem_coe, mem_Tx_iff] at h1 h2
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [Finset.mem_erase] at hy1 hy2
  have hle := card_tr_inter_le_one hf h1.1 h2.1 hne
  have hsub : ({x, y} : Finset P) ⊆ M₁ ∩ M₂ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    · exact Finset.mem_inter.mpr ⟨hy1.2, hy2.2⟩
  have hpair := Finset.card_pair hy1.1.symm
  have hle' := Finset.card_le_card hsub
  omega

lemma card_Tx_le_three (x : P) : (Tx f x).card ≤ 3 := by
  have hsub : (Tx f x).biUnion (fun M => M.erase x) ⊆ N f x := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨M, hM, hyM⟩ := hy
    rw [mem_Tx_iff] at hM
    exact erase_subset_N hM.1 hM.2 hyM
  have hcard_bi : ((Tx f x).biUnion (fun M => M.erase x)).card = (Tx f x).card * 11 := by
    rw [Finset.card_biUnion (Tx_pairwiseDisjoint_erase hf x)]
    have hterm : ∀ M ∈ Tx f x, (M.erase x).card = 11 := by
      intro M hM
      rw [mem_Tx_iff] at hM
      rw [Finset.card_erase_of_mem hM.2, hM.1.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hle := Finset.card_le_card hsub
  rw [hcard_bi, card_N hf x] at hle
  omega

lemma exists_third_tr {M₁ M₂ : Finset P} {x : P} (h1 : tr f M₁) (h2 : tr f M₂) (hne : M₁ ≠ M₂)
    (hx1 : x ∈ M₁) (hx2 : x ∈ M₂) :
    ∃ M₃, tr f M₃ ∧ x ∈ M₃ ∧ M₃ ≠ M₁ ∧ M₃ ≠ M₂ := by
  let S := N f x \ (M₁ ∪ M₂)
  let M₃ := insert x S
  have hdisj : Disjoint (M₁.erase x) (M₂.erase x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_erase] at hy1 hy2
    have hle := card_tr_inter_le_one hf h1 h2 hne
    have hsub : ({x, y} : Finset P) ⊆ M₁ ∩ M₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
      · exact Finset.mem_inter.mpr ⟨hy1.2, hy2.2⟩
    have hpair := Finset.card_pair hy1.1.symm
    have hle' := Finset.card_le_card hsub
    omega
  have heq_sdiff : S = N f x \ (M₁.erase x ∪ M₂.erase x) := by
    ext y
    simp only [S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hyN, hyU⟩
      exact ⟨hyN, by tauto⟩
    · rintro ⟨hyN, hyU⟩
      have hyx : y ≠ x := fun h => not_mem_N_self x (h ▸ hyN)
      exact ⟨hyN, by tauto⟩
  have hsubU : M₁.erase x ∪ M₂.erase x ⊆ N f x :=
    Finset.union_subset (erase_subset_N h1 hx1) (erase_subset_N h2 hx2)
  have hUcard : (M₁.erase x ∪ M₂.erase x).card = 22 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hx1,
      Finset.card_erase_of_mem hx2, h1.1, h2.1]
  have hScard : S.card = 11 := by
    have hsum := card_sdiff_add_card_inter_self (N f x) (M₁.erase x ∪ M₂.erase x)
    rw [Finset.inter_eq_right.mpr hsubU, hUcard, card_N hf x, ← heq_sdiff] at hsum
    omega
  have hxS : x ∉ S := fun hx => not_mem_N_self x (Finset.mem_sdiff.mp hx).1
  have hM3card : M₃.card = 12 := by
    dsimp [M₃]
    rw [Finset.card_insert_of_notMem hxS, hScard]
  have hM3inj : ∀ i : Fin 10, Set.InjOn (f i) M₃ := by
    intro i u hu v hv hfuv
    by_contra huvne
    have hux : u ≠ x := by
      rintro rfl
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact huvne rfl
      · exact (mem_N_iff.mp (Finset.mem_sdiff.mp hvS).1) i hfuv
    have hvx : v ≠ x := by
      rintro rfl
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact huvne rfl
      · exact (mem_N_iff.mp (Finset.mem_sdiff.mp huS).1) i hfuv.symm
    have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left hux
    have hvS : v ∈ S := (Finset.mem_insert.mp hv).resolve_left hvx
    let a := f i u
    have ha : f i x ≠ a := mem_N_iff.mp (Finset.mem_sdiff.mp huS).1 i
    obtain ⟨w₁, hw1, _⟩ := tr_surj h1 i a
    obtain ⟨w₂, hw2, _⟩ := tr_surj h2 i a
    have hw1x : w₁ ≠ x := fun h => ha (by rw [← h, hw1.2])
    have hw2x : w₂ ≠ x := fun h => ha (by rw [← h, hw2.2])
    have hw1e : w₁ ∈ M₁.erase x := Finset.mem_erase.mpr ⟨hw1x, hw1.1⟩
    have hw2e : w₂ ∈ M₂.erase x := Finset.mem_erase.mpr ⟨hw2x, hw2.1⟩
    have hw12 : w₁ ≠ w₂ := fun h => Finset.disjoint_left.mp hdisj hw1e (h ▸ hw2e)
    have hw1u : w₁ ≠ u := fun h => (Finset.mem_sdiff.mp huS).2 (Finset.mem_union_left _ (h ▸ hw1.1))
    have hw1v : w₁ ≠ v := fun h => (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ (h ▸ hw1.1))
    have hw2u : w₂ ≠ u := fun h => (Finset.mem_sdiff.mp huS).2 (Finset.mem_union_right _ (h ▸ hw2.1))
    have hw2v : w₂ ≠ v := fun h => (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ (h ▸ hw2.1))
    have hquad_sub : ({w₁, w₂, u, v} : Finset P) ⊆ Line f i a ∩ N f x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_inter, Line, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hw1.2, erase_subset_N h1 hx1 hw1e⟩
      · exact ⟨hw2.2, erase_subset_N h2 hx2 hw2e⟩
      · exact ⟨rfl, (Finset.mem_sdiff.mp huS).1⟩
      · exact ⟨hfuv.symm, (Finset.mem_sdiff.mp hvS).1⟩
    have hquad_card : ({w₁, w₂, u, v} : Finset P).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hw12, hw1u, hw1v, hw2u, hw2v, huvne]
    have hle := Finset.card_le_card hquad_sub
    rw [hquad_card, card_line_inter_N hf ha] at hle
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hzM3 : z ∈ M₃ := Finset.mem_insert_of_mem hz
  have hz1 : z ∉ M₁ := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
  have hz2 : z ∉ M₂ := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h)
  exact ⟨M₃, ⟨hM3card, hM3inj⟩, Finset.mem_insert_self _ _, fun h => hz1 (h ▸ hzM3), fun h => hz2 (h ▸ hzM3)⟩

lemma card_Tx_of_reg {x : P} (hx : Reg f x) : (Tx f x).card = 3 := by
  have hle := card_Tx_le_three hf x
  obtain ⟨M₁, hM1, M₂, hM2, hne⟩ := exists_two_of_two_le_card hx
  rw [mem_Tx_iff] at hM1 hM2
  obtain ⟨M₃, h3, hx3, h31, h32⟩ := exists_third_tr hf hM1.1 hM2.1 hne hM1.2 hM2.2
  have hM3 : M₃ ∈ Tx f x := (mem_Tx_iff f x M₃).mpr ⟨h3, hx3⟩
  have hsub : ({M₁, M₂, M₃} : Finset (Finset P)) ⊆ Tx f x := by
    intro M hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    · exact (mem_Tx_iff f x _).mpr ⟨hM1.1, hM1.2⟩
    · exact (mem_Tx_iff f x _).mpr ⟨hM2.1, hM2.2⟩
    · exact hM3
  have hc3 : ({M₁, M₂, M₃} : Finset (Finset P)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hne, h31.symm, h32.symm]
  have hge := Finset.card_le_card hsub
  omega

lemma biUnion_Tx_eq_N_of_reg {x : P} (hx : Reg f x) :
    (Tx f x).biUnion (fun M => M.erase x) = N f x := by
  have hsub : (Tx f x).biUnion (fun M => M.erase x) ⊆ N f x := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨M, hM, hyM⟩ := hy
    rw [mem_Tx_iff] at hM
    exact erase_subset_N hM.1 hM.2 hyM
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_biUnion (Tx_pairwiseDisjoint_erase hf x)]
  have hterm : ∀ M ∈ Tx f x, (M.erase x).card = 11 := by
    intro M hM
    rw [mem_Tx_iff] at hM
    rw [Finset.card_erase_of_mem hM.2, hM.1.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_Tx_of_reg hf hx, card_N hf x]

lemma exists_tr_of_reg_of_orth {x y : P} (hx : Reg f x) (hy : y ∈ N f x) :
    ∃ M ∈ Tx f x, y ∈ M := by
  rw [← biUnion_Tx_eq_N_of_reg hf hx, Finset.mem_biUnion] at hy
  obtain ⟨M, hM, hyM⟩ := hy
  exact ⟨M, hM, Finset.mem_of_mem_erase hyM⟩

lemma mem_R_of_orth_reg {M : Finset P} {x y : P} (hM : tr f M) (hxR : x ∈ R f) (hxM : x ∉ M)
    (hyM : y ∈ M) (hyN : y ∈ N f x) : y ∈ R f := by
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hxR ⊢
  obtain ⟨M', hM'Tx, hyM'⟩ := exists_tr_of_reg_of_orth hf hxR hyN
  rw [mem_Tx_iff] at hM'Tx
  have hne : M ≠ M' := fun h => hxM (h ▸ hM'Tx.2)
  have h1 : M ∈ Tx f y := (mem_Tx_iff f y M).mpr ⟨hM, hyM⟩
  have h2 : M' ∈ Tx f y := (mem_Tx_iff f y M').mpr ⟨hM'Tx.1, hyM'⟩
  have hsub : ({M, M'} : Finset (Finset P)) ⊆ Tx f y := by
    intro Z hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl <;> assumption
  calc 2 = ({M, M'} : Finset (Finset P)).card := (Finset.card_pair hne).symm
    _ ≤ (Tx f y).card := Finset.card_le_card hsub

lemma card_inter_R_eq_of_disjoint {M₁ M₂ : Finset P} (h1 : tr f M₁) (h2 : tr f M₂)
    (hd : Disjoint M₁ M₂) : (M₁ ∩ R f).card = (M₂ ∩ R f).card := by
  have hcnt := double_count (M₁ ∩ R f) (M₂ ∩ R f) (Orth f)
  have hleft : ∀ x ∈ M₁ ∩ R f, ((M₂ ∩ R f).filter (fun y => Orth f x y)).card = 2 := by
    intro x hx
    rw [Finset.mem_inter] at hx
    have hxM2 : x ∉ M₂ := Finset.disjoint_left.mp hd hx.1
    have heq : (M₂ ∩ R f).filter (fun y => Orth f x y) = M₂ ∩ N f x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter, mem_N_iff]
      constructor
      · rintro ⟨⟨hyM2, _⟩, horth⟩; exact ⟨hyM2, horth⟩
      · rintro ⟨hyM2, horth⟩
        exact ⟨⟨hyM2, mem_R_of_orth_reg hf h2 hx.2 hxM2 hyM2 (mem_N_iff.mpr horth)⟩, horth⟩
    rw [heq, card_tr_inter_N hf h2 hxM2]
  have hright : ∀ y ∈ M₂ ∩ R f, ((M₁ ∩ R f).filter (fun x => Orth f x y)).card = 2 := by
    intro y hy
    rw [Finset.mem_inter] at hy
    have hyM1 : y ∉ M₁ := Finset.disjoint_right.mp hd hy.1
    have heq : (M₁ ∩ R f).filter (fun x => Orth f x y) = M₁ ∩ N f y := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, mem_N_iff]
      constructor
      · rintro ⟨⟨hxM1, _⟩, horth⟩; exact ⟨hxM1, orth_symm horth⟩
      · rintro ⟨hxM1, horth⟩
        exact ⟨⟨hxM1, mem_R_of_orth_reg hf h1 hy.2 hyM1 hxM1 (mem_N_iff.mpr horth)⟩, orth_symm horth⟩
    rw [heq, card_tr_inter_N hf h1 hyM1]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hcnt
  omega

lemma card_inter_R_eq_of_inter_nonempty {M₁ M₂ : Finset P} (h1 : tr f M₁) (h2 : tr f M₂)
    (hne : M₁ ≠ M₂) (hi : (M₁ ∩ M₂).Nonempty) : (M₁ ∩ R f).card = (M₂ ∩ R f).card := by
  obtain ⟨x₀, hx0⟩ := hi
  rw [Finset.mem_inter] at hx0
  have hinter_eq : M₁ ∩ M₂ = {x₀} := by
    have hle := card_tr_inter_le_one hf h1 h2 hne
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_contra hzx
      have hsub : ({x₀, z} : Finset P) ⊆ M₁ ∩ M₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp_all
      have hp := Finset.card_pair (Ne.symm (Finset.mem_singleton.not.mp hzx))
      have hc := Finset.card_le_card hsub
      omega
    · rw [Finset.card_singleton]
      exact Nat.one_le_iff_ne_zero.mpr (Finset.Nonempty.ne_empty ⟨x₀, Finset.mem_inter.mpr hx0⟩ |> fun h => Finset.card_ne_zero.mpr ⟨x₀, Finset.mem_inter.mpr hx0⟩)
  have hx0R : x₀ ∈ R f := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Reg]
    have ha : M₁ ∈ Tx f x₀ := (mem_Tx_iff f x₀ M₁).mpr ⟨h1, hx0.1⟩
    have hb : M₂ ∈ Tx f x₀ := (mem_Tx_iff f x₀ M₂).mpr ⟨h2, hx0.2⟩
    have hsub : ({M₁, M₂} : Finset (Finset P)) ⊆ Tx f x₀ := by
      intro M hM; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl <;> assumption
    calc 2 = ({M₁, M₂} : Finset (Finset P)).card := (Finset.card_pair hne).symm
      _ ≤ (Tx f x₀).card := Finset.card_le_card hsub
  have hcnt := double_count ((M₁ ∩ R f).erase x₀) ((M₂ ∩ R f).erase x₀) (Orth f)
  have hleft : ∀ x ∈ (M₁ ∩ R f).erase x₀,
      (((M₂ ∩ R f).erase x₀).filter (fun y => Orth f x y)).card = 1 := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_inter] at hx
    have hxM2 : x ∉ M₂ := by
      intro hx2
      have hmem : x ∈ ({x₀} : Finset P) := hinter_eq ▸ Finset.mem_inter.mpr ⟨hx.2.1, hx2⟩
      exact hx.1 (Finset.mem_singleton.mp hmem)
    have heq : ((M₂ ∩ R f).erase x₀).filter (fun y => Orth f x y) = (M₂ ∩ N f x).erase x₀ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_N_iff]
      constructor
      · rintro ⟨⟨hyne, hyM2, _⟩, horth⟩; exact ⟨hyne, hyM2, horth⟩
      · rintro ⟨hyne, hyM2, horth⟩
        exact ⟨⟨hyne, hyM2, mem_R_of_orth_reg hf h2 hx.2.2 hxM2 hyM2 (mem_N_iff.mpr horth)⟩, horth⟩
    have hx0in : x₀ ∈ M₂ ∩ N f x :=
      Finset.mem_inter.mpr ⟨hx0.2, mem_N_iff.mpr (orth_of_mem_tr h1 hx.2.1 hx0.1 hx.1)⟩
    rw [heq, Finset.card_erase_of_mem hx0in, card_tr_inter_N hf h2 hxM2]
  have hright : ∀ y ∈ (M₂ ∩ R f).erase x₀,
      (((M₁ ∩ R f).erase x₀).filter (fun x => Orth f x y)).card = 1 := by
    intro y hy
    rw [Finset.mem_erase, Finset.mem_inter] at hy
    have hyM1 : y ∉ M₁ := by
      intro hy1
      have hmem : y ∈ ({x₀} : Finset P) := hinter_eq ▸ Finset.mem_inter.mpr ⟨hy1, hy.2.1⟩
      exact hy.1 (Finset.mem_singleton.mp hmem)
    have heq : ((M₁ ∩ R f).erase x₀).filter (fun x => Orth f x y) = (M₁ ∩ N f y).erase x₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_N_iff]
      constructor
      · rintro ⟨⟨hxne, hxM1, _⟩, horth⟩; exact ⟨hxne, hxM1, orth_symm horth⟩
      · rintro ⟨hxne, hxM1, horth⟩
        exact ⟨⟨hxne, hxM1, mem_R_of_orth_reg hf h1 hy.2.2 hyM1 hxM1 (mem_N_iff.mpr horth)⟩, orth_symm horth⟩
    have hx0in : x₀ ∈ M₁ ∩ N f y :=
      Finset.mem_inter.mpr ⟨hx0.1, mem_N_iff.mpr (orth_of_mem_tr h2 hy.2.1 hx0.2 hy.1)⟩
    rw [heq, Finset.card_erase_of_mem hx0in, card_tr_inter_N hf h1 hyM1]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hcnt
  have he1 : ((M₁ ∩ R f).erase x₀).card + 1 = (M₁ ∩ R f).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx0.1, hx0R⟩)]
    have hpos : 0 < (M₁ ∩ R f).card := Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr ⟨hx0.1, hx0R⟩⟩
    omega
  have he2 : ((M₂ ∩ R f).erase x₀).card + 1 = (M₂ ∩ R f).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx0.2, hx0R⟩)]
    have hpos : 0 < (M₂ ∩ R f).card := Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr ⟨hx0.2, hx0R⟩⟩
    omega
  omega

lemma card_inter_R_eq {L M : Finset P} (hL : tr f L) (hM : tr f M) :
    (M ∩ R f).card = (L ∩ R f).card := by
  by_cases hLM : M = L
  · rw [hLM]
  · by_cases hd : Disjoint M L
    · exact card_inter_R_eq_of_disjoint hf hM hL hd
    · rw [Finset.not_disjoint_iff_nonempty_inter] at hd
      exact card_inter_R_eq_of_inter_nonempty hf hM hL hLM hd

lemma card_R_eq_sq {L : Finset P} (hL : tr f L) :
    (R f).card = (L ∩ R f).card * (L ∩ R f).card := by
  set t := (L ∩ R f).card
  have hcnt := double_count (L ∩ R f) (R f \ L) (Orth f)
  have hleft : ∀ x ∈ L ∩ R f,
      ((R f \ L).filter (fun z => Orth f x z)).card = 2 * (t - 1) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    have hxReg : Reg f x := (Finset.mem_filter.mp hx.2).2
    have hL_tx : L ∈ Tx f x := (mem_Tx_iff f x L).mpr ⟨hL, hx.1⟩
    have heq : (R f \ L).filter (fun z => Orth f x z) =
        ((Tx f x).erase L).biUnion (fun M => (M ∩ R f).erase x) := by
      ext z
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hzR, hzL⟩, horth⟩
        obtain ⟨M, hMTx, hzM⟩ := exists_tr_of_reg_of_orth hf hxReg (mem_N_iff.mpr horth)
        have hML : M ≠ L := fun h => hzL (h ▸ hzM)
        refine ⟨M, Finset.mem_erase.mpr ⟨hML, hMTx⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr ⟨hzM, hzR⟩⟩⟩
        exact (orth_ne horth).symm
      · rintro ⟨M, hM, hz⟩
        rw [Finset.mem_erase] at hM hz
        rcases hz with ⟨hzne, hzint⟩
        rw [Finset.mem_inter] at hzint
        rw [mem_Tx_iff] at hM
        have hzL : z ∉ L := by
          intro hzL'
          have hle := card_tr_inter_le_one hf hL hM.2.1 hM.1.symm
          have hsub : ({x, z} : Finset P) ⊆ L ∩ M := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hx.1, hM.2.2⟩
            · exact Finset.mem_inter.mpr ⟨hzL', hzint.1⟩
          have hp := Finset.card_pair hzne.symm
          have hc := Finset.card_le_card hsub
          omega
        exact ⟨⟨hzint.2, hzL⟩, orth_of_mem_tr hM.2.1 hM.2.2 hzint.1 hzne.symm⟩
    have hdisj : Set.PairwiseDisjoint (((Tx f x).erase L) : Set (Finset P))
        (fun M => (M ∩ R f).erase x) := by
      intro M₁ h1 M₂ h2 hne
      rw [Finset.mem_coe, Finset.mem_erase, mem_Tx_iff] at h1 h2
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_erase, Finset.mem_inter] at hz1 hz2
      have hle := card_tr_inter_le_one hf h1.2.1 h2.2.1 hne
      have hsub : ({x, z} : Finset P) ⊆ M₁ ∩ M₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1.2.2, h2.2.2⟩
        · exact Finset.mem_inter.mpr ⟨hz1.2.1, hz2.2.1⟩
      have hp := Finset.card_pair hz1.1.symm
      have hc := Finset.card_le_card hsub
      omega
    rw [heq, Finset.card_biUnion hdisj]
    have hterm : ∀ M ∈ (Tx f x).erase L, ((M ∩ R f).erase x).card = t - 1 := by
      intro M hM
      rw [Finset.mem_erase, mem_Tx_iff] at hM
      have hxMR : x ∈ M ∩ R f := Finset.mem_inter.mpr ⟨hM.2.2, hx.2⟩
      rw [Finset.card_erase_of_mem hxMR, card_inter_R_eq hf hL hM.2.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hL_tx,
      card_Tx_of_reg hf hxReg, smul_eq_mul]
  have hright : ∀ z ∈ R f \ L, ((L ∩ R f).filter (fun x => Orth f x z)).card = 2 := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    have heq : (L ∩ R f).filter (fun x => Orth f x z) = L ∩ N f z := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, mem_N_iff]
      constructor
      · rintro ⟨⟨hxL, _⟩, horth⟩; exact ⟨hxL, orth_symm horth⟩
      · rintro ⟨hxL, horth⟩
        exact ⟨⟨hxL, mem_R_of_orth_reg hf hL hz.1 hz.2 hxL (mem_N_iff.mpr horth)⟩, orth_symm horth⟩
    rw [heq, card_tr_inter_N hf hL hz.2]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hcnt
  have hsdiff : (R f \ L).card = t * (t - 1) := by
    change t * (2 * (t - 1)) = (R f \ L).card * 2 at hcnt
    have hcnt' : 2 * (t * (t - 1)) = 2 * (R f \ L).card := by
      calc 2 * (t * (t - 1)) = t * (2 * (t - 1)) := by ring
        _ = (R f \ L).card * 2 := hcnt
        _ = 2 * (R f \ L).card := by ring
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcnt').symm
  have hsum := card_sdiff_add_card_inter_self (R f) L
  rw [hsdiff, Finset.inter_comm] at hsum
  change t * (t - 1) + t = (R f).card at hsum
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · rw [ht0] at hsum ⊢; simpa using hsum.symm
  · have hm : t * (t - 1) + t = t * t := by
      zify [htpos]
      ring
    omega

lemma card_T_eq_three_mul {L : Finset P} (hL : tr f L) (ht : 0 < (L ∩ R f).card) :
    (T f).card = 3 * (L ∩ R f).card := by
  have hleft : ∀ x ∈ R f, (Tx f x).card = 3 := fun x hx =>
    card_Tx_of_reg hf (Finset.mem_filter.mp hx).2
  have hright : ∀ M ∈ T f, (M ∩ R f).card = (L ∩ R f).card := fun M hM =>
    card_inter_R_eq hf hL ((mem_T_iff f M).mp hM)
  have hcnt : ∑ x ∈ R f, (Tx f x).card = ∑ M ∈ T f, (M ∩ R f).card := by
    have hL' : ∑ x ∈ R f, (Tx f x).card = ∑ x ∈ R f, ∑ M ∈ T f, if x ∈ M then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Tx, Finset.card_filter]
    have hR' : ∑ M ∈ T f, (M ∩ R f).card = ∑ M ∈ T f, ∑ x ∈ R f, if x ∈ M then 1 else 0 := by
      refine Finset.sum_congr rfl fun M _ => ?_
      have heq : M ∩ R f = (R f).filter (fun x => x ∈ M) := by ext x; simp [and_comm]
      rw [heq, Finset.card_filter]
    rw [hL', hR', Finset.sum_comm]
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, card_R_eq_sq hf hL] at hcnt
  exact Nat.eq_of_mul_eq_mul_right ht (hcnt.symm.trans (by ring))

lemma card_L_inter_R_eq_twelve {L S : Finset P} (hL : tr f L) (hSL : S ⊆ L) (hSc : S.card = 7)
    (hS : ∀ x ∈ S, ∃ M, tr f M ∧ M ≠ L ∧ x ∈ M) :
    (L ∩ R f).card = 12 := by
  set t := (L ∩ R f).card
  have hSR : S ⊆ L ∩ R f := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨hSL hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨M, hM, hML, hxM⟩ := hS x hx
    have hsub : ({L, M} : Finset (Finset P)) ⊆ Tx f x := by
      intro Z hZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl
      · exact (mem_Tx_iff f x _).mpr ⟨hL, hSL hx⟩
      · exact (mem_Tx_iff f x _).mpr ⟨hM, hxM⟩
    calc 2 = ({L, M} : Finset (Finset P)).card := (Finset.card_pair hML.symm).symm
      _ ≤ (Tx f x).card := Finset.card_le_card hsub
  have ht7 : 7 ≤ t := by simpa [t, hSc] using Finset.card_le_card hSR
  have ht12 : t ≤ 12 := by
    simpa [t, hL.1] using Finset.card_le_card (Finset.inter_subset_left (s₁ := L) (s₂ := R f))
  have hdisj : Set.PairwiseDisjoint (T f : Set (Finset P)) (fun M => M \ R f) := by
    intro M₁ h1 M₂ h2 hne
    rw [Finset.mem_coe, mem_T_iff] at h1 h2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_sdiff] at hy1 hy2
    apply hy1.2
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Reg]
    have hsub : ({M₁, M₂} : Finset (Finset P)) ⊆ Tx f y := by
      intro Z hZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl
      · exact (mem_Tx_iff f y _).mpr ⟨h1, hy1.1⟩
      · exact (mem_Tx_iff f y _).mpr ⟨h2, hy2.1⟩
    calc 2 = ({M₁, M₂} : Finset (Finset P)).card := (Finset.card_pair hne).symm
      _ ≤ (Tx f y).card := Finset.card_le_card hsub
  have hsub : (T f).biUnion (fun M => M \ R f) ⊆ Finset.univ \ R f := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨M, _, hyM⟩ := hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hyM).2⟩
  have hcard_bi : ((T f).biUnion (fun M => M \ R f)).card = 3 * t * (12 - t) := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ M ∈ T f, (M \ R f).card = 12 - t := by
      intro M hM
      have hM' := (mem_T_iff f M).mp hM
      have hs := card_sdiff_add_card_inter_self M (R f)
      rw [hM'.1, card_inter_R_eq hf hL hM'] at hs
      change (M \ R f).card + t = 12 at hs
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_T_eq_three_mul hf hL (by omega)]
  have hcard_compl : (Finset.univ \ R f).card = 144 - t * t := by
    have hs := card_sdiff_add_card_inter_self (Finset.univ : Finset P) (R f)
    rw [Finset.univ_inter, card_P_univ, card_R_eq_sq hf hL] at hs
    change (Finset.univ \ R f).card + t * t = 144 at hs
    omega
  have hineq := Finset.card_le_card hsub
  rw [hcard_bi, hcard_compl] at hineq
  interval_cases t <;> omega

noncomputable def Par (f : Fin 10 → P → Fin 12) (L : Finset P) : Finset (Finset P) :=
  (T f).filter (fun M => M = L ∨ Disjoint M L)

lemma card_Par {L : Finset P} (hL : tr f L) (hTcard : (T f).card = 36)
    (hall_reg : ∀ x : P, Reg f x) : (Par f L).card = 12 := by
  have hL_T : L ∈ T f := (mem_T_iff f L).mpr hL
  have hSdiff_eq : T f \ Par f L = L.biUnion (fun x => (Tx f x).erase L) := by
    ext M
    simp only [Finset.mem_sdiff, Par, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Tx]
    constructor
    · rintro ⟨hMT, hnot⟩
      have hne : M ≠ L := fun h => hnot ⟨hMT, Or.inl h⟩
      have hndisj : ¬ Disjoint M L := fun hd => hnot ⟨hMT, Or.inr hd⟩
      obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp hndisj
      exact ⟨x, hx.2, hne, ⟨hMT, hx.1⟩⟩
    · rintro ⟨x, hxL, hML, hMT, hxM⟩
      refine ⟨hMT, fun ⟨_, hc⟩ => ?_⟩
      rcases hc with rfl | hd
      · exact hML rfl
      · exact Finset.disjoint_left.mp hd hxM hxL
  have hdisj_L : Set.PairwiseDisjoint (L : Set P) (fun x => (Tx f x).erase L) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hMx hMy
    rw [Finset.mem_erase, mem_Tx_iff] at hMx hMy
    have hle := card_tr_inter_le_one hf hL hMx.2.1 hMx.1.symm
    have hsub : ({x, y} : Finset P) ⊆ L ∩ M := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx, hMx.2.2⟩
      · exact Finset.mem_inter.mpr ⟨hy, hMy.2.2⟩
    have hp := Finset.card_pair hxy
    have hc := Finset.card_le_card hsub
    omega
  have hSdiff_card : (T f \ Par f L).card = 24 := by
    rw [hSdiff_eq, Finset.card_biUnion hdisj_L]
    have hterm : ∀ x ∈ L, ((Tx f x).erase L).card = 2 := by
      intro x hx
      have hLx : L ∈ Tx f x := Finset.mem_filter.mpr ⟨hL_T, hx⟩
      rw [Finset.card_erase_of_mem hLx, card_Tx_of_reg hf (hall_reg x)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hL.1]
  have hsub : Par f L ⊆ T f := Finset.filter_subset _ _
  have hsum := Finset.card_union_of_disjoint (disjoint_sdiff_self_left : Disjoint (T f \ Par f L) (Par f L))
  rw [Finset.sdiff_union_of_subset hsub, hTcard, hSdiff_card] at hsum
  omega

lemma Par_pairwiseDisjoint {L : Finset P} (hL : tr f L) (hall_reg : ∀ x : P, Reg f x) :
    Set.PairwiseDisjoint (Par f L : Set (Finset P)) id := by
  intro M₁ h1 M₂ h2 hne
  rw [Finset.mem_coe, Par, Finset.mem_filter] at h1 h2
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hM1L : M₁ ≠ L := by
    rintro rfl
    rcases h2.2 with rfl | hd
    · exact hne rfl
    · exact Finset.disjoint_right.mp hd hz1 hz2
  have hM2L : M₂ ≠ L := by
    rintro rfl
    rcases h1.2 with rfl | hd
    · exact hne rfl
    · exact Finset.disjoint_right.mp hd hz2 hz1
  have hd1 : Disjoint M₁ L := h1.2.resolve_left hM1L
  have hzL : z ∉ L := Finset.disjoint_left.mp hd1 hz1
  have hM1T : M₁ ∈ Tx f z := Finset.mem_filter.mpr ⟨h1.1, hz1⟩
  have hM2T : M₂ ∈ Tx f z := Finset.mem_filter.mpr ⟨h2.1, hz2⟩
  have hrem_card : (((Tx f z).erase M₁).erase M₂).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hM2T⟩),
      Finset.card_erase_of_mem hM1T, card_Tx_of_reg hf (hall_reg z)]
  obtain ⟨M₃, hM3⟩ := Finset.card_pos.mp (by omega : 0 < (((Tx f z).erase M₁).erase M₂).card)
  have hM3' := hM3
  rw [Finset.mem_erase, Finset.mem_erase, mem_Tx_iff] at hM3'
  have hsub_M3 : L ∩ N f z ⊆ M₃ := by
    intro w hw
    rw [Finset.mem_inter] at hw
    have hwbi : w ∈ (Tx f z).biUnion (fun M => M.erase z) := by
      rw [biUnion_Tx_eq_N_of_reg hf (hall_reg z)]
      exact hw.2
    rw [Finset.mem_biUnion] at hwbi
    obtain ⟨M, hMTx, hwM⟩ := hwbi
    have hMM1 : M ≠ M₁ := by
      rintro rfl
      exact Finset.disjoint_left.mp hd1 (Finset.mem_of_mem_erase hwM) hw.1
    have hd2 : Disjoint M₂ L := h2.2.resolve_left hM2L
    have hMM2 : M ≠ M₂ := by
      rintro rfl
      exact Finset.disjoint_left.mp hd2 (Finset.mem_of_mem_erase hwM) hw.1
    have hMrem : M ∈ ((Tx f z).erase M₁).erase M₂ :=
      Finset.mem_erase.mpr ⟨hMM2, Finset.mem_erase.mpr ⟨hMM1, hMTx⟩⟩
    have hMM3 : M = M₃ := by
      by_contra hne3
      have hsub2 : ({M, M₃} : Finset (Finset P)) ⊆ ((Tx f z).erase M₁).erase M₂ := by
        intro Z hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl <;> assumption
      have hp := Finset.card_pair hne3
      have hc := Finset.card_le_card hsub2
      omega
    exact hMM3 ▸ Finset.mem_of_mem_erase hwM
  have hinter_ge : 2 ≤ (L ∩ M₃).card := by
    calc 2 = (L ∩ N f z).card := (card_tr_inter_N hf hL hzL).symm
      _ ≤ (L ∩ M₃).card := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub_M3)
  have hLM3 : M₃ = L := by
    by_contra hneL
    have hle := card_tr_inter_le_one hf hL hM3'.2.2.1 (Ne.symm hneL)
    omega
  exact hzL (hLM3 ▸ hM3'.2.2.2)

lemma exists_injection_of_witness {L S : Finset P} (hL : tr f L) (hSL : S ⊆ L) (hSc : S.card = 7)
    (hS : ∀ x ∈ S, ∃ M, tr f M ∧ M ≠ L ∧ x ∈ M) :
    ∃ r : P → Fin 12, ∀ i : Fin 10, Function.Injective (fun x => (f i x, r x)) := by
  have ht12 := card_L_inter_R_eq_twelve hf hL hSL hSc hS
  have hRcard : (R f).card = 144 := by
    rw [card_R_eq_sq hf hL, ht12]
  have hR_univ : R f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [card_P_univ, hRcard]
  have hTcard : (T f).card = 36 := by
    rw [card_T_eq_three_mul hf hL (by omega), ht12]
  have hall_reg : ∀ x : P, Reg f x := by
    intro x
    have hx : x ∈ R f := hR_univ ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  have hPar_card : (Par f L).card = 12 := card_Par hf hL hTcard hall_reg
  have hPar_disj : Set.PairwiseDisjoint (Par f L : Set (Finset P)) id :=
    Par_pairwiseDisjoint hf hL hall_reg
  have hPar_bi_card : ((Par f L).biUnion id).card = 144 := by
    rw [Finset.card_biUnion hPar_disj]
    have hterm : ∀ M ∈ Par f L, (id M).card = 12 := by
      intro M hM
      exact ((mem_T_iff f M).mp (Finset.mem_filter.mp hM).1).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hPar_card]
  have hPar_univ : (Par f L).biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [card_P_univ, hPar_bi_card]
  have hcov : ∀ x : P, ∃ M ∈ Par f L, x ∈ M := by
    intro x
    have hx : x ∈ (Par f L).biUnion id := by rw [hPar_univ]; exact Finset.mem_univ x
    rw [Finset.mem_biUnion] at hx
    exact hx
  let e : ↥(Par f L) ≃ Fin 12 := Fintype.equivFinOfCardEq ((Fintype.card_coe (Par f L)).trans hPar_card)
  let r : P → Fin 12 := fun x => e ⟨Classical.choose (hcov x), (Classical.choose_spec (hcov x)).1⟩
  refine ⟨r, ?_⟩
  intro i x y hxy
  have hfx : f i x = f i y := congrArg Prod.fst hxy
  have hrx : r x = r y := congrArg Prod.snd hxy
  have hMeq : (⟨Classical.choose (hcov x), (Classical.choose_spec (hcov x)).1⟩ : ↥(Par f L)) =
      ⟨Classical.choose (hcov y), (Classical.choose_spec (hcov y)).1⟩ := e.injective hrx
  have hM : Classical.choose (hcov x) = Classical.choose (hcov y) := congrArg Subtype.val hMeq
  have hxM : x ∈ Classical.choose (hcov x) := (Classical.choose_spec (hcov x)).2
  have hyM : y ∈ Classical.choose (hcov x) := hM ▸ (Classical.choose_spec (hcov y)).2
  have hMT : tr f (Classical.choose (hcov x)) :=
    (mem_T_iff f _).mp (Finset.mem_filter.mp (Classical.choose_spec (hcov x)).1).1
  exact hMT.2 i hxM hyM hfx

end Net

end Erdos723Eq12H2

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1.H2 := by
  intro f hf
  dsimp only
  intro L S hL hSL hSc hS
  exact Erdos723Eq12H2.exists_injection_of_witness hf hL hSL hSc hS
