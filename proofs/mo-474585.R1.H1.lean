import OMAReductions.R_mo_474585_R1

namespace OMA_mo_474585_R1_H1

open OMA.S_mo_474585

abbrev U := Fml 1 (fun _ => 1)

section Syntax

def IsQF : U → Prop
  | .fls => True
  | .eq _ _ => True
  | .rel _ _ => True
  | .imp φ ψ => IsQF φ ∧ IsQF ψ
  | .all _ => False

def IsPrenexUniv : U → Prop
  | .all φ => IsPrenexUniv φ
  | φ => IsQF φ

def Φ : Set U := {φ | φ.IsSentence ∧ IsPrenexUniv φ}

def neg (φ : U) : U := .imp φ .fls
def truth : U := .imp .fls .fls
def conj (φ ψ : U) : U := neg (.imp φ (neg ψ))

def conjList : List U → U
  | [] => truth
  | φ :: rest => conj φ (conjList rest)

def impList (hyps : List U) (concl : U) : U :=
  hyps.foldr .imp concl

def allN : ℕ → U → U
  | 0, φ => φ
  | n + 1, φ => .all (allN n φ)

def predAt (i : ℕ) : U := .rel 0 (fun _ => i)

def distinctHyps (m : ℕ) : List U :=
  (List.range m).flatMap fun j => (List.range j).map fun i => neg (.eq i j)

def posHyps (a : ℕ) : List U :=
  (List.range a).map predAt

def negHyps (a b : ℕ) : List U :=
  (List.range b).map fun j => neg (predAt (a + j))

def forbidBody (a b : ℕ) : U :=
  impList (distinctHyps (a + b) ++ posHyps a ++ negHyps a b) .fls

lemma isPrenexUniv_of_isQF {φ : U} (h : IsQF φ) : IsPrenexUniv φ := by
  cases φ with
  | fls => trivial
  | eq _ _ => trivial
  | rel _ _ => trivial
  | imp _ _ => exact h
  | all _ => cases h

lemma isQF_conj {φ ψ : U} (hφ : IsQF φ) (hψ : IsQF ψ) : IsQF (conj φ ψ) := by
  simp [conj, neg, IsQF, hφ, hψ]

lemma isQF_conjList {l : List U} (hl : ∀ φ ∈ l, IsQF φ) : IsQF (conjList l) := by
  induction l with
  | nil => simp [conjList, truth, IsQF]
  | cons φ rest ih =>
    exact isQF_conj (hl φ List.mem_cons_self) (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

lemma isQF_impList {hyps : List U} {concl : U} (hh : ∀ φ ∈ hyps, IsQF φ) (hc : IsQF concl) :
    IsQF (impList hyps concl) := by
  induction hyps with
  | nil => exact hc
  | cons φ rest ih =>
    exact ⟨hh φ List.mem_cons_self, ih fun ψ hψ => hh ψ (List.mem_cons_of_mem _ hψ)⟩

lemma isQF_forbidBody (a b : ℕ) : IsQF (forbidBody a b) := by
  refine isQF_impList (fun φ hφ => ?_) trivial
  simp only [List.mem_append, distinctHyps, posHyps, negHyps, List.mem_flatMap,
    List.mem_map, List.mem_range] at hφ
  rcases hφ with (⟨j, _, i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
    simp [neg, predAt, IsQF]

lemma isPrenexUniv_allN {n : ℕ} {φ : U} (h : IsPrenexUniv φ) : IsPrenexUniv (allN n φ) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

lemma exists_allN_of_isPrenexUniv {φ : U} (h : IsPrenexUniv φ) :
    ∃ d : ℕ, ∃ χ : U, IsQF χ ∧ φ = allN d χ := by
  induction φ with
  | all ψ ih =>
    obtain ⟨d, χ, hχ, rfl⟩ := ih h
    exact ⟨d + 1, χ, hχ, rfl⟩
  | fls => exact ⟨0, .fls, trivial, rfl⟩
  | eq i j => exact ⟨0, .eq i j, trivial, rfl⟩
  | rel r v => exact ⟨0, .rel r v, trivial, rfl⟩
  | imp α β _ _ => exact ⟨0, .imp α β, h, rfl⟩

lemma freeBelow_mono {φ : U} {m n : ℕ} (hmn : m ≤ n) (h : φ.FreeBelow m) : φ.FreeBelow n := by
  induction φ generalizing m n with
  | fls => trivial
  | eq i j => exact ⟨lt_of_lt_of_le h.1 hmn, lt_of_lt_of_le h.2 hmn⟩
  | rel r v => exact fun a => lt_of_lt_of_le (h a) hmn
  | imp α β ihα ihβ => exact ⟨ihα hmn h.1, ihβ hmn h.2⟩
  | all α ih => exact ih (Nat.add_le_add_right hmn 1) h

lemma freeBelow_allN_iff (d m : ℕ) (φ : U) :
    (allN d φ).FreeBelow m ↔ φ.FreeBelow (m + d) := by
  induction d generalizing m with
  | zero => simp [allN]
  | succ d ih =>
    change (allN d φ).FreeBelow (m + 1) ↔ _
    rw [ih (m + 1), Nat.add_assoc, Nat.add_comm 1 d]

lemma code_allN (d : ℕ) (φ : U) :
    (allN d φ).code = ((Nat.pair 4)^[d]) φ.code := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change Nat.pair 4 (allN d φ).code = _
    rw [ih]

lemma freeBelow_conj {φ ψ : U} {n : ℕ} (hφ : φ.FreeBelow n) (hψ : ψ.FreeBelow n) :
    (conj φ ψ).FreeBelow n := by
  simp [conj, neg, Fml.FreeBelow, hφ, hψ]

lemma freeBelow_conjList {l : List U} {n : ℕ} (hl : ∀ φ ∈ l, φ.FreeBelow n) :
    (conjList l).FreeBelow n := by
  induction l with
  | nil => simp [conjList, truth, Fml.FreeBelow]
  | cons φ rest ih =>
    exact freeBelow_conj (hl φ List.mem_cons_self) (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

lemma freeBelow_impList {hyps : List U} {concl : U} {n : ℕ}
    (hh : ∀ φ ∈ hyps, φ.FreeBelow n) (hc : concl.FreeBelow n) :
    (impList hyps concl).FreeBelow n := by
  induction hyps with
  | nil => exact hc
  | cons φ rest ih =>
    exact ⟨hh φ List.mem_cons_self, ih fun ψ hψ => hh ψ (List.mem_cons_of_mem _ hψ)⟩

lemma freeBelow_forbidBody {a b N : ℕ} (hN : a + b ≤ N) : (forbidBody a b).FreeBelow N := by
  refine freeBelow_impList (fun φ hφ => ?_) trivial
  simp only [List.mem_append, distinctHyps, posHyps, negHyps, List.mem_flatMap,
    List.mem_map, List.mem_range] at hφ
  rcases hφ with (⟨j, hj, i, hij, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
  · refine ⟨⟨?_, ?_⟩, trivial⟩ <;> omega
  · intro _
    change i < N
    omega
  · refine ⟨fun _ => ?_, trivial⟩
    change a + j < N
    omega

end Syntax

section Soundness

lemma sat_of_embedding_qf {A B : Type} (I : Interp (fun _ : Fin 1 => 1) A)
    (J : Interp (fun _ : Fin 1 => 1) B) {f : B → A} (hf : Function.Injective f)
    (hrel : ∀ (r : Fin 1) (v : Fin 1 → B), J r v ↔ I r (f ∘ v))
    {φ : U} (hqf : IsQF φ) (e : ℕ → B) :
    φ.Sat J e ↔ φ.Sat I (f ∘ e) := by
  induction φ with
  | fls => simp [Fml.Sat]
  | eq i j => simp only [Fml.Sat, Function.comp_apply, hf.eq_iff]
  | rel r v => exact hrel r (fun a => e (v a))
  | imp α β ihα ihβ =>
    simp only [Fml.Sat, ihα hqf.1, ihβ hqf.2]
  | all _ => cases hqf

lemma sat_of_embedding_univ {A B : Type} (I : Interp (fun _ : Fin 1 => 1) A)
    (J : Interp (fun _ : Fin 1 => 1) B) {f : B → A} (hf : Function.Injective f)
    (hrel : ∀ (r : Fin 1) (v : Fin 1 → B), J r v ↔ I r (f ∘ v))
    {φ : U} (huniv : IsPrenexUniv φ) (e : ℕ → B) :
    φ.Sat I (f ∘ e) → φ.Sat J e := by
  induction φ generalizing e with
  | all α ih =>
    intro hsat y
    have hsub : (f ∘ fun n : ℕ => Nat.casesOn n y e) =
        fun n : ℕ => Nat.casesOn n (f y) (f ∘ e) := by
      funext n
      cases n <;> rfl
    have := hsat (f y)
    rw [← hsub] at this
    exact ih huniv (fun n => Nat.casesOn n y e) this
  | fls => exact (sat_of_embedding_qf I J hf hrel huniv e).mpr
  | eq i j => exact (sat_of_embedding_qf I J hf hrel huniv e).mpr
  | rel r v => exact (sat_of_embedding_qf I J hf hrel huniv e).mpr
  | imp α β _ _ => exact (sat_of_embedding_qf I J hf hrel huniv e).mpr

lemma preservedFin_of_mem {φ : U} (hφ : φ ∈ Φ) : φ.PreservedFin := by
  intro A B _ _ _ _ I J f hf hrel hI e
  exact sat_of_embedding_univ I J hf hrel hφ.2 e (hI (f ∘ e))

end Soundness

section Completeness

lemma sat_of_equiv {M₁ M₂ : Type} (e : M₁ ≃ M₂)
    (I₁ : Interp (fun _ : Fin 1 => 1) M₁) (I₂ : Interp (fun _ : Fin 1 => 1) M₂)
    (hrel : ∀ (r : Fin 1) (v : Fin 1 → M₁), I₁ r v ↔ I₂ r (e ∘ v))
    (φ : U) (ρ : ℕ → M₁) :
    φ.Sat I₁ ρ ↔ φ.Sat I₂ (e ∘ ρ) := by
  induction φ generalizing ρ with
  | fls => rfl
  | eq i j => simp only [Fml.Sat, Function.comp_apply, e.apply_eq_iff_eq]
  | rel r v => exact hrel r (fun a => ρ (v a))
  | imp α β ihα ihβ => simp only [Fml.Sat, ihα ρ, ihβ ρ]
  | all α ih =>
    simp only [Fml.Sat]
    refine e.forall_congr fun x => ?_
    rw [ih]
    have hcomp : (e ∘ fun n : ℕ => Nat.casesOn n x ρ) =
        fun n : ℕ => Nat.casesOn n (e x) (e ∘ ρ) := by
      funext n
      cases n <;> rfl
    rw [hcomp]

lemma models_of_equiv {M₁ M₂ : Type} (e : M₁ ≃ M₂)
    (I₁ : Interp (fun _ : Fin 1 => 1) M₁) (I₂ : Interp (fun _ : Fin 1 => 1) M₂)
    (hrel : ∀ (r : Fin 1) (v : Fin 1 → M₁), I₁ r v ↔ I₂ r (e ∘ v))
    (φ : U) :
    φ.Models I₁ ↔ φ.Models I₂ := by
  constructor
  · intro h ρ₂
    have h1 := h (e.symm ∘ ρ₂)
    have heq : (e ∘ (e.symm ∘ ρ₂)) = ρ₂ := by
      funext n
      simp
    rw [sat_of_equiv e I₁ I₂ hrel φ (e.symm ∘ ρ₂), heq] at h1
    exact h1
  · intro h ρ₁
    exact (sat_of_equiv e I₁ I₂ hrel φ ρ₁).mpr (h (e ∘ ρ₁))

def canonInterp (p q : ℕ) : Interp (fun _ : Fin 1 => 1) (Fin p ⊕ Fin q) :=
  fun _ v => (v 0).isLeft

lemma exists_canon_equiv {M : Type} [Finite M] [Nonempty M]
    (I : Interp (fun _ : Fin 1 => 1) M) :
    ∃ (p q : ℕ) (e : M ≃ Fin p ⊕ Fin q),
      0 < p + q ∧
      ∀ (r : Fin 1) (v : Fin 1 → M), I r v ↔ canonInterp p q r (e ∘ v) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  let P : M → Prop := fun x => I 0 (fun _ => x)
  let p := Fintype.card {x : M // P x}
  let q := Fintype.card {x : M // ¬ P x}
  let e : M ≃ Fin p ⊕ Fin q :=
    (Equiv.sumCompl P).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  refine ⟨p, q, e, ?_, fun r v => ?_⟩
  · have hpos : 0 < Fintype.card M := Fintype.card_pos
    have hcard : Fintype.card M = p + q := by
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · have hr : r = 0 := Subsingleton.elim r 0
    have hv : v = fun _ => v 0 := funext fun a => by rw [Subsingleton.elim a 0]
    rw [hr, hv]
    simp only [canonInterp, Function.comp_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply]
    by_cases h : P (v 0)
    · rw [Equiv.sumCompl_symm_apply_of_pos h]
      simp [P] at h ⊢
      exact h
    · rw [Equiv.sumCompl_symm_apply_of_neg h]
      simp [P] at h ⊢
      exact h

lemma dickson_nat_prod (S : Set (ℕ × ℕ)) :
    ∃ F : Finset (ℕ × ℕ), (∀ x ∈ F, x ∈ S) ∧
      ∀ x ∈ S, ∃ y ∈ F, y.1 ≤ x.1 ∧ y.2 ≤ x.2 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, b₀⟩, h0⟩ := hS
    let rowF : Finset (ℕ × ℕ) :=
      (Finset.range a₀).biUnion fun i =>
        if h : ∃ b, (i, b) ∈ S then {(i, Nat.find h)} else ∅
    let colF : Finset (ℕ × ℕ) :=
      (Finset.range b₀).biUnion fun j =>
        if h : ∃ a, (a, j) ∈ S then {(Nat.find h, j)} else ∅
    refine ⟨insert (a₀, b₀) (rowF ∪ colF), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        rowF, colF] at hx
      rcases hx with rfl | (⟨i, _, h⟩ | ⟨j, _, h⟩)
      · exact h0
      · split_ifs at h with hex
        · simp only [Finset.mem_singleton] at h
          subst h
          exact Nat.find_spec hex
        · simp at h
      · split_ifs at h with hex
        · simp only [Finset.mem_singleton] at h
          subst h
          exact Nat.find_spec hex
        · simp at h
    · rintro ⟨a, b⟩ hab
      by_cases ha : a < a₀
      · have hex : ∃ b', (a, b') ∈ S := ⟨b, hab⟩
        refine ⟨(a, Nat.find hex), ?_, le_rfl, Nat.find_min' hex hab⟩
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
          rowF]
        right; left
        refine ⟨a, ha, ?_⟩
        rw [dif_pos hex]
        exact Finset.mem_singleton_self _
      · by_cases hb : b < b₀
        · have hex : ∃ a', (a', b) ∈ S := ⟨a, hab⟩
          refine ⟨(Nat.find hex, b), ?_, Nat.find_min' hex hab, le_rfl⟩
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
            colF]
          right; right
          refine ⟨b, hb, ?_⟩
          rw [dif_pos hex]
          exact Finset.mem_singleton_self _
        · refine ⟨(a₀, b₀), Finset.mem_insert_self _ _, ?_, ?_⟩ <;> omega
  · refine ⟨∅, by simp, fun x hx => False.elim (hS ⟨x, hx⟩)⟩

lemma sat_conjList {M : Type} (I : Interp (fun _ : Fin 1 => 1) M)
    (l : List U) (e : ℕ → M) :
    (conjList l).Sat I e ↔ ∀ φ ∈ l, φ.Sat I e := by
  induction l with
  | nil => simp [conjList, truth, Fml.Sat]
  | cons φ rest ih =>
    simp only [conjList, conj, neg, Fml.Sat, List.mem_cons, forall_eq_or_imp, ih]
    tauto

lemma sat_impList_fls {M : Type} (I : Interp (fun _ : Fin 1 => 1) M)
    (hyps : List U) (e : ℕ → M) :
    (impList hyps .fls).Sat I e ↔ ¬ ∀ φ ∈ hyps, φ.Sat I e := by
  induction hyps with
  | nil => simp [impList, Fml.Sat]
  | cons φ rest ih =>
    simp only [impList, List.foldr_cons, Fml.Sat, List.mem_cons, forall_eq_or_imp] at ih ⊢
    tauto

def extendEnv {M : Type} {N : ℕ} (v : Fin N → M) (e : ℕ → M) (n : ℕ) : M :=
  if h : n < N then v ⟨n, h⟩ else e (n - N)

lemma extendEnv_snoc {M : Type} {N : ℕ} (w : Fin N → M) (x : M) (e : ℕ → M) :
    extendEnv (Fin.snoc w x) e = extendEnv w (fun k => Nat.casesOn k x e) := by
  funext n
  simp only [extendEnv]
  by_cases h1 : n < N
  · have h2 : n < N + 1 := Nat.lt_succ_of_lt h1
    rw [dif_pos h2, dif_pos h1]
    simp [Fin.snoc, h1]
  · by_cases h2 : n < N + 1
    · have hne : n = N := by omega
      subst n
      rw [dif_pos h2, dif_neg h1, Nat.sub_self]
      simp [Fin.snoc]
    · have hsub : n - N = (n - (N + 1)) + 1 := by omega
      rw [dif_neg h2, dif_neg h1, hsub]

lemma sat_allN {M : Type} (I : Interp (fun _ : Fin 1 => 1) M)
    (N : ℕ) (χ : U) (e : ℕ → M) :
    (allN N χ).Sat I e ↔ ∀ v : Fin N → M, χ.Sat I (extendEnv v e) := by
  induction N generalizing e with
  | zero =>
    simp only [allN]
    constructor
    · intro h v
      convert h using 2
      funext n
      simp [extendEnv]
    · intro h
      convert h Fin.elim0 using 2
      funext n
      simp [extendEnv]
  | succ N ih =>
    simp only [allN, Fml.Sat, ih]
    constructor
    · intro h v
      have hv : v = Fin.snoc (Fin.init v) (v (Fin.last N)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init]
      rw [hv, extendEnv_snoc]
      exact h (v (Fin.last N)) (Fin.init v)
    · intro h x w
      rw [← extendEnv_snoc]
      exact h (Fin.snoc w x)

lemma sat_forbidBody_iff {M : Type} [Finite M] [Nonempty M]
    (I : Interp (fun _ : Fin 1 => 1) M) {a b N : ℕ} (hN : a + b ≤ N) (e : ℕ → M) :
    (∀ v : Fin N → M, (forbidBody a b).Sat I (extendEnv v e)) ↔
      ¬ (a ≤ Nat.card {x : M // I 0 (fun _ => x)} ∧
         b ≤ Nat.card {x : M // ¬ I 0 (fun _ => x)}) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  simp only [forbidBody, sat_impList_fls]
  have hyp_iff (v : Fin N → M) :
      (∀ φ ∈ distinctHyps (a + b) ++ posHyps a ++ negHyps a b, φ.Sat I (extendEnv v e)) ↔
      (Function.Injective (fun i : Fin (a + b) => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hN⟩) ∧
       (∀ i : Fin a, I 0 (fun _ => v ⟨i.1, by omega⟩)) ∧
       (∀ j : Fin b, ¬ I 0 (fun _ => v ⟨a + j.1, by omega⟩))) := by
    simp only [List.mem_append, distinctHyps, posHyps, negHyps, List.mem_flatMap,
      List.mem_map, List.mem_range]
    constructor
    · intro h
      refine ⟨fun i₁ i₂ heq => ?_, fun i => ?_, fun j => ?_⟩
      · by_contra hne
        rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq' | hlt
        · have hsat := h (neg (.eq i₁.1 i₂.1))
            (Or.inl (Or.inl ⟨i₂.1, i₂.2, i₁.1, hlt, rfl⟩))
          simp only [neg, Fml.Sat, extendEnv,
            dif_pos (Nat.lt_of_lt_of_le i₁.2 hN),
            dif_pos (Nat.lt_of_lt_of_le i₂.2 hN)] at hsat
          exact hsat heq
        · exact hne (Fin.ext heq')
        · have hsat := h (neg (.eq i₂.1 i₁.1))
            (Or.inl (Or.inl ⟨i₁.1, i₁.2, i₂.1, hlt, rfl⟩))
          simp only [neg, Fml.Sat, extendEnv,
            dif_pos (Nat.lt_of_lt_of_le i₂.2 hN),
            dif_pos (Nat.lt_of_lt_of_le i₁.2 hN)] at hsat
          exact hsat heq.symm
      · have hsat := h (predAt i.1) (Or.inl (Or.inr ⟨i.1, i.2, rfl⟩))
        simpa [predAt, Fml.Sat, extendEnv, dif_pos (show i.1 < N by omega)] using hsat
      · have hsat := h (neg (predAt (a + j.1))) (Or.inr ⟨j.1, j.2, rfl⟩)
        simpa [neg, predAt, Fml.Sat, extendEnv, dif_pos (show a + j.1 < N by omega)] using hsat
    · rintro ⟨hinj, hpos, hneg⟩ φ hφ
      rcases hφ with (⟨j, hj, i, hij, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
      · simp only [neg, Fml.Sat, extendEnv,
          dif_pos (Nat.lt_of_lt_of_le (lt_trans hij hj) hN),
          dif_pos (Nat.lt_of_lt_of_le hj hN)]
        intro heq
        have hidx : (⟨i, lt_trans hij hj⟩ : Fin (a + b)) = ⟨j, hj⟩ := hinj heq
        exact Nat.ne_of_lt hij (congrArg Fin.val hidx)
      · simpa [predAt, Fml.Sat, extendEnv, dif_pos (show i < N by omega)] using hpos ⟨i, hi⟩
      · simpa [neg, predAt, Fml.Sat, extendEnv, dif_pos (show a + j < N by omega)] using
          hneg ⟨j, hj⟩
  constructor
  · intro h ⟨ha, hb⟩
    rw [Nat.card_eq_fintype_card] at ha hb
    let eqA := (Fintype.equivFin {x : M // I 0 (fun _ => x)}).symm
    let eqB := (Fintype.equivFin {x : M // ¬ I 0 (fun _ => x)}).symm
    let f : Fin a → {x : M // I 0 (fun _ => x)} := fun i => eqA (Fin.castLE ha i)
    let g : Fin b → {x : M // ¬ I 0 (fun _ => x)} := fun j => eqB (Fin.castLE hb j)
    have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
      have h' := congrArg Fin.val (eqA.injective heq)
      exact Fin.ext (by simpa using h')
    have hg_inj : Function.Injective g := fun j₁ j₂ heq => by
      have h' := congrArg Fin.val (eqB.injective heq)
      exact Fin.ext (by simpa using h')
    obtain ⟨x₀⟩ := ‹Nonempty M›
    let v : Fin N → M := fun n =>
      if h1 : n.1 < a then (f ⟨n.1, h1⟩).1
      else if h2 : n.1 < a + b then (g ⟨n.1 - a, by omega⟩).1
      else x₀
    refine h v ((hyp_iff v).mpr ⟨?_, ?_, ?_⟩)
    · intro i₁ i₂ heq
      by_cases h1 : i₁.1 < a <;> by_cases h2 : i₂.1 < a
      · simp only [v, dif_pos h1, dif_pos h2] at heq
        have := congrArg Fin.val (hf_inj (Subtype.ext heq))
        exact Fin.ext this
      · simp only [v, dif_pos h1, dif_neg h2, dif_pos i₂.2] at heq
        exfalso
        exact (g ⟨i₂.1 - a, by omega⟩).2 (heq ▸ (f ⟨i₁.1, h1⟩).2)
      · simp only [v, dif_neg h1, dif_pos i₁.2, dif_pos h2] at heq
        exfalso
        exact (g ⟨i₁.1 - a, by omega⟩).2 (heq.symm ▸ (f ⟨i₂.1, h2⟩).2)
      · simp only [v, dif_neg h1, dif_pos i₁.2, dif_neg h2, dif_pos i₂.2] at heq
        have := congrArg Fin.val (hg_inj (Subtype.ext heq))
        apply Fin.ext
        dsimp at this
        omega
    · intro i
      simp only [v, dif_pos i.2]
      exact (f i).2
    · intro j
      have hna : ¬ a + j.1 < a := by omega
      have hnb : a + j.1 < a + b := by omega
      simpa [v, dif_neg hna, dif_pos hnb, Nat.add_sub_cancel_left] using (g j).2
  · intro h v hv
    obtain ⟨hinj, hpos, hneg⟩ := (hyp_iff v).mp hv
    have ha : Fintype.card (Fin a) ≤ Fintype.card {x : M // I 0 (fun _ => x)} := by
      refine Fintype.card_le_of_injective
        (fun i : Fin a => ⟨v ⟨i.1, by omega⟩, hpos i⟩) ?_
      intro i₁ i₂ heq
      have hval : v ⟨i₁.1, by omega⟩ = v ⟨i₂.1, by omega⟩ := congrArg Subtype.val heq
      have hidx : (⟨i₁.1, by omega⟩ : Fin (a + b)) = ⟨i₂.1, by omega⟩ := hinj hval
      exact Fin.ext (congrArg (Fin.val (n := a + b)) hidx)
    have hb : Fintype.card (Fin b) ≤ Fintype.card {x : M // ¬ I 0 (fun _ => x)} := by
      refine Fintype.card_le_of_injective
        (fun j : Fin b => ⟨v ⟨a + j.1, by omega⟩, hneg j⟩) ?_
      intro j₁ j₂ heq
      have hval : v ⟨a + j₁.1, by omega⟩ = v ⟨a + j₂.1, by omega⟩ := congrArg Subtype.val heq
      have hidx : (⟨a + j₁.1, by omega⟩ : Fin (a + b)) = ⟨a + j₂.1, by omega⟩ := hinj hval
      have : a + j₁.1 = a + j₂.1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at ha hb
    exact h ⟨ha, hb⟩

lemma completeness :
    ∀ φ : U, φ.IsSentence → φ.PreservedFin → ∃ ψ ∈ Φ, φ.EquivFin ψ := by
  intro φ _ hpres
  let Bad : Set (ℕ × ℕ) :=
    {pq | 0 < pq.1 + pq.2 ∧ ¬ φ.Models (canonInterp pq.1 pq.2)}
  obtain ⟨F, hF_sub, hF_dom⟩ := dickson_nat_prod Bad
  let N : ℕ := F.sup fun pq => pq.1 + pq.2
  let body : U := conjList (F.toList.map fun pq => forbidBody pq.1 pq.2)
  let ψ : U := allN N body
  have hψ_sent : ψ.IsSentence := by
    rw [Fml.IsSentence, freeBelow_allN_iff, Nat.zero_add]
    refine freeBelow_conjList fun χ hχ => ?_
    simp only [List.mem_map, Finset.mem_toList] at hχ
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hχ
    exact freeBelow_forbidBody (Finset.le_sup (f := fun pq : ℕ × ℕ => pq.1 + pq.2) hab)
  have hψ_univ : IsPrenexUniv ψ := by
    refine isPrenexUniv_allN (isPrenexUniv_of_isQF (isQF_conjList fun χ hχ => ?_))
    simp only [List.mem_map, Finset.mem_toList] at hχ
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hχ
    exact isQF_forbidBody a b
  refine ⟨ψ, ⟨hψ_sent, hψ_univ⟩, fun M _ _ I => ?_⟩
  obtain ⟨p, q, eqv, hpq_pos, hrel⟩ := exists_canon_equiv I
  rw [models_of_equiv eqv I (canonInterp p q) hrel φ,
      models_of_equiv eqv I (canonInterp p q) hrel ψ]
  have : Nonempty (Fin p ⊕ Fin q) := by
    by_cases hp : 0 < p
    · exact ⟨Sum.inl ⟨0, hp⟩⟩
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
  have hψ_iff : ψ.Models (canonInterp p q) ↔ ∀ pq ∈ F, ¬ (pq.1 ≤ p ∧ pq.2 ≤ q) := by
    simp only [ψ, Fml.Models, sat_allN, body, sat_conjList, List.mem_map, Finset.mem_toList]
    have hcard1 : Nat.card {x : Fin p ⊕ Fin q // canonInterp p q 0 (fun _ => x)} = p := by
      classical
      let e1 : {x : Fin p ⊕ Fin q // canonInterp p q 0 (fun _ => x)} ≃ Fin p :=
        { toFun := fun x => match hx : x.1 with
            | Sum.inl i => i
            | Sum.inr j => False.elim (by simpa [canonInterp, hx] using x.2)
          invFun := fun i => ⟨Sum.inl i, by simp [canonInterp]⟩
          left_inv := fun x => by
            rcases x with ⟨x, hx⟩
            cases x with
            | inl i => rfl
            | inr j => simp [canonInterp] at hx
          right_inv := fun i => rfl }
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e1, Fintype.card_fin]
    have hcard2 : Nat.card {x : Fin p ⊕ Fin q // ¬ canonInterp p q 0 (fun _ => x)} = q := by
      classical
      let e2 : {x : Fin p ⊕ Fin q // ¬ canonInterp p q 0 (fun _ => x)} ≃ Fin q :=
        { toFun := fun x => match hx : x.1 with
            | Sum.inl i => False.elim (by simpa [canonInterp, hx] using x.2)
            | Sum.inr j => j
          invFun := fun j => ⟨Sum.inr j, by simp [canonInterp]⟩
          left_inv := fun x => by
            rcases x with ⟨x, hx⟩
            cases x with
            | inl i => simp [canonInterp] at hx
            | inr j => rfl
          right_inv := fun j => rfl }
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e2, Fintype.card_fin]
    constructor
    · intro h ⟨a, b⟩ hab
      have hN : a + b ≤ N := Finset.le_sup (f := fun pq : ℕ × ℕ => pq.1 + pq.2) hab
      let x₀ : Fin p ⊕ Fin q := Classical.arbitrary _
      have hsat : ∀ v : Fin N → Fin p ⊕ Fin q,
          (forbidBody a b).Sat (canonInterp p q) (extendEnv v (fun _ => x₀)) :=
        fun v => h (fun _ => x₀) v (forbidBody a b) ⟨(a, b), hab, rfl⟩
      have hforb := (sat_forbidBody_iff (canonInterp p q) hN (fun _ => x₀)).mp hsat
      rwa [hcard1, hcard2] at hforb
    · intro h e v χ hχ
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hχ
      have hN : a + b ≤ N := Finset.le_sup (f := fun pq : ℕ × ℕ => pq.1 + pq.2) hab
      have hforb := (sat_forbidBody_iff (canonInterp p q) hN e).mpr
      rw [hcard1, hcard2] at hforb
      exact hforb (h (a, b) hab) v
  constructor
  · intro hmod
    rw [hψ_iff]
    intro ⟨a, b⟩ hab ⟨ha, hb⟩
    obtain ⟨hpq0, hnot⟩ := hF_sub (a, b) hab
    have h_inj : Function.Injective (Sum.map (Fin.castLE ha) (Fin.castLE hb)) := by
      intro x y hxy
      cases x with
      | inl i₁ =>
        cases y with
        | inl i₂ =>
          simp only [Sum.map_inl, Sum.inl.injEq, Fin.ext_iff, Fin.val_castLE] at hxy ⊢
          exact hxy
        | inr j₂ => simp at hxy
      | inr j₁ =>
        cases y with
        | inl i₂ => simp at hxy
        | inr j₂ =>
          simp only [Sum.map_inr, Sum.inr.injEq, Fin.ext_iff, Fin.val_castLE] at hxy ⊢
          exact hxy
    have h_rel : ∀ (r : Fin 1) (v : Fin 1 → Fin a ⊕ Fin b),
        canonInterp a b r v ↔
          canonInterp p q r (Sum.map (Fin.castLE ha) (Fin.castLE hb) ∘ v) := by
      intro r v
      simp only [canonInterp, Function.comp_apply]
      cases v 0 <;> simp
    have hne : Nonempty (Fin a ⊕ Fin b) := by
      by_cases ha0 : 0 < a
      · exact ⟨Sum.inl ⟨0, ha0⟩⟩
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    exact hnot (hpres _ _ (canonInterp p q) (canonInterp a b)
      (Sum.map (Fin.castLE ha) (Fin.castLE hb)) h_inj h_rel hmod)
  · intro hψ
    rw [hψ_iff] at hψ
    by_contra hnot
    obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := hF_dom (p, q) ⟨hpq_pos, hnot⟩
    exact hψ (a, b) hab ⟨ha, hb⟩

end Completeness

section Computability

lemma lt_pair_pos (a : ℕ) (ha : 0 < a) (b : ℕ) : b < Nat.pair a b := by
  by_cases h : a < b
  · rw [Nat.pair, if_pos h]
    have hb : 1 ≤ b := by omega
    have hbb : b ≤ b * b := Nat.le_mul_self b
    omega
  · rw [Nat.pair, if_neg h]
    have haa : 1 ≤ a * a + a := by omega
    omega

lemma encode_singleton_nat (x : ℕ) :
    Encodable.encode ([x] : List ℕ) = Nat.pair x 0 + 1 :=
  rfl

lemma list_ofFn_fin_one (w : Fin 1 → ℕ) : List.ofFn w = [w 0] := by
  simp [List.ofFn_succ]

def isQFCode (m n : ℕ) : Bool :=
  let u := Nat.unpair n
  if u.1 = 0 then decide (u.2 = 0)
  else if u.1 = 1 then decide ((Nat.unpair u.2).1 < m ∧ (Nat.unpair u.2).2 < m)
  else if u.1 = 2 then
    let b := Nat.unpair u.2
    let v := Nat.unpair (b.2 - 1)
    decide (b.1 = 0 ∧ 0 < b.2 ∧ v.2 = 0 ∧ v.1 < m)
  else if h3 : u.1 = 3 then
    have hu2 : u.2 < n := by
      have hp : n = Nat.pair 3 u.2 := by
        rw [← h3, Nat.pair_unpair]
      conv_rhs => rw [hp]
      exact lt_pair_pos 3 (by omega) u.2
    let b := Nat.unpair u.2
    have _h1 : b.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hu2
    have _h2 : b.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hu2
    isQFCode m b.1 && isQFCode m b.2
  else false
termination_by n

def qfStep (m : ℕ) (prev : List Bool) : Bool :=
  let n := prev.length
  let u := Nat.unpair n
  if u.1 = 0 then decide (u.2 = 0)
  else if u.1 = 1 then decide ((Nat.unpair u.2).1 < m ∧ (Nat.unpair u.2).2 < m)
  else if u.1 = 2 then
    let b := Nat.unpair u.2
    let v := Nat.unpair (b.2 - 1)
    decide (b.1 = 0 ∧ 0 < b.2 ∧ v.2 = 0 ∧ v.1 < m)
  else if u.1 = 3 then
    let b := Nat.unpair u.2
    prev.getD b.1 false && prev.getD b.2 false
  else false

lemma qfStep_range (m n : ℕ) :
    qfStep m ((List.range n).map (isQFCode m)) = isQFCode m n := by
  conv_rhs => rw [isQFCode]
  simp only [qfStep, List.length_map, List.length_range]
  split_ifs with h0 h1 h2 h3
  · rfl
  · rfl
  · rfl
  · have hu2 : (Nat.unpair n).2 < n := by
      have hp : n = Nat.pair 3 (Nat.unpair n).2 := by
        rw [← h3, Nat.pair_unpair]
      conv_rhs => rw [hp]
      exact lt_pair_pos 3 (by omega) _
    have hb1 : (Nat.unpair (Nat.unpair n).2).1 < n :=
      lt_of_le_of_lt (Nat.unpair_left_le _) hu2
    have hb2 : (Nat.unpair (Nat.unpair n).2).2 < n :=
      lt_of_le_of_lt (Nat.unpair_right_le _) hu2
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb2]
    rfl
  · rfl

lemma primrec₂_qfStep : Primrec₂ qfStep := by
  have hm : Primrec (fun p : ℕ × List Bool => p.1) := Primrec.fst
  have hn : Primrec (fun p : ℕ × List Bool => p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hu : Primrec (fun p : ℕ × List Bool => Nat.unpair p.2.length) :=
    Primrec.unpair.comp hn
  have hu1 : Primrec (fun p : ℕ × List Bool => (Nat.unpair p.2.length).1) :=
    Primrec.fst.comp hu
  have hu2 : Primrec (fun p : ℕ × List Bool => (Nat.unpair p.2.length).2) :=
    Primrec.snd.comp hu
  have hb : Primrec (fun p : ℕ × List Bool => Nat.unpair (Nat.unpair p.2.length).2) :=
    Primrec.unpair.comp hu2
  have hb1 : Primrec (fun p : ℕ × List Bool => (Nat.unpair (Nat.unpair p.2.length).2).1) :=
    Primrec.fst.comp hb
  have hb2 : Primrec (fun p : ℕ × List Bool => (Nat.unpair (Nat.unpair p.2.length).2).2) :=
    Primrec.snd.comp hb
  have hv : Primrec (fun p : ℕ × List Bool =>
      Nat.unpair ((Nat.unpair (Nat.unpair p.2.length).2).2 - 1)) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp hb2 (Primrec.const 1))
  have hv1 : Primrec (fun p : ℕ × List Bool =>
      (Nat.unpair ((Nat.unpair (Nat.unpair p.2.length).2).2 - 1)).1) :=
    Primrec.fst.comp hv
  have hv2 : Primrec (fun p : ℕ × List Bool =>
      (Nat.unpair ((Nat.unpair (Nat.unpair p.2.length).2).2 - 1)).2) :=
    Primrec.snd.comp hv
  have hbr0 : Primrec (fun p : ℕ × List Bool => decide ((Nat.unpair p.2.length).2 = 0)) :=
    (Primrec.eq.comp hu2 (Primrec.const 0)).decide
  have hbr1 : Primrec (fun p : ℕ × List Bool =>
      decide ((Nat.unpair (Nat.unpair p.2.length).2).1 < p.1 ∧
        (Nat.unpair (Nat.unpair p.2.length).2).2 < p.1)) :=
    (PrimrecPred.and (Primrec.nat_lt.comp hb1 hm) (Primrec.nat_lt.comp hb2 hm)).decide
  have hbr2 : Primrec (fun p : ℕ × List Bool =>
      decide ((Nat.unpair (Nat.unpair p.2.length).2).1 = 0 ∧
        0 < (Nat.unpair (Nat.unpair p.2.length).2).2 ∧
        (Nat.unpair ((Nat.unpair (Nat.unpair p.2.length).2).2 - 1)).2 = 0 ∧
        (Nat.unpair ((Nat.unpair (Nat.unpair p.2.length).2).2 - 1)).1 < p.1)) :=
    (PrimrecPred.and (Primrec.eq.comp hb1 (Primrec.const 0))
      (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) hb2)
        (PrimrecPred.and (Primrec.eq.comp hv2 (Primrec.const 0))
          (Primrec.nat_lt.comp hv1 hm)))).decide
  have hbr3 : Primrec (fun p : ℕ × List Bool =>
      p.2.getD (Nat.unpair (Nat.unpair p.2.length).2).1 false &&
      p.2.getD (Nat.unpair (Nat.unpair p.2.length).2).2 false) :=
    Primrec.and.comp
      ((Primrec.list_getD false).comp Primrec.snd hb1)
      ((Primrec.list_getD false).comp Primrec.snd hb2)
  change Primrec (fun p : ℕ × List Bool => qfStep p.1 p.2)
  simp only [qfStep]
  exact Primrec.ite (Primrec.eq.comp hu1 (Primrec.const 0)) hbr0
    (Primrec.ite (Primrec.eq.comp hu1 (Primrec.const 1)) hbr1
      (Primrec.ite (Primrec.eq.comp hu1 (Primrec.const 2)) hbr2
        (Primrec.ite (Primrec.eq.comp hu1 (Primrec.const 3)) hbr3 (Primrec.const false))))

lemma primrec₂_isQFCode : Primrec₂ isQFCode :=
  Primrec.nat_strong_rec isQFCode (Primrec₂.option_some_iff.mpr primrec₂_qfStep)
    fun m n => by simp [qfStep_range]

lemma code_unpair_tag_ne_four {φ : U} (hqf : IsQF φ) :
    (Nat.unpair φ.code).1 ≠ 4 := by
  cases φ <;> simp [Fml.code, IsQF] at hqf ⊢

lemma isQFCode_iff (m n : ℕ) :
    isQFCode m n = true ↔ ∃ φ : U, IsQF φ ∧ φ.FreeBelow m ∧ φ.code = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    conv_lhs => rw [isQFCode]
    dsimp only
    split_ifs with h0 h1 h2 h3
    · simp only [decide_eq_true_eq]
      constructor
      · intro hu2
        refine ⟨.fls, trivial, trivial, ?_⟩
        conv_rhs => rw [← Nat.pair_unpair n, h0, hu2]
        rfl
      · rintro ⟨φ, hqf, -, rfl⟩
        cases φ with
        | fls => simp [Fml.code]
        | eq _ _ => simp [Fml.code] at h0
        | rel _ _ => simp [Fml.code] at h0
        | imp _ _ => simp [Fml.code] at h0
        | all _ => cases hqf
    · simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hi, hj⟩
        refine ⟨.eq (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair n).2).2,
          trivial, ⟨hi, hj⟩, ?_⟩
        simp only [Fml.code, Nat.pair_unpair]
        rw [← h1, Nat.pair_unpair]
      · rintro ⟨φ, hqf, hfb, rfl⟩
        cases φ with
        | fls => simp [Fml.code] at h1
        | eq i j => simpa [Fml.code, Fml.FreeBelow] using hfb
        | rel _ _ => simp [Fml.code] at h1
        | imp _ _ => simp [Fml.code] at h1
        | all _ => cases hqf
    · simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hb1, hb2, hv2, hv1⟩
        refine ⟨.rel 0 (fun _ => (Nat.unpair ((Nat.unpair (Nat.unpair n).2).2 - 1)).1),
          trivial, fun _ => hv1, ?_⟩
        simp only [Fml.code, Fin.val_zero, list_ofFn_fin_one, encode_singleton_nat]
        have hv : Nat.pair (Nat.unpair ((Nat.unpair (Nat.unpair n).2).2 - 1)).1 0 + 1 =
            (Nat.unpair (Nat.unpair n).2).2 := by
          conv_lhs => rw [← hv2, Nat.pair_unpair]
          omega
        rw [hv, ← hb1, Nat.pair_unpair, ← h2, Nat.pair_unpair]
      · rintro ⟨φ, hqf, hfb, rfl⟩
        cases φ with
        | fls => simp [Fml.code] at h2
        | eq _ _ => simp [Fml.code] at h2
        | rel r v =>
          have hr : r.val = 0 := by omega
          simp only [Fml.code, hr, list_ofFn_fin_one, encode_singleton_nat, Nat.unpair_pair,
            Nat.add_sub_cancel]
          exact ⟨trivial, Nat.succ_pos _, trivial, hfb 0⟩
        | imp _ _ => simp [Fml.code] at h2
        | all _ => cases hqf
    · have hu2 : (Nat.unpair n).2 < n := by
        have hp : n = Nat.pair 3 (Nat.unpair n).2 := by
          rw [← h3, Nat.pair_unpair]
        conv_rhs => rw [hp]
        exact lt_pair_pos 3 (by omega) _
      have hb1 : (Nat.unpair (Nat.unpair n).2).1 < n :=
        lt_of_le_of_lt (Nat.unpair_left_le _) hu2
      have hb2 : (Nat.unpair (Nat.unpair n).2).2 < n :=
        lt_of_le_of_lt (Nat.unpair_right_le _) hu2
      rw [Bool.and_eq_true, ih _ hb1, ih _ hb2]
      constructor
      · rintro ⟨⟨α, hα, hfα, hcα⟩, ⟨β, hβ, hfβ, hcβ⟩⟩
        refine ⟨.imp α β, ⟨hα, hβ⟩, ⟨hfα, hfβ⟩, ?_⟩
        simp only [Fml.code, hcα, hcβ, Nat.pair_unpair]
        rw [← h3, Nat.pair_unpair]
      · rintro ⟨φ, hqf, hfb, rfl⟩
        cases φ with
        | fls => simp [Fml.code] at h3
        | eq _ _ => simp [Fml.code] at h3
        | rel _ _ => simp [Fml.code] at h3
        | imp α β =>
          simp only [Fml.code, Nat.unpair_pair]
          exact ⟨⟨α, hqf.1, hfb.1, rfl⟩, ⟨β, hqf.2, hfb.2, rfl⟩⟩
        | all _ => cases hqf
    · constructor
      · intro hfalse
        cases hfalse
      · rintro ⟨φ, hqf, -, rfl⟩
        cases φ with
        | fls => simp [Fml.code] at h0
        | eq _ _ => simp [Fml.code] at h1
        | rel _ _ => simp [Fml.code] at h2
        | imp _ _ => simp [Fml.code] at h3
        | all _ => cases hqf

def peelStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if (Nat.unpair p.2).1 = 4 then (p.1 + 1, (Nat.unpair p.2).2) else p

lemma primrec_peelStep : Primrec peelStep := by
  have hu : Primrec (fun p : ℕ × ℕ => Nat.unpair p.2) := Primrec.unpair.comp Primrec.snd
  have hcond : PrimrecPred (fun p : ℕ × ℕ => (Nat.unpair p.2).1 = 4) :=
    Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.const 4)
  have hthen : Primrec (fun p : ℕ × ℕ => (p.1 + 1, (Nat.unpair p.2).2)) :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.snd.comp hu)
  exact Primrec.ite hcond hthen Primrec.id

def isUnivCode (n : ℕ) : Bool :=
  let pq := (peelStep^[n]) (0, n)
  isQFCode pq.1 pq.2

lemma primrec_isUnivCode : Primrec isUnivCode := by
  have hpeel : Primrec (fun n : ℕ => (peelStep^[n]) (0, n)) :=
    Primrec.nat_iterate Primrec.id (Primrec.pair (Primrec.const 0) Primrec.id)
      (primrec_peelStep.comp Primrec.snd).to₂
  exact primrec₂_isQFCode.comp (Primrec.fst.comp hpeel) (Primrec.snd.comp hpeel)

lemma peelStep_iter (c m k : ℕ) (hck : c ≤ k) :
    ∃ d q : ℕ, (peelStep^[k]) (m, c) = (m + d, q) ∧
      c = ((Nat.pair 4)^[d]) q ∧ (Nat.unpair q).1 ≠ 4 := by
  induction c using Nat.strong_induction_on generalizing m k with
  | h c ih =>
    by_cases h4 : (Nat.unpair c).1 = 4
    · have hcpos : 0 < c := by
        by_contra hc0
        have : c = 0 := by omega
        subst this
        simp at h4
      have hkpos : 0 < k := lt_of_lt_of_le hcpos hck
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      have hc'lt : (Nat.unpair c).2 < c := by
        have hp : c = Nat.pair 4 (Nat.unpair c).2 := by
          rw [← h4, Nat.pair_unpair]
        conv_rhs => rw [hp]
        exact lt_pair_pos 4 (by omega) _
      have hc'le : (Nat.unpair c).2 ≤ k' := by omega
      obtain ⟨d, q, hiter, hpow, hne⟩ := ih _ hc'lt (m + 1) k' hc'le
      refine ⟨d + 1, q, ?_, ?_, hne⟩
      · rw [Function.iterate_succ_apply]
        have hstep : peelStep (m, c) = (m + 1, (Nat.unpair c).2) := by
          simp [peelStep, h4]
        rw [hstep, hiter, Nat.add_assoc, Nat.add_comm 1 d]
      · rw [Function.iterate_succ_apply']
        have hp : c = Nat.pair 4 (Nat.unpair c).2 := by
          rw [← h4, Nat.pair_unpair]
        rw [hp, hpow]
    · have hfixed : ∀ j : ℕ, (peelStep^[j]) (m, c) = (m, c) := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj =>
          rw [Function.iterate_succ_apply', hj]
          simp [peelStep, h4]
      exact ⟨0, c, hfixed k, rfl, h4⟩

lemma pair_four_iter_inj {d₁ d₂ q₁ q₂ : ℕ}
    (h1 : (Nat.unpair q₁).1 ≠ 4) (h2 : (Nat.unpair q₂).1 ≠ 4)
    (heq : ((Nat.pair 4)^[d₁]) q₁ = ((Nat.pair 4)^[d₂]) q₂) :
    d₁ = d₂ ∧ q₁ = q₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
    cases d₂ with
    | zero => exact ⟨rfl, heq⟩
    | succ d₂ =>
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
      exfalso
      apply h1
      rw [heq, Nat.unpair_pair]
  | succ d₁ ih =>
    cases d₂ with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at heq
      exfalso
      apply h2
      rw [← heq, Nat.unpair_pair]
    | succ d₂ =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.pair_eq_pair] at heq
      obtain ⟨hd, hq⟩ := ih heq.2
      exact ⟨congrArg Nat.succ hd, hq⟩

lemma isUnivCode_iff (n : ℕ) :
    isUnivCode n = true ↔ ∃ φ ∈ Φ, φ.code = n := by
  obtain ⟨d, q, hpeel, hpow, hne4⟩ := peelStep_iter n 0 n le_rfl
  simp only [isUnivCode, hpeel, Nat.zero_add]
  constructor
  · intro hqf
    obtain ⟨χ, hχ_qf, hχ_fb, rfl⟩ := (isQFCode_iff d q).mp hqf
    refine ⟨allN d χ, ⟨?_, ?_⟩, ?_⟩
    · rw [Fml.IsSentence, freeBelow_allN_iff, Nat.zero_add]
      exact hχ_fb
    · exact isPrenexUniv_allN (isPrenexUniv_of_isQF hχ_qf)
    · rw [code_allN, hpow]
  · rintro ⟨φ, ⟨hφ_sent, hφ_univ⟩, rfl⟩
    obtain ⟨d', χ, hχ_qf, rfl⟩ := exists_allN_of_isPrenexUniv hφ_univ
    rw [code_allN] at hpow
    obtain ⟨hd, hq⟩ := pair_four_iter_inj (code_unpair_tag_ne_four hχ_qf) hne4 hpow
    subst hd
    rw [Fml.IsSentence, freeBelow_allN_iff, Nat.zero_add] at hφ_sent
    rw [← hq]
    exact (isQFCode_iff d' χ.code).mpr ⟨χ, hχ_qf, hφ_sent, rfl⟩

end Computability

end OMA_mo_474585_R1_H1

theorem OMA.solution : OMA.R_mo_474585_R1.H1 := by
  refine ⟨OMA_mo_474585_R1_H1.Φ, ?_, ?_, OMA_mo_474585_R1_H1.completeness⟩
  · exact ComputablePred.computable_iff.mpr
      ⟨OMA_mo_474585_R1_H1.isUnivCode,
        OMA_mo_474585_R1_H1.primrec_isUnivCode.to_comp,
        funext fun n => propext (OMA_mo_474585_R1_H1.isUnivCode_iff n).symm⟩
  · intro φ hφ
    exact ⟨hφ.1, OMA_mo_474585_R1_H1.preservedFin_of_mem hφ⟩
