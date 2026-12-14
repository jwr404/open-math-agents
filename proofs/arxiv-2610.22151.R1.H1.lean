import OMAReductions.R_arxiv_2610_22151_R1

namespace OMA.P_arxiv_2610_22151_R1_H1

open OMA.S_arxiv_2610_22151
open private Rows Boxes Tabloid isPartition dominates polytabloid specht energy minEigenvalue from
  OMAStatements.S_arxiv_2610_22151
open scoped BigOperators Classical

/-!
# Pivot edge bound for the conjugate standard Specht module (`arxiv-2610.22151.R1.H1`)

For `τ = (2, 1^{n-2})`, we:
1. Bound `2 * minEigenvalue σ w` from above by `capVal p q w` for any `p ≠ q` using a
   swap-invariant trial vector in `specht σ`.
2. Identify `specht τ` isometrically (up to factor `n * (n - 2)!`) with the zero-sum
   subspace in `ℝ^n`, relating `minEigenvalue τ w` to the minimum of `F u` on the
   unit sphere `S_std`.
3. Average `capVal p q w` over `Pos × Neg` weighted by `(u p)^2 * (u q)^2` to find a
   pivot pair `(p, q)` with `capVal p q w ≤ 3 * minEigenvalue τ w`.
-/

private lemma mass_pos {n : ℕ} {x : Tabloid n → ℝ} (hx : x ≠ 0) :
    0 < ∑ t, (x t) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  exact Finset.sum_pos' (fun t _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private lemma local_range {n : ℕ} (i j : Fin n) (x : Tabloid n → ℝ) :
    let Q := ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))
    0 ≤ Q ∧ Q ≤ 2 * ∑ t, (x t) ^ 2 := by
  let s : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ Equiv.swap i j
      invFun := fun t => t ∘ Equiv.swap i j
      left_inv := fun t => by funext u; simp
      right_inv := fun t => by funext u; simp }
  let y := fun t => x (s t)
  have hy : ∑ t, y t ^ 2 = ∑ t, x t ^ 2 := Equiv.sum_comp s (fun t => x t ^ 2)
  have h₁ : 0 ≤ ∑ t, (x t + y t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ∑ t, (x t - y t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have add (t) : (x t + y t) ^ 2 = x t ^ 2 + y t ^ 2 + 2 * (x t * y t) := by ring
  have sub (t) : (x t - y t) ^ 2 = x t ^ 2 + y t ^ 2 - 2 * (x t * y t) := by ring
  simp only [add, sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy] at h₁ h₂
  change 0 ≤ ∑ t, x t * (x t - y t) ∧ (∑ t, x t * (x t - y t)) ≤ _
  simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  constructor <;> linarith

private def capCost {n : ℕ} (p q i j : Fin n) : ℝ :=
  if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (0 : ℝ)
  else if i = p ∨ i = q ∨ j = p ∨ j = q then 3 else 4

private def capVal {n : ℕ} (p q : Fin n) (w : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * capCost p q i j

private lemma capCost_comm {n : ℕ} (p q i j : Fin n) :
    capCost p q i j = capCost q p i j := by
  unfold capCost
  by_cases h1 : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
  · have h2 : (i = q ∧ j = p) ∨ (i = p ∧ j = q) := h1.symm
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ ((i = q ∧ j = p) ∨ (i = p ∧ j = q)) := fun h => h1 h.symm
    rw [if_neg h1, if_neg h2]
    have heq : (i = p ∨ i = q ∨ j = p ∨ j = q) ↔ (i = q ∨ i = p ∨ j = q ∨ j = p) := by tauto
    simp only [heq]

private lemma capVal_comm {n : ℕ} (p q : Fin n) (w : Fin n → Fin n → ℝ) :
    capVal p q w = capVal q p w := by
  unfold capVal
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [capCost_comm]

/-! ## Part A: Partition shape lemmas -/

private lemma n_ge_two {n : ℕ} {τ : Rows n} (ht : isPartition τ) {r : Fin n} (hr : τ r = 2) :
    2 ≤ n := by
  have hle : τ r ≤ ∑ i, τ i :=
    Finset.single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have hsum := ht.2
  omega

private lemma r_eq_zero {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (ht : isPartition τ)
    {r : Fin n} (hr : τ r = 2) (hthin : ∀ k ≠ r, τ k ≤ 1) :
    r = ⟨0, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  by_contra hne
  have h1 : τ z0 ≤ 1 := hthin z0 (Ne.symm hne)
  have h2 : τ r ≤ τ z0 := ht.1 (show z0 ≤ r from Nat.zero_le r.val)
  omega

private lemma σ_zero_ge_two {n : ℕ} {σ τ : Rows n} (hn : 2 ≤ n)
    (hd : dominates σ τ) (hτ0 : τ ⟨0, by omega⟩ = 2) :
    2 ≤ σ ⟨0, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hflt : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < 1) = {z0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, z0]
    omega
  have hdom := hd 1
  rw [hflt, Finset.sum_singleton, Finset.sum_singleton] at hdom
  change τ z0 ≤ σ z0 at hdom
  change τ z0 = 2 at hτ0
  change 2 ≤ σ z0
  omega

private lemma τ_last_zero_and_mid_pos {n : ℕ} {τ : Rows n} (hn : 2 ≤ n)
    (ht : isPartition τ) (hτ0 : τ ⟨0, by omega⟩ = 2)
    (hτ1 : ∀ k ≠ (⟨0, by omega⟩ : Fin n), τ k ≤ 1) :
    τ ⟨n - 1, by omega⟩ = 0 ∧
    ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → 1 ≤ τ i := by
  let z0 : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  change τ z0 = 2 at hτ0
  have hlast : τ last = 0 := by
    by_contra hne
    have hpos : 1 ≤ τ last := Nat.pos_of_ne_zero hne
    have hge1 : ∀ k : Fin n, 1 ≤ τ k := fun k =>
      hpos.trans (ht.1 (by change k.val ≤ n - 1; omega))
    have hsum : ∑ k : Fin n, τ k = τ z0 + ∑ k ∈ Finset.univ.erase z0, τ k := by
      rw [← Finset.add_sum_erase Finset.univ τ (Finset.mem_univ z0)]
    have hrest : n - 1 ≤ ∑ k ∈ Finset.univ.erase z0, τ k := by
      calc
        n - 1 = ∑ _k ∈ Finset.univ.erase z0, (1 : ℕ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ z0)]
        _ ≤ ∑ k ∈ Finset.univ.erase z0, τ k := Finset.sum_le_sum fun k _ => hge1 k
    have := ht.2
    omega
  refine ⟨hlast, fun i hi => ?_⟩
  by_contra! hi0
  have hizero : τ i = 0 := by omega
  have hzero_ge : ∀ j : Fin n, i ≤ j → τ j = 0 := fun j hij => by
    have := ht.1 hij
    omega
  have hi_ne_0 : i ≠ z0 := by
    intro h
    rw [h] at hizero
    omega
  have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h => hi_ne_0 (Fin.ext h)
  have hi_lt : i.val < n - 1 := by
    have := i.isLt
    have : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
    omega
  have hsub : Finset.univ.filter (fun j : Fin n => τ j ≠ 0) ⊆
      Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra! hle
    exact hj (hzero_ge j hle)
  let S := Finset.univ.filter (fun j : Fin n => j.val < i.val)
  have hsum_eq : ∑ j : Fin n, τ j = ∑ j ∈ S, τ j := by
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_subset hsub fun j _ hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hj
      exact hj
  have hz0_mem : z0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, z0]
    exact hi_pos
  have hScard : S.card = i.val := by
    let e : Fin i.val ≃ ↥S :=
      { toFun := fun k => ⟨⟨k.val, lt_trans k.isLt i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
        invFun := fun k => ⟨k.1.val, (Finset.mem_filter.mp k.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe S, Fintype.card_congr e.symm, Fintype.card_fin]
  have hS_split : ∑ j ∈ S, τ j = τ z0 + ∑ j ∈ S.erase z0, τ j := by
    rw [← Finset.add_sum_erase S τ hz0_mem]
  have hS_rest : ∑ j ∈ S.erase z0, τ j ≤ i.val - 1 := by
    calc
      ∑ j ∈ S.erase z0, τ j ≤ ∑ _j ∈ S.erase z0, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hτ1 j (Finset.ne_of_mem_erase hj)
      _ = i.val - 1 := by
        simp [Finset.card_erase_of_mem hz0_mem, hScard]
  have := ht.2
  omega

/-! ## Part B: Upper bound via swap-invariant trial vector in `specht σ` -/

private lemma boxes_card {n : ℕ} {s : Rows n} (hs : isPartition s) :
    Fintype.card (Boxes s) = n := by
  have bound (i : Fin n) : s i ≤ n := hs.2 ▸ Finset.single_le_sum (f := s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let b : Boxes s ≃ (Σ i : Fin n, Fin (s i)) :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2.val, z.property⟩⟩
      invFun := fun z => ⟨(z.1, ⟨z.2.val, lt_of_lt_of_le z.2.isLt (bound _)⟩), z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_congr b, Fintype.card_sigma, Fintype.card_fin] using hs.2

private lemma polytabloid_trans {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n)
    (π : Equiv.Perm (Fin n)) (tab : Tabloid n) :
    polytabloid (T.trans π) tab = polytabloid T (tab ∘ π) := by
  unfold polytabloid
  dsimp only
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => π * g * π⁻¹
      invFun := fun h => π⁻¹ * h * π
      left_inv := fun g => by apply Equiv.ext; intro i; simp
      right_inv := fun h => by apply Equiv.ext; intro i; simp }
  have he (g : Equiv.Perm (Fin n)) : e g = π * g * π⁻¹ := rfl
  have he_apply (g : Equiv.Perm (Fin n)) (x : Fin n) : e g x = π (g (π.symm x)) := by
    rw [he]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have he_symm_apply (g : Equiv.Perm (Fin n)) (x : Fin n) :
      (e g).symm x = π (g.symm (π.symm x)) := by
    rw [he]
    change ((π * g * π⁻¹)⁻¹) x = _
    rw [mul_inv_rev, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rfl
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hcol : (∀ i, ((T.trans π).symm (e g i)).val.2 = ((T.trans π).symm i).val.2) ↔
      (∀ j, col (g j) = col j) := by
    simp only [Equiv.symm_trans_apply, he_apply, Equiv.symm_apply_apply]
    constructor
    · intro h j
      simpa [col] using h (π j)
    · intro h i
      exact h (π.symm i)
  have hrow : (tab = fun i => ((T.trans π).symm ((e g).symm i)).val.1) ↔
      (tab ∘ π = fun j => row (g.symm j)) := by
    simp only [Equiv.symm_trans_apply, he_symm_apply, Equiv.symm_apply_apply]
    constructor
    · intro h
      funext j
      simpa [row] using congrFun h (π j)
    · intro h
      funext i
      simpa [row] using congrFun h (π.symm i)
  have hsign : Equiv.Perm.sign (e g) = Equiv.Perm.sign g := by
    rw [he, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  by_cases hc : ∀ j, col (g j) = col j
  · rw [if_pos (hcol.mpr hc), if_pos hc]
    by_cases hr : tab ∘ π = fun j => row (g.symm j)
    · rw [if_pos (hrow.mpr hr), if_pos hr, hsign]
    · rw [if_neg (mt hrow.mp hr), if_neg hr]
  · rw [if_neg (mt hcol.mp hc), if_neg hc]

private lemma polytabloid_self_row {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) :
    polytabloid T (fun i => (T.symm i).val.1) = 1 := by
  unfold polytabloid
  dsimp only
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have h : row = fun k => row ((1 : Equiv.Perm (Fin n)).symm k) := by funext k; rfl
    rw [if_pos h]
    simp
  · intro g hg hg1
    apply if_neg
    intro hr
    apply hg1
    apply Equiv.ext
    intro k
    change g k = k
    apply T.symm.injective
    apply Subtype.ext
    apply Prod.ext
    · simpa only [g.symm_apply_apply] using congrFun hr (g k)
    · exact (Finset.mem_filter.mp hg).2 k
  · simp

private lemma exists_swap_invariant {n : ℕ} {σ : Rows n} (hn : 2 ≤ n) (hs : isPartition σ)
    (hσ0 : 2 ≤ σ ⟨0, by omega⟩) {p q : Fin n} (hpq : p ≠ q) :
    ∃ v ∈ specht σ, v ≠ 0 ∧ ∀ tab : Tabloid n, v (tab ∘ Equiv.swap p q) = v tab := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by simp [Fin.ext_iff, z0, z1]
  have hσ_z0 : 2 ≤ σ z0 := hσ0
  let b0 : Boxes σ := ⟨(z0, z0), by change 0 < σ z0; omega⟩
  let b1 : Boxes σ := ⟨(z0, z1), by change 1 < σ z0; omega⟩
  have hb01 : b0 ≠ b1 := by
    intro h
    exact hz01 (congrArg (fun b : Boxes σ => b.val.2) h)
  let T0 : Boxes σ ≃ Fin n := Fintype.equivFinOfCardEq (boxes_card hs)
  let π1 : Equiv.Perm (Fin n) := Equiv.swap (T0 b0) p
  let T1 : Boxes σ ≃ Fin n := T0.trans π1
  have hT1_b0 : T1 b0 = p := by simp [T1, π1]
  have hT1_b1_ne : T1 b1 ≠ p := by
    intro h
    exact hb01 (T1.injective (hT1_b0.trans h.symm))
  let π2 : Equiv.Perm (Fin n) := Equiv.swap (T1 b1) q
  let T : Boxes σ ≃ Fin n := T1.trans π2
  have hT_b0 : T b0 = p := by
    dsimp [T, π2]
    rw [hT1_b0, Equiv.swap_apply_of_ne_of_ne hT1_b1_ne.symm hpq]
  have hT_b1 : T b1 = q := by
    dsimp [T, π2]
    rw [Equiv.swap_apply_left]
  let row := fun i : Fin n => (T.symm i).val.1
  have hrow_p : row p = z0 := by
    dsimp [row]
    rw [← hT_b0, Equiv.symm_apply_apply]
  have hrow_q : row q = z0 := by
    dsimp [row]
    rw [← hT_b1, Equiv.symm_apply_apply]
  have hrow_swap : row ∘ Equiv.swap p q = row := by
    funext i
    dsimp [Function.comp_apply]
    by_cases hip : i = p
    · subst hip; rw [Equiv.swap_apply_left, hrow_q, hrow_p]
    · by_cases hiq : i = q
      · subst hiq; rw [Equiv.swap_apply_right, hrow_p, hrow_q]
      · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
  let T' : Boxes σ ≃ Fin n := T.trans (Equiv.swap p q)
  let v : Tabloid n → ℝ := polytabloid T + polytabloid T'
  refine ⟨v, Submodule.add_mem _ (Submodule.subset_span ⟨T, rfl⟩)
      (Submodule.subset_span ⟨T', rfl⟩), ?_, ?_⟩
  · intro hv0
    have hvrow : v row = 2 := by
      change polytabloid T row + polytabloid (T.trans (Equiv.swap p q)) row = 2
      rw [polytabloid_trans T (Equiv.swap p q) row, hrow_swap, polytabloid_self_row T]
      norm_num
    simp [hv0] at hvrow
  · intro tab
    change polytabloid T (tab ∘ Equiv.swap p q) +
        polytabloid (T.trans (Equiv.swap p q)) (tab ∘ Equiv.swap p q) =
      polytabloid T tab + polytabloid (T.trans (Equiv.swap p q)) tab
    have hcomp : (tab ∘ Equiv.swap p q) ∘ Equiv.swap p q = tab := by
      funext i; simp
    rw [polytabloid_trans T (Equiv.swap p q) (tab ∘ Equiv.swap p q),
      polytabloid_trans T (Equiv.swap p q) tab, hcomp, add_comm]

private lemma incident_bound {n : ℕ} (x : Tabloid n → ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinv : ∀ tab : Tabloid n, x (tab ∘ Equiv.swap a b) = x tab) :
    2 * ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap a c)) ≤
      3 * ∑ tab : Tabloid n, (x tab) ^ 2 := by
  let y : Tabloid n → ℝ := fun tab => x (tab ∘ Equiv.swap a c)
  let z : Tabloid n → ℝ := fun tab => x (tab ∘ Equiv.swap b c)
  let sab : Equiv.Perm (Tabloid n) :=
    { toFun := fun tab => tab ∘ Equiv.swap a b
      invFun := fun tab => tab ∘ Equiv.swap a b
      left_inv := fun tab => by funext i; simp
      right_inv := fun tab => by funext i; simp }
  let sac : Equiv.Perm (Tabloid n) :=
    { toFun := fun tab => tab ∘ Equiv.swap a c
      invFun := fun tab => tab ∘ Equiv.swap a c
      left_inv := fun tab => by funext i; simp
      right_inv := fun tab => by funext i; simp }
  let sbc : Equiv.Perm (Tabloid n) :=
    { toFun := fun tab => tab ∘ Equiv.swap b c
      invFun := fun tab => tab ∘ Equiv.swap b c
      left_inv := fun tab => by funext i; simp
      right_inv := fun tab => by funext i; simp }
  have hy2 : ∑ tab, (y tab) ^ 2 = ∑ tab, (x tab) ^ 2 :=
    Equiv.sum_comp sac (fun tab => (x tab) ^ 2)
  have hz2 : ∑ tab, (z tab) ^ 2 = ∑ tab, (x tab) ^ 2 :=
    Equiv.sum_comp sbc (fun tab => (x tab) ^ 2)
  have hswap1 : Equiv.swap a b * Equiv.swap a c = Equiv.swap b c * Equiv.swap a b := by
    apply Equiv.ext; intro i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hia : i = a
    · subst hia; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · by_cases hib : i = b
      · subst hib; simp [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_of_ne_of_ne hab hac]
      · by_cases hic : i = c
        · subst hic; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hib hic,
            Equiv.swap_apply_of_ne_of_ne hia hic]
  have hswap2 : Equiv.swap a c * Equiv.swap b c = Equiv.swap b c * Equiv.swap a b := by
    apply Equiv.ext; intro i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hia : i = a
    · subst hia; simp [Equiv.swap_apply_of_ne_of_ne hab hac]
    · by_cases hib : i = b
      · subst hib; simp [Equiv.swap_apply_of_ne_of_ne hab hac]
      · by_cases hic : i = c
        · subst hic; simp [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hib hic,
            Equiv.swap_apply_of_ne_of_ne hia hic]
  have hsab (tab : Tabloid n) : sab tab = tab ∘ Equiv.swap a b := rfl
  have hxz : ∑ tab, x tab * z tab = ∑ tab, x tab * y tab := by
    rw [← Equiv.sum_comp sab (fun tab => x tab * y tab)]
    refine Finset.sum_congr rfl fun tab _ => ?_
    dsimp only [y, z]
    rw [hsab, hinv]
    have hc : (tab ∘ Equiv.swap a b) ∘ Equiv.swap a c = (tab ∘ Equiv.swap b c) ∘ Equiv.swap a b := by
      funext i
      simpa [Function.comp_apply] using congrArg tab (congrFun (congrArg DFunLike.coe hswap1) i)
    rw [hc, hinv]
  have hsac (tab : Tabloid n) : sac tab = tab ∘ Equiv.swap a c := rfl
  have hyz : ∑ tab, y tab * z tab = ∑ tab, x tab * z tab := by
    rw [← Equiv.sum_comp sac (fun tab => y tab * z tab)]
    refine Finset.sum_congr rfl fun tab _ => ?_
    dsimp only [y, z]
    have h1 : (tab ∘ Equiv.swap a c) ∘ Equiv.swap a c = tab := by funext i; simp
    have h2 : (tab ∘ Equiv.swap a c) ∘ Equiv.swap b c = (tab ∘ Equiv.swap b c) ∘ Equiv.swap a b := by
      funext i
      simpa [Function.comp_apply] using congrArg tab (congrFun (congrArg DFunLike.coe hswap2) i)
    rw [hsac, h1, h2, hinv]
  have hsq : 0 ≤ ∑ tab : Tabloid n, (x tab + y tab + z tab) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ tab : Tabloid n, (x tab + y tab + z tab) ^ 2 =
      ∑ tab, (x tab) ^ 2 + ∑ tab, (y tab) ^ 2 + ∑ tab, (z tab) ^ 2 +
        2 * ∑ tab, x tab * y tab + 2 * ∑ tab, x tab * z tab + 2 * ∑ tab, y tab * z tab := by
    have id1 (tab : Tabloid n) : (x tab + y tab + z tab) ^ 2 =
        (x tab) ^ 2 + (y tab) ^ 2 + (z tab) ^ 2 +
          2 * (x tab * y tab) + 2 * (x tab * z tab) + 2 * (y tab * z tab) := by ring
    simp_rw [id1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hy2, hz2, hyz, hxz] at hexp
  have hgoal : ∑ tab, x tab * (x tab - y tab) = ∑ tab, (x tab) ^ 2 - ∑ tab, x tab * y tab := by
    simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  linarith

private lemma two_mul_minEigenvalue_le_capVal {n : ℕ} {σ : Rows n}
    (hn : 2 ≤ n) (hs : isPartition σ) (hσ0 : 2 ≤ σ ⟨0, by omega⟩)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {p q : Fin n} (hpq : p ≠ q) :
    2 * minEigenvalue σ w ≤ capVal p q w := by
  obtain ⟨v, hv_mem, hv_ne, hv_inv⟩ := exists_swap_invariant hn hs hσ0 hpq
  have hmass : 0 < ∑ tab : Tabloid n, (v tab) ^ 2 := mass_pos hv_ne
  have hedge (i j : Fin n) (hij : i < j) :
      2 * ∑ tab : Tabloid n, v tab * (v tab - v (tab ∘ Equiv.swap i j)) ≤
        capCost p q i j * ∑ tab : Tabloid n, (v tab) ^ 2 := by
    unfold capCost
    by_cases hpiv : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
    · rw [if_pos hpiv, zero_mul]
      have h0 : ∀ tab : Tabloid n, v (tab ∘ Equiv.swap i j) = v tab := by
        rcases hpiv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_inv
        · intro tab; rw [Equiv.swap_comm]; exact hv_inv tab
      simp [h0]
    · rw [if_neg hpiv]
      by_cases hinc : i = p ∨ i = q ∨ j = p ∨ j = q
      · rw [if_pos hinc]
        rcases hinc with rfl | rfl | rfl | rfl
        · exact incident_bound v i q j hpq hij.ne
            (fun h => hpiv (Or.inl ⟨rfl, h.symm⟩)) hv_inv
        · have hv_inv' : ∀ tab, v (tab ∘ Equiv.swap i p) = v tab := fun tab => by
            rw [Equiv.swap_comm]; exact hv_inv tab
          exact incident_bound v i p j hpq.symm hij.ne
            (fun h => hpiv (Or.inr ⟨rfl, h.symm⟩)) hv_inv'
        · simp_rw [Equiv.swap_comm i j]
          exact incident_bound v j q i hpq hij.ne.symm
            (fun h => hpiv (Or.inr ⟨h.symm, rfl⟩)) hv_inv
        · have hv_inv' : ∀ tab, v (tab ∘ Equiv.swap j p) = v tab := fun tab => by
            rw [Equiv.swap_comm]; exact hv_inv tab
          simp_rw [Equiv.swap_comm i j]
          exact incident_bound v j p i hpq.symm hij.ne.symm
            (fun h => hpiv (Or.inl ⟨h.symm, rfl⟩)) hv_inv'
      · rw [if_neg hinc]
        have hloc := (local_range i j v).2
        linarith
  have hsum : 2 * energy w v ≤ capVal p q w * ∑ tab : Tabloid n, (v tab) ^ 2 := by
    unfold energy capVal
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hwij : 0 ≤ w i j := hw i j hij
    calc
      2 * (w i j * ∑ tab, v tab * (v tab - v (tab ∘ Equiv.swap i j)))
          = w i j * (2 * ∑ tab, v tab * (v tab - v (tab ∘ Equiv.swap i j))) := by ring
      _ ≤ w i j * (capCost p q i j * ∑ tab, (v tab) ^ 2) :=
          mul_le_mul_of_nonneg_left (hedge i j hij) hwij
      _ = w i j * capCost p q i j * ∑ tab, (v tab) ^ 2 := by ring
  have hray : 2 * (energy w v / ∑ tab : Tabloid n, (v tab) ^ 2) ≤ capVal p q w := by
    have hdiv : energy w v / ∑ tab : Tabloid n, (v tab) ^ 2 ≤ capVal p q w / 2 := by
      rw [div_le_div_iff₀ hmass (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hbdd : BddBelow {r | ∃ x ∈ specht σ, x ≠ 0 ∧
      r = energy w x / ∑ tab : Tabloid n, (x tab) ^ 2} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, hxne, rfl⟩
    refine div_nonneg ?_ (mass_pos hxne).le
    unfold energy
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    exact mul_nonneg (hw i j (Finset.mem_filter.mp hj).2) (local_range i j x).1
  have hmin : minEigenvalue σ w ≤ energy w v / ∑ tab : Tabloid n, (v tab) ^ 2 := by
    unfold minEigenvalue
    exact csInf_le hbdd ⟨v, hv_mem, hv_ne, rfl⟩
  linarith

/-! ## Part C: Identification of `specht τ` via `Φ` -/

private noncomputable def row0 (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i = ⟨n - 1, by omega⟩ then ⟨0, by omega⟩ else i

private noncomputable def col0 (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i = ⟨n - 1, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma row0_swap_last {n : ℕ} (hn : 2 ≤ n) :
    row0 n hn ∘ Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ = row0 n hn := by
  let z0 : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  funext i
  dsimp [Function.comp_apply, row0]
  by_cases hi0 : i = z0
  · subst hi0; rw [Equiv.swap_apply_left]; simp [z0]
  · by_cases hil : i = last
    · subst hil; rw [Equiv.swap_apply_right]; simp [last]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hil]

private lemma row0_comp_eq_iff {n : ℕ} (hn : 2 ≤ n) (g₁ g₂ : Equiv.Perm (Fin n)) :
    (fun i => row0 n hn (g₁.symm i)) = (fun i => row0 n hn (g₂.symm i)) ↔
      g₂ = g₁ ∨ g₂ = g₁ * Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hz0_ne_last : z0 ≠ last := by
    simp only [ne_eq, Fin.ext_iff, z0, last]
    omega
  constructor
  · intro h
    have hpt : ∀ j : Fin n, row0 n hn (g₁.symm (g₂ j)) = row0 n hn j := fun j => by
      have hj := congrFun h (g₂ j)
      simpa using hj
    have hfix : ∀ j : Fin n, j ≠ z0 → j ≠ last → g₁.symm (g₂ j) = j := by
      intro j hj0 hjl
      have h1 := hpt j
      dsimp [row0] at h1
      change (if g₁.symm (g₂ j) = last then z0 else g₁.symm (g₂ j)) = if j = last then z0 else j at h1
      rw [if_neg hjl] at h1
      split_ifs at h1 with hgl
      · exact False.elim (hj0 h1.symm)
      · exact h1
    have hbij_z0 : g₁.symm (g₂ z0) = z0 ∨ g₁.symm (g₂ z0) = last := by
      by_contra hnone
      rw [not_or] at hnone
      let j := g₁.symm (g₂ z0)
      have hj_fix := hfix j hnone.1 hnone.2
      have hinj := (g₁.symm * g₂).injective
      change (g₁.symm * g₂) j = (g₁.symm * g₂) z0 at hj_fix
      exact hnone.1 (hinj hj_fix)
    rcases hbij_z0 with hz | hl
    · left
      have hlast : g₁.symm (g₂ last) = last := by
        by_contra hne
        by_cases hz' : g₁.symm (g₂ last) = z0
        · exact hz0_ne_last.symm ((g₁.symm * g₂).injective (hz'.trans hz.symm))
        · have hf := hfix (g₁.symm (g₂ last)) hz' hne
          exact hne ((g₁.symm * g₂).injective hf)
      apply Equiv.ext; intro i
      apply g₁.symm.injective
      rw [g₁.symm_apply_apply]
      by_cases hi0 : i = z0
      · subst hi0; exact hz
      · by_cases hil : i = last
        · subst hil; exact hlast
        · exact hfix i hi0 hil
    · right
      have hlast : g₁.symm (g₂ last) = z0 := by
        by_contra hne
        by_cases hl' : g₁.symm (g₂ last) = last
        · exact hz0_ne_last.symm ((g₁.symm * g₂).injective (hl'.trans hl.symm))
        · have hf := hfix (g₁.symm (g₂ last)) hne hl'
          exact hl' ((g₁.symm * g₂).injective hf)
      apply Equiv.ext; intro i
      apply g₁.symm.injective
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply]
      by_cases hi0 : i = z0
      · subst hi0; rw [Equiv.swap_apply_left]; exact hl
      · by_cases hil : i = last
        · subst hil; rw [Equiv.swap_apply_right]; exact hlast
        · rw [Equiv.swap_apply_of_ne_of_ne hi0 hil]
          exact hfix i hi0 hil
  · rintro (rfl | rfl)
    · rfl
    · funext i
      have hi : (g₁ * Equiv.swap z0 last).symm i = Equiv.swap z0 last (g₁.symm i) := by
        simp [Equiv.Perm.mul_def]
      rw [hi]
      exact (congrFun (row0_swap_last hn) (g₁.symm i)).symm

private noncomputable def Φ {n : ℕ} (hn : 2 ≤ n) (x : Tabloid n → ℝ) (k : Fin n) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ⟨n - 1, by omega⟩ = k),
    (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i))

private lemma Φ_add {n : ℕ} (hn : 2 ≤ n) (x y : Tabloid n → ℝ) (k : Fin n) :
    Φ hn (x + y) k = Φ hn x k + Φ hn y k := by
  unfold Φ
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma Φ_smul {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (x : Tabloid n → ℝ) (k : Fin n) :
    Φ hn (c • x) k = c * Φ hn x k := by
  unfold Φ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => by ring

private lemma Φ_zero {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : Φ hn 0 k = 0 := by
  unfold Φ
  simp

private lemma Φ_comp {n : ℕ} (hn : 2 ≤ n) (x : Tabloid n → ℝ) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    Φ hn (fun tab => x (tab ∘ π)) k =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * Φ hn x (π.symm k) := by
  unfold Φ
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [Finset.mul_sum]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => π * g
      invFun := fun h => π⁻¹ * h
      left_inv := fun g => by simp
      right_inv := fun h => by simp }
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he (g : Equiv.Perm (Fin n)) : e g = π * g := rfl
  have hcond : e g last = k ↔ g last = π.symm k := by
    rw [he, Equiv.Perm.mul_apply, Equiv.eq_symm_apply]
  have hcomp : (fun i => row0 n hn ((e g).symm i)) ∘ π = fun j => row0 n hn (g.symm j) := by
    funext j
    rw [Function.comp_apply, he]
    simp [Equiv.Perm.mul_def]
  have hsign : (((Equiv.Perm.sign (e g) : ℤˣ) : ℤ) : ℝ) =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) := by
    rw [he, map_mul]
    push_cast
    rfl
  by_cases hg : g last = π.symm k
  · rw [if_pos (hcond.mpr hg), if_pos hg]
    dsimp only
    rw [hcomp, hsign]
    ring
  · rw [if_neg (mt hcond.mp hg), if_neg hg]

private lemma Φ_sum_zero {n : ℕ} (hn : 2 ≤ n) (x : Tabloid n → ℝ) :
    ∑ k : Fin n, Φ hn x k = 0 := by
  unfold Φ
  let last : Fin n := ⟨n - 1, by omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  have hz0l : z0 ≠ last := by simp only [ne_eq, Fin.ext_iff, z0, last]; omega
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun g : Equiv.Perm (Fin n) => g last) (fun _ _ => Finset.mem_univ _)]
  let τp : Equiv.Perm (Fin n) := Equiv.swap z0 last
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => g * τp
      invFun := fun g => g * τp
      left_inv := fun g => by ext i; simp [τp]
      right_inv := fun g => by ext i; simp [τp] }
  have hneg : ∑ g : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i)) =
      - ∑ g : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i)) := by
    calc
      ∑ g : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i))
          = ∑ g : Equiv.Perm (Fin n),
              (((Equiv.Perm.sign (e g) : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn ((e g).symm i)) := by
            rw [← Equiv.sum_comp e]
      _ = ∑ g : Equiv.Perm (Fin n),
            -((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i))) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          have hsign : Equiv.Perm.sign (e g) = -Equiv.Perm.sign g := by
            dsimp [e, τp]
            rw [map_mul, Equiv.Perm.sign_swap hz0l]
            simp
          have hrow : (fun i => row0 n hn ((e g).symm i)) = fun i => row0 n hn (g.symm i) := by
            funext i
            have hi : (e g).symm i = τp (g.symm i) := by simp [e, τp, Equiv.Perm.mul_def]
            rw [hi]
            exact congrFun (row0_swap_last hn) (g.symm i)
          rw [hsign, hrow]
          simp [neg_mul]
      _ = - ∑ g : Equiv.Perm (Fin n),
            (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i)) := by
          rw [Finset.sum_neg_distrib]
  linarith

private lemma card_perm_apply_eq {n : ℕ} (hn : 2 ≤ n) (a k : Fin n) :
    (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card = (n - 1).factorial := by
  have hsame (j : Fin n) :
      (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = j)).card =
      (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card := by
    let π : Equiv.Perm (Fin n) := Equiv.swap j k
    refine Finset.card_bij (fun g _ => π * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simp [π, hg]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨π⁻¹ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simp [π, hh]
  have hsum : ∑ j : Fin n, (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = j)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hgi hgj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
      exact hij (hgi.symm.trans hgj)
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    simp [Fintype.card_perm]
  have hsum2 : ∑ _j : Fin n, (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card =
      n * (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card := by
    simp
  have hcalc : n * (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card = n.factorial := by
    rw [← hsum2]
    calc
      ∑ _j : Fin n, (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card
          = ∑ j : Fin n, (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = j)).card :=
        Finset.sum_congr rfl fun j _ => (hsame j).symm
      _ = _ := hsum.trans hcard
  have hfac : n.factorial = n * (n - 1).factorial :=
    (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (hcalc.trans hfac)

private lemma card_perm_apply_eq_two {n : ℕ} (hn : 2 ≤ n) {a b k j : Fin n}
    (hab : a ≠ b) (hkj : k ≠ j) :
    (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = j)).card =
      (n - 2).factorial := by
  have hsame : ∀ m ∈ (Finset.univ.erase k : Finset (Fin n)),
      (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = m)).card =
      (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = j)).card := by
    intro m hm
    have hkm : k ≠ m := (Finset.mem_erase.mp hm).1.symm
    let π : Equiv.Perm (Fin n) := Equiv.swap m j
    refine Finset.card_bij (fun g _ => π * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨?_, ?_⟩
      · simp [π, hg.1, Equiv.swap_apply_of_ne_of_ne hkm hkj]
      · simp [π, hg.2]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨π⁻¹ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · simp [π, hh.1, Equiv.swap_apply_of_ne_of_ne hkm hkj]
      · simp [π, hh.2]
  have hsum : ∑ m ∈ (Finset.univ.erase k : Finset (Fin n)),
        (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = m)).card =
      (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, true_and]
      constructor
      · rintro ⟨m, _, hg1, _⟩; exact hg1
      · intro hg1
        refine ⟨g b, ?_, hg1, rfl⟩
        intro heq
        exact hab (g.injective (hg1.trans heq.symm))
    · intro m₁ _ m₂ _ hm
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
      exact hm (hg1.2.symm.trans hg2.2)
  have hcard1 : (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k)).card =
      (n - 1).factorial := card_perm_apply_eq hn a k
  have herase : (Finset.univ.erase k : Finset (Fin n)).card = n - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hcalc : (n - 1) * (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = j)).card =
      (n - 1).factorial := by
    calc
      (n - 1) * (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = j)).card
          = ∑ _m ∈ Finset.univ.erase k,
              (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = j)).card := by
            rw [Finset.sum_const, herase, smul_eq_mul]
      _ = ∑ m ∈ Finset.univ.erase k,
            (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g a = k ∧ g b = m)).card :=
          Finset.sum_congr rfl fun m hm => (hsame m hm).symm
      _ = _ := hsum.trans hcard1
  have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    simpa [Nat.sub_sub] using (Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)).symm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 1) (hcalc.trans hfac)

private lemma exists_canonical_tableau {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (ht : isPartition τ)
    (hτ0 : τ ⟨0, by omega⟩ = 2) (_hτ_last : τ ⟨n - 1, by omega⟩ = 0)
    (hτ_mid : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → 1 ≤ τ i) :
    ∃ T : Boxes τ ≃ Fin n,
      (∀ i : Fin n, (T.symm i).val.1 = row0 n hn i) ∧
      (∀ i : Fin n, (T.symm i).val.2 = col0 n hn i) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let b_of : Fin n → Boxes τ := fun i =>
    if h : i = last then
      ⟨(z0, z1), by change 1 < τ z0; rw [hτ0]; omega⟩
    else
      ⟨(i, z0), by change 0 < τ i; have := hτ_mid i h; omega⟩
  have hinj : Function.Injective b_of := by
    intro i j hij
    dsimp [b_of] at hij
    by_cases hi : i = last <;> by_cases hj : j = last
    · exact hi.trans hj.symm
    · rw [dif_pos hi, dif_neg hj] at hij
      have h10 : z1 = z0 := congrArg (fun b : Boxes τ => b.val.2) hij
      have hne : z1 ≠ z0 := by simp [Fin.ext_iff, z1, z0]
      exact False.elim (hne h10)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h01 : z0 = z1 := congrArg (fun b : Boxes τ => b.val.2) hij
      have hne : z0 ≠ z1 := by simp [Fin.ext_iff, z0, z1]
      exact False.elim (hne h01)
    · rw [dif_neg hi, dif_neg hj] at hij
      exact congrArg (fun b : Boxes τ => b.val.1) hij
  have hbij : Function.Bijective b_of :=
    (Fintype.bijective_iff_injective_and_card b_of).mpr
      ⟨hinj, by rw [Fintype.card_fin, boxes_card ht]⟩
  refine ⟨(Equiv.ofBijective b_of hbij).symm, fun i => ?_, fun i => ?_⟩
  · change (b_of i).val.1 = row0 n hn i
    dsimp [b_of, row0]
    split_ifs <;> rfl
  · change (b_of i).val.2 = col0 n hn i
    dsimp [b_of, col0]
    split_ifs <;> rfl

private lemma p0_eval_row0 {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (T : Boxes τ ≃ Fin n)
    (hrow : ∀ i : Fin n, (T.symm i).val.1 = row0 n hn i)
    (hcol : ∀ i : Fin n, (T.symm i).val.2 = col0 n hn i)
    (g : Equiv.Perm (Fin n)) :
    polytabloid T (fun i => row0 n hn (g.symm i)) =
      if g ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
      else if g ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ then -(((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
      else 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hz0_ne_last : z0 ≠ last := by simp only [ne_eq, Fin.ext_iff, z0, last]; omega
  have hz0_ne_z1 : z0 ≠ z1 := by simp only [ne_eq, Fin.ext_iff, z0, z1]; omega
  unfold polytabloid
  dsimp only
  simp_rw [hrow, hcol]
  have hcol_iff (h : Equiv.Perm (Fin n)) :
      (∀ i, col0 n hn (h i) = col0 n hn i) ↔ h last = last := by
    constructor
    · intro hc
      have h1 := hc last
      dsimp [col0] at h1
      rw [if_pos rfl] at h1
      split_ifs at h1 with hl
      · exact hl
      · exact False.elim (hz0_ne_z1 (by simpa [z0, z1] using h1.symm))
    · intro hfix i
      dsimp [col0]
      by_cases hil : i = last
      · subst hil; simp [hfix]
      · have hhi : h i ≠ last := fun hh => hil (h.injective (hh.trans hfix.symm))
        rw [if_neg hhi, if_neg hil]
  rw [Finset.sum_filter]
  have hterm (h : Equiv.Perm (Fin n)) :
      (if ∀ i, col0 n hn (h i) = col0 n hn i then
          if (fun i => row0 n hn (g.symm i)) = fun i => row0 n hn (h.symm i) then
            (((Equiv.Perm.sign h : ℤˣ) : ℤ) : ℝ)
          else 0
        else 0) =
      if h = g ∧ g last = last then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
      else if h = g * Equiv.swap z0 last ∧ g last ≠ last ∧ g z0 = last then
        -(((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
      else 0 := by
    have hneq_swap : g ≠ g * Equiv.swap z0 last := by
      intro heq
      have h1 : Equiv.swap z0 last = 1 := by simpa using heq
      have hz := congrArg (fun π : Equiv.Perm (Fin n) => π z0) h1
      simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left] at hz
      exact hz0_ne_last hz.symm
    by_cases hc : ∀ i, col0 n hn (h i) = col0 n hn i
    · have hhl : h last = last := (hcol_iff h).mp hc
      rw [if_pos hc]
      by_cases hreq : (fun i => row0 n hn (g.symm i)) = fun i => row0 n hn (h.symm i)
      · rw [if_pos hreq]
        rcases (row0_comp_eq_iff hn g h).mp hreq with rfl | rfl
        · have hg_last : h last = last := hhl
          rw [if_pos ⟨rfl, hg_last⟩]
        · have hg_swap : (g * Equiv.swap z0 last) last = last := hhl
          have hg0 : g z0 = last := by simpa [z0, last] using hg_swap
          have hgl : g last ≠ last := fun heq => hz0_ne_last (g.injective (hg0.trans heq.symm))
          rw [if_neg (fun ⟨heq, _⟩ => hneq_swap heq.symm), if_pos ⟨rfl, hgl, hg0⟩]
          rw [map_mul, Equiv.Perm.sign_swap hz0_ne_last]
          simp
      · rw [if_neg hreq]
        have hnot1 : ¬ (h = g ∧ g last = last) := fun ⟨heq, _⟩ => hreq ((row0_comp_eq_iff hn g h).mpr (Or.inl heq))
        have hnot2 : ¬ (h = g * Equiv.swap z0 last ∧ g last ≠ last ∧ g z0 = last) :=
          fun ⟨heq, _⟩ => hreq ((row0_comp_eq_iff hn g h).mpr (Or.inr heq))
        rw [if_neg hnot1, if_neg hnot2]
    · have hhl : h last ≠ last := mt (hcol_iff h).mpr hc
      rw [if_neg hc]
      have hnot1 : ¬ (h = g ∧ g last = last) := fun ⟨heq, hgl⟩ => hhl (heq ▸ hgl)
      have hnot2 : ¬ (h = g * Equiv.swap z0 last ∧ g last ≠ last ∧ g z0 = last) := by
        rintro ⟨heq, _, hg0⟩
        apply hhl
        rw [heq]
        simpa [z0, last] using hg0
      rw [if_neg hnot1, if_neg hnot2]
  simp_rw [hterm]
  by_cases hgl : g last = last
  · rw [if_pos hgl]
    have hsplit : ∀ h : Equiv.Perm (Fin n),
        (if h = g ∧ g last = last then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
         else if h = g * Equiv.swap z0 last ∧ g last ≠ last ∧ g z0 = last then
           -(((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
         else 0) = if h = g then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0 := fun h => by
      simp [hgl]
    simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
  · rw [if_neg hgl]
    by_cases hg0 : g z0 = last
    · rw [if_pos hg0]
      have hsplit : ∀ h : Equiv.Perm (Fin n),
          (if h = g ∧ g last = last then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
           else if h = g * Equiv.swap z0 last ∧ g last ≠ last ∧ g z0 = last then
             -(((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
           else 0) = if h = g * Equiv.swap z0 last then -(((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0 :=
        fun h => by simp [hgl, hg0]
      simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
    · rw [if_neg hg0]
      have hsplit : ∀ h : Equiv.Perm (Fin n),
          (if h = g ∧ g last = last then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
           else if h = g * Equiv.swap z0 last ∧ g last ≠ last ∧ g z0 = last then
             -(((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
           else 0) = 0 := fun h => by simp [hgl, hg0]
      simp_rw [hsplit, Finset.sum_const_zero]

private lemma Φ_p0 {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (T : Boxes τ ≃ Fin n)
    (hrow : ∀ i : Fin n, (T.symm i).val.1 = row0 n hn i)
    (hcol : ∀ i : Fin n, (T.symm i).val.2 = col0 n hn i) (k : Fin n) :
    Φ hn (polytabloid T) k =
      (if k = ⟨n - 1, by omega⟩ then (n : ℝ) * ((n - 2).factorial : ℝ) else 0) -
        ((n - 2).factorial : ℝ) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hz0_ne_last : z0 ≠ last := by simp only [ne_eq, Fin.ext_iff, z0, last]; omega
  unfold Φ
  have hterm (g : Equiv.Perm (Fin n)) (hg : g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g last = k)) :
      (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * polytabloid T (fun i => row0 n hn (g.symm i)) =
        if k = last then 1 else if g z0 = last then -1 else 0 := by
    have hgk : g last = k := (Finset.mem_filter.mp hg).2
    rw [p0_eval_row0 hn T hrow hcol g]
    have hs2 : (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    rw [hgk]
    by_cases hk : k = last
    · rw [if_pos hk, if_pos hk, hs2]
    · rw [if_neg hk, if_neg hk]
      by_cases hg0 : g z0 = last
      · rw [if_pos hg0, if_pos hg0, mul_neg, hs2]
      · rw [if_neg hg0, if_neg hg0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k = last
  · rw [if_pos hk]
    simp_rw [if_pos hk, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [card_perm_apply_eq hn last k]
    have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      simpa [Nat.sub_sub] using (Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)).symm
    rw [hfac, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  · rw [if_neg hk]
    simp_rw [if_neg hk]
    have hflt : ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g last = k),
          (if g z0 = last then (-1 : ℝ) else 0) =
        -((Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g last = k ∧ g z0 = last)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      simp [Finset.sum_const]
    rw [hflt, card_perm_apply_eq_two hn hz0_ne_last.symm hk]
    ring

private lemma inner_p0_eq {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (T : Boxes τ ≃ Fin n)
    (hrow : ∀ i : Fin n, (T.symm i).val.1 = row0 n hn i)
    (hcol : ∀ i : Fin n, (T.symm i).val.2 = col0 n hn i)
    (x : Tabloid n → ℝ) :
    ∑ tab : Tabloid n, polytabloid T tab * x tab = Φ hn x ⟨n - 1, by omega⟩ := by
  let last : Fin n := ⟨n - 1, by omega⟩
  unfold polytabloid Φ
  dsimp only
  simp_rw [hrow, hcol]
  have hcol_iff (g : Equiv.Perm (Fin n)) :
      (∀ i, col0 n hn (g i) = col0 n hn i) ↔ g last = last := by
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    have hz0_ne_z1 : z0 ≠ z1 := by simp only [ne_eq, Fin.ext_iff, z0, z1]; omega
    constructor
    · intro hc
      have h1 := hc last
      dsimp [col0] at h1
      rw [if_pos rfl] at h1
      split_ifs at h1 with hl
      · exact hl
      · exact False.elim (hz0_ne_z1 (by simpa [z0, z1] using h1.symm))
    · intro hfix i
      dsimp [col0]
      by_cases hil : i = last
      · subst hil; simp [hfix]
      · have hgi : g i ≠ last := fun hg => hil (g.injective (hg.trans hfix.symm))
        rw [if_neg hgi, if_neg hil]
  have hflt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ i, col0 n hn (g i) = col0 n hn i) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => g last = last) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcol_iff g
  rw [hflt]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hit : ∀ tab : Tabloid n,
      (if tab = (fun i => row0 n hn (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x tab else 0) =
      if tab = (fun i => row0 n hn (g.symm i)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * x (fun i => row0 n hn (g.symm i)) else 0 :=
    fun tab => by split_ifs with h <;> simp [h]
  simp_rw [hit, Finset.sum_ite_eq', Finset.mem_univ, if_pos]

private lemma Φ_inner_p0 {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (T : Boxes τ ≃ Fin n)
    (hrow : ∀ i : Fin n, (T.symm i).val.1 = row0 n hn i)
    (hcol : ∀ i : Fin n, (T.symm i).val.2 = col0 n hn i)
    (x : Tabloid n → ℝ) :
    ∑ k : Fin n, Φ hn (polytabloid T) k * Φ hn x k =
      ((n : ℝ) * ((n - 2).factorial : ℝ)) * ∑ tab : Tabloid n, polytabloid T tab * x tab := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hterm (k : Fin n) : Φ hn (polytabloid T) k * Φ hn x k =
      (if k = last then (n : ℝ) * ((n - 2).factorial : ℝ) * Φ hn x k else 0) -
        ((n - 2).factorial : ℝ) * Φ hn x k := by
    rw [Φ_p0 hn T hrow hcol k]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos,
    ← Finset.mul_sum, Φ_sum_zero hn x, mul_zero, sub_zero, inner_p0_eq hn T hrow hcol x]
  rfl

private lemma Φ_inner_polytabloid {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (T_can : Boxes τ ≃ Fin n)
    (hrow : ∀ i : Fin n, (T_can.symm i).val.1 = row0 n hn i)
    (hcol : ∀ i : Fin n, (T_can.symm i).val.2 = col0 n hn i)
    (T : Boxes τ ≃ Fin n) (x : Tabloid n → ℝ) :
    ∑ k : Fin n, Φ hn (polytabloid T) k * Φ hn x k =
      ((n : ℝ) * ((n - 2).factorial : ℝ)) * ∑ tab : Tabloid n, polytabloid T tab * x tab := by
  let π : Equiv.Perm (Fin n) := T_can.symm.trans T
  have hT : T = T_can.trans π := by
    ext b
    simp [π]
  rw [hT]
  let x' : Tabloid n → ℝ := fun tab => x (tab ∘ π.symm)
  have hx : (fun tab => x' (tab ∘ π)) = x := by
    funext tab
    dsimp [x']
    have hcomp : (tab ∘ π) ∘ π.symm = tab := by
      funext i; simp
    rw [hcomp]
  have hL : ∑ k : Fin n, Φ hn (polytabloid (T_can.trans π)) k * Φ hn x k =
      ∑ k : Fin n, Φ hn (polytabloid T_can) k * Φ hn x' k := by
    have hstep (k : Fin n) : Φ hn (polytabloid (T_can.trans π)) k =
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * Φ hn (polytabloid T_can) (π.symm k) := by
      have hp : polytabloid (T_can.trans π) = fun tab => polytabloid T_can (tab ∘ π) := by
        funext tab; exact polytabloid_trans T_can π tab
      rw [hp, Φ_comp hn (polytabloid T_can) π k]
    have hxstep (k : Fin n) : Φ hn x k =
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * Φ hn x' (π.symm k) := by
      rw [← hx, Φ_comp hn x' π k]
    have hs2 : (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    calc
      ∑ k : Fin n, Φ hn (polytabloid (T_can.trans π)) k * Φ hn x k
          = ∑ k : Fin n, Φ hn (polytabloid T_can) (π.symm k) * Φ hn x' (π.symm k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hstep k, hxstep k]
            calc
              _ = ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ)) *
                  (Φ hn (polytabloid T_can) (π.symm k) * Φ hn x' (π.symm k)) := by ring
              _ = _ := by rw [hs2, one_mul]
      _ = ∑ k : Fin n, Φ hn (polytabloid T_can) k * Φ hn x' k :=
          Equiv.sum_comp π.symm (fun k => Φ hn (polytabloid T_can) k * Φ hn x' k)
  have hR : ∑ tab : Tabloid n, polytabloid (T_can.trans π) tab * x tab =
      ∑ tab : Tabloid n, polytabloid T_can tab * x' tab := by
    let sπ : Equiv.Perm (Tabloid n) :=
      { toFun := fun tab => tab ∘ π
        invFun := fun tab => tab ∘ π.symm
        left_inv := fun tab => by funext i; simp
        right_inv := fun tab => by funext i; simp }
    have hcomp (tab : Tabloid n) : polytabloid (T_can.trans π) tab * x tab =
        polytabloid T_can (sπ tab) * x' (sπ tab) := by
      rw [polytabloid_trans T_can π tab]
      dsimp [sπ, x']
      have hc : (tab ∘ π) ∘ π.symm = tab := by funext i; simp
      rw [hc]
    simp_rw [hcomp]
    exact Equiv.sum_comp sπ (fun tab => polytabloid T_can tab * x' tab)
  rw [hL, hR]
  exact Φ_inner_p0 hn T_can hrow hcol x'

private lemma Φ_inner_specht {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (ht : isPartition τ)
    (hτ0 : τ ⟨0, by omega⟩ = 2) (hτ_last : τ ⟨n - 1, by omega⟩ = 0)
    (hτ_mid : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → 1 ≤ τ i)
    {y : Tabloid n → ℝ} (hy : y ∈ specht τ) (x : Tabloid n → ℝ) :
    ∑ k : Fin n, Φ hn y k * Φ hn x k =
      ((n : ℝ) * ((n - 2).factorial : ℝ)) * ∑ tab : Tabloid n, y tab * x tab := by
  obtain ⟨T_can, hrow, hcol⟩ := exists_canonical_tableau hn ht hτ0 hτ_last hτ_mid
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨T, rfl⟩ := hz
    exact Φ_inner_polytabloid hn T_can hrow hcol T x
  | zero =>
    simp [Φ_zero]
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    simp only [Φ_add, add_mul, Finset.sum_add_distrib, Pi.add_apply, mul_add]
    rw [ih₁, ih₂]
  | smul a y₁ _ ih =>
    simp only [Φ_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [ih]
    ring

private lemma swap_inner_identity {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ k : Fin n, v k * (v k + v (Equiv.swap i j k)) =
      (2 * ∑ k : Fin n, (v k) ^ 2) - (v i - v j) ^ 2 := by
  have h1 : ∀ k : Fin n, v k * (v k + v (Equiv.swap i j k)) =
      (v k) ^ 2 + v k * v (Equiv.swap i j k) := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ k : Fin n, v k * v (Equiv.swap i j k) =
      (∑ k : Fin n, (v k) ^ 2) - (v i - v j) ^ 2 := by
    have hdiff : ∀ k : Fin n, v k * v (Equiv.swap i j k) - (v k) ^ 2 =
        if k = i then v i * v j - (v i) ^ 2
        else if k = j then v j * v i - (v j) ^ 2
        else 0 := fun k => by
      by_cases hki : k = i
      · subst hki; simp
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj, sq]
    have hsum_diff : ∑ k : Fin n, (v k * v (Equiv.swap i j k) - (v k) ^ 2) = -(v i - v j) ^ 2 := by
      simp_rw [hdiff]
      have hsplit : ∀ k : Fin n,
          (if k = i then v i * v j - (v i) ^ 2 else if k = j then v j * v i - (v j) ^ 2 else 0) =
          (if k = i then v i * v j - (v i) ^ 2 else 0) +
          (if k = j then v j * v i - (v j) ^ 2 else 0) := fun k => by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
      ring
    rw [Finset.sum_sub_distrib] at hsum_diff
    linarith
  linarith

private lemma specht_rayleigh_eq {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (ht : isPartition τ)
    (hτ0 : τ ⟨0, by omega⟩ = 2) (hτ_last : τ ⟨n - 1, by omega⟩ = 0)
    (hτ_mid : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → 1 ≤ τ i)
    (w : Fin n → Fin n → ℝ)
    {y : Tabloid n → ℝ} (hy_mem : y ∈ specht τ) (hy_ne : y ≠ 0) :
    ∃ u : Fin n → ℝ, (∑ k, u k = 0) ∧ (∑ k, (u k) ^ 2 = 1) ∧
      energy w y / ∑ tab : Tabloid n, (y tab) ^ 2 =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2) := by
  let C : ℝ := (n : ℝ) * ((n - 2).factorial : ℝ)
  have hC : 0 < C := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hf_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 2)
    exact mul_pos hn_pos hf_pos
  have hnorm_id : ∑ k : Fin n, (Φ hn y k) ^ 2 = C * ∑ tab : Tabloid n, (y tab) ^ 2 := by
    have h := Φ_inner_specht hn ht hτ0 hτ_last hτ_mid hy_mem y
    simp_rw [← sq] at h
    exact h
  have hy_mass : 0 < ∑ tab : Tabloid n, (y tab) ^ 2 := mass_pos hy_ne
  let N : ℝ := ∑ k : Fin n, (Φ hn y k) ^ 2
  have hN : 0 < N := by
    dsimp [N]
    rw [hnorm_id]
    exact mul_pos hC hy_mass
  let u : Fin n → ℝ := fun k => Φ hn y k / Real.sqrt N
  have husqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp [u]
    rw [← Finset.sum_div, Φ_sum_zero hn y, zero_div]
  · dsimp [u]
    simp_rw [div_pow, ← Finset.sum_div, Real.sq_sqrt hN.le]
    exact div_self hN.ne'
  · have hedge_id (i j : Fin n) (hij : i < j) :
        C * ∑ tab : Tabloid n, y tab * (y tab - y (tab ∘ Equiv.swap i j)) =
          N * (2 - (u i - u j) ^ 2) := by
      have h1 := Φ_inner_specht hn ht hτ0 hτ_last hτ_mid hy_mem y
      have h2 := Φ_inner_specht hn ht hτ0 hτ_last hτ_mid hy_mem (fun tab => y (tab ∘ Equiv.swap i j))
      have hcomp (k : Fin n) : Φ hn (fun tab => y (tab ∘ Equiv.swap i j)) k =
          -(Φ hn y (Equiv.swap i j k)) := by
        rw [Φ_comp hn y (Equiv.swap i j) k, Equiv.Perm.sign_swap hij.ne]
        simp
      have hleft : C * ∑ tab : Tabloid n, y tab * (y tab - y (tab ∘ Equiv.swap i j)) =
          ∑ k : Fin n, Φ hn y k * (Φ hn y k + Φ hn y (Equiv.swap i j k)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        rw [← h1, ← h2]
        simp_rw [hcomp, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
          ← Finset.sum_add_distrib, ← mul_add]
      rw [hleft, swap_inner_identity (Φ hn y) hij.ne]
      have hNsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
      have huij : (Φ hn y i - Φ hn y j) ^ 2 = N * (u i - u j) ^ 2 := by
        dsimp [u]
        field_simp
        rw [hNsq]
      change 2 * N - (Φ hn y i - Φ hn y j) ^ 2 = N * (2 - (u i - u j) ^ 2)
      rw [huij]
      ring
    have henergy_eq : C * energy w y =
        N * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2) := by
      unfold energy
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      calc
        C * (w i j * ∑ tab, y tab * (y tab - y (tab ∘ Equiv.swap i j)))
            = w i j * (C * ∑ tab, y tab * (y tab - y (tab ∘ Equiv.swap i j))) := by ring
        _ = w i j * (N * (2 - (u i - u j) ^ 2)) := by rw [hedge_id i j hij]
        _ = N * (w i j * (2 - (u i - u j) ^ 2)) := by ring
    have hdiv : energy w y / ∑ tab : Tabloid n, (y tab) ^ 2 =
        (C * energy w y) / N := by
      have hN_eq : N = C * ∑ tab : Tabloid n, (y tab) ^ 2 := hnorm_id
      rw [hN_eq]
      field_simp [hC.ne', hy_mass.ne']
    rw [hdiv, henergy_eq, mul_div_cancel_left₀ _ hN.ne']

/-! ## Part D: Compactness on `S_std` and weighted averaging over `Pos × Neg` -/

private lemma S_std_nonempty {n : ℕ} (hn : 2 ≤ n) :
    ({u : Fin n → ℝ | (∑ k, u k = 0) ∧ (∑ k, (u k) ^ 2 = 1)}).Nonempty := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by simp only [ne_eq, Fin.ext_iff, z0, z1]; omega
  let r : ℝ := 1 / Real.sqrt 2
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let u : Fin n → ℝ := fun k => if k = z0 then r else if k = z1 then -r else 0
  refine ⟨u, ?_, ?_⟩
  · have hu : ∀ k : Fin n, u k = (if k = z0 then r else 0) + (if k = z1 then -r else 0) := fun k => by
      dsimp [u]
      by_cases h0 : k = z0 <;> by_cases h1 : k = z1 <;> simp [h0, h1, hz01, hz01.symm]
    simp_rw [hu, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
    ring
  · have hu2 : ∀ k : Fin n, (u k) ^ 2 =
        (if k = z0 then r ^ 2 else 0) + (if k = z1 then r ^ 2 else 0) := fun k => by
      dsimp [u]
      by_cases h0 : k = z0 <;> by_cases h1 : k = z1 <;> simp [h0, h1, hz01, hz01.symm]
    simp_rw [hu2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos, hr2]
    norm_num

private lemma S_std_isCompact (n : ℕ) :
    IsCompact {u : Fin n → ℝ | (∑ k, u k = 0) ∧ (∑ k, (u k) ^ 2 = 1)} := by
  let S_std : Set (Fin n → ℝ) := {u | (∑ k, u k = 0) ∧ (∑ k, (u k) ^ 2 = 1)}
  have hclosed1 : IsClosed {u : Fin n → ℝ | ∑ k, u k = 0} :=
    isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
  have hclosed2 : IsClosed {u : Fin n → ℝ | ∑ k, (u k) ^ 2 = 1} :=
    isClosed_eq (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2) continuous_const
  have hclosed : IsClosed S_std := hclosed1.inter hclosed2
  have hsub : S_std ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have hsq : (u k) ^ 2 ≤ 1 ^ 2 := by
      have hle : (u k) ^ 2 ≤ ∑ j : Fin n, (u j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => (u j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      linarith [hu.2]
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  exact (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed hsub

private lemma capCost_decomp {n : ℕ} {p q i j : Fin n} (_hij : i ≠ j) (hpq : p ≠ q) :
    capCost p q i j = 4 -
      (if p = i ∨ p = j then (1 : ℝ) else 0) -
      (if q = i ∨ q = j then (1 : ℝ) else 0) -
      (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (2 : ℝ) else 0) := by
  unfold capCost
  by_cases hpiv : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
  · rw [if_pos hpiv]
    rcases hpiv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpq, hpq.symm] <;> norm_num
  · rw [if_neg hpiv]
    have hpiv' : ¬ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := fun h => hpiv (by tauto)
    rw [if_neg hpiv']
    by_cases hinc : i = p ∨ i = q ∨ j = p ∨ j = q
    · rw [if_pos hinc]
      rcases hinc with rfl | rfl | rfl | rfl
      · have hqi : q ≠ i := hpq.symm
        have hqj : q ≠ j := fun h => hpiv' (Or.inl ⟨rfl, h⟩)
        simp [hqi, hqj]; norm_num
      · have hpi : p ≠ i := hpq
        have hpj : p ≠ j := fun h => hpiv' (Or.inr ⟨h, rfl⟩)
        simp [hpi, hpj]; norm_num
      · have hqi : q ≠ i := fun h => hpiv' (Or.inr ⟨rfl, h⟩)
        have hqj : q ≠ j := hpq.symm
        simp [hqi, hqj]; norm_num
      · have hpi : p ≠ i := fun h => hpiv' (Or.inl ⟨h, rfl⟩)
        have hpj : p ≠ j := hpq
        simp [hpi, hpj]; norm_num
    · rw [if_neg hinc]
      have hpi : ¬ (p = i ∨ p = j) := fun h => hinc (by tauto)
      have hqi : ¬ (q = i ∨ q = j) := fun h => hinc (by tauto)
      rw [if_neg hpi, if_neg hqi]
      norm_num

private lemma edge_avg_ineq {n : ℕ} (u : Fin n → ℝ)
    (Pos Neg : Finset (Fin n))
    (hPos : Pos = Finset.univ.filter (fun k : Fin n => 0 < u k))
    (hNeg : Neg = Finset.univ.filter (fun k : Fin n => u k < 0))
    (hPQ1 : (∑ p ∈ Pos, (u p) ^ 2) + (∑ q ∈ Neg, (u q) ^ 2) = 1)
    {i j : Fin n} (hij : i < j) :
    ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capCost p q i j ≤
      (∑ p ∈ Pos, (u p) ^ 2) * (∑ q ∈ Neg, (u q) ^ 2) * (6 - 3 * (u i - u j) ^ 2) := by
  let P : ℝ := ∑ p ∈ Pos, (u p) ^ 2
  let Q : ℝ := ∑ q ∈ Neg, (u q) ^ 2
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdisj_PQ : ∀ p ∈ Pos, ∀ q ∈ Neg, p ≠ q := by
    intro p hp q hq heq
    rw [hPos] at hp
    rw [hNeg] at hq
    have hp1 := (Finset.mem_filter.mp hp).2
    have hq1 := (Finset.mem_filter.mp hq).2
    linarith [heq ▸ hp1]
  have hid (p : Fin n) (hp : p ∈ Pos) (q : Fin n) (hq : q ∈ Neg) :
      (u p) ^ 2 * (u q) ^ 2 * capCost p q i j =
        4 * (u p) ^ 2 * (u q) ^ 2 -
        ((u p) ^ 2 * (if p = i ∨ p = j then (1 : ℝ) else 0)) * (u q) ^ 2 -
        (u p) ^ 2 * ((u q) ^ 2 * (if q = i ∨ q = j then (1 : ℝ) else 0)) -
        2 * ((u p) ^ 2 * (u q) ^ 2 * (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0)) := by
    rw [capCost_decomp hij.ne (hdisj_PQ p hp q hq)]
    split_ifs <;> ring
  have hsum_eq : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capCost p q i j =
      4 * P * Q -
      Q * ∑ p ∈ Pos, (u p) ^ 2 * (if p = i ∨ p = j then (1 : ℝ) else 0) -
      P * ∑ q ∈ Neg, (u q) ^ 2 * (if q = i ∨ q = j then (1 : ℝ) else 0) -
      2 * ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 *
        (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0) := by
    have hcongr : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capCost p q i j =
        ∑ p ∈ Pos, ∑ q ∈ Neg,
          (4 * (u p) ^ 2 * (u q) ^ 2 -
          ((u p) ^ 2 * (if p = i ∨ p = j then (1 : ℝ) else 0)) * (u q) ^ 2 -
          (u p) ^ 2 * ((u q) ^ 2 * (if q = i ∨ q = j then (1 : ℝ) else 0)) -
          2 * ((u p) ^ 2 * (u q) ^ 2 * (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0))) :=
      Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hid p hp q hq
    rw [hcongr]
    simp_rw [Finset.sum_sub_distrib]
    have h4 : (∑ p ∈ Pos, ∑ q ∈ Neg, 4 * (u p) ^ 2 * (u q) ^ 2) = 4 * P * Q := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [P, Q]
    have hQp : (∑ p ∈ Pos, ∑ q ∈ Neg, ((u p) ^ 2 * (if p = i ∨ p = j then (1 : ℝ) else 0)) * (u q) ^ 2) =
        Q * ∑ p ∈ Pos, (u p) ^ 2 * (if p = i ∨ p = j then (1 : ℝ) else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [Q]
      ring
    have hPq : (∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * ((u q) ^ 2 * (if q = i ∨ q = j then (1 : ℝ) else 0))) =
        P * ∑ q ∈ Neg, (u q) ^ 2 * (if q = i ∨ q = j then (1 : ℝ) else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [P]
    have h2 : (∑ p ∈ Pos, ∑ q ∈ Neg, 2 * ((u p) ^ 2 * (u q) ^ 2 *
          (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0))) =
        2 * ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 *
          (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0) := by
      simp_rw [← Finset.mul_sum]
    rw [h4, hQp, hPq, h2]
  have hsum_set (S : Finset (Fin n)) (f : Fin n → ℝ) :
      ∑ p ∈ S, f p * (if p = i ∨ p = j then (1 : ℝ) else 0) =
        (if i ∈ S then f i else 0) + (if j ∈ S then f j else 0) := by
    have hite (p : Fin n) : f p * (if p = i ∨ p = j then (1 : ℝ) else 0) =
        (if p = i then f p else 0) + (if p = j then f p else 0) := by
      by_cases hpi : p = i
      · subst hpi; simp [hij.ne]
      · by_cases hpj : p = j <;> simp [hpi, hpj, hij.ne']
    simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hpiv_sum : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 *
        (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0) =
      (if i ∈ Pos ∧ j ∈ Neg then (u i) ^ 2 * (u j) ^ 2 else 0) +
      (if j ∈ Pos ∧ i ∈ Neg then (u j) ^ 2 * (u i) ^ 2 else 0) := by
    have hite (p q : Fin n) : (u p) ^ 2 * (u q) ^ 2 *
          (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0) =
        (if p = i ∧ q = j then (u p) ^ 2 * (u q) ^ 2 else 0) +
        (if p = j ∧ q = i then (u p) ^ 2 * (u q) ^ 2 else 0) := by
      by_cases h1 : p = i ∧ q = j
      · have h2 : ¬ (p = j ∧ q = i) := fun h => hij.ne (h1.1.symm.trans h.1)
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]; ring
      · by_cases h2 : p = j ∧ q = i
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
        · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]; ring
    simp_rw [hite, Finset.sum_add_distrib]
    have hterm1 : (∑ p ∈ Pos, ∑ q ∈ Neg, if p = i ∧ q = j then (u p) ^ 2 * (u q) ^ 2 else 0) =
        if i ∈ Pos ∧ j ∈ Neg then (u i) ^ 2 * (u j) ^ 2 else 0 := by
      have hinner (p : Fin n) :
          (∑ q ∈ Neg, if p = i ∧ q = j then (u p) ^ 2 * (u q) ^ 2 else 0) =
            if p = i then (if j ∈ Neg then (u p) ^ 2 * (u j) ^ 2 else 0) else 0 := by
        by_cases hpi : p = i
        · simp [hpi, Finset.sum_ite_eq']
        · simp [hpi]
      simp_rw [hinner, Finset.sum_ite_eq']
      by_cases hi : i ∈ Pos <;> by_cases hj : j ∈ Neg <;> simp [hi, hj]
    have hterm2 : (∑ p ∈ Pos, ∑ q ∈ Neg, if p = j ∧ q = i then (u p) ^ 2 * (u q) ^ 2 else 0) =
        if j ∈ Pos ∧ i ∈ Neg then (u j) ^ 2 * (u i) ^ 2 else 0 := by
      have hinner (p : Fin n) :
          (∑ q ∈ Neg, if p = j ∧ q = i then (u p) ^ 2 * (u q) ^ 2 else 0) =
            if p = j then (if i ∈ Neg then (u p) ^ 2 * (u i) ^ 2 else 0) else 0 := by
        by_cases hpj : p = j
        · simp [hpj, Finset.sum_ite_eq']
        · simp [hpj]
      simp_rw [hinner, Finset.sum_ite_eq']
      by_cases hj : j ∈ Pos <;> by_cases hi : i ∈ Neg <;> simp [hj, hi]
    rw [hterm1, hterm2]
  rw [hsum_eq, hsum_set Pos _, hsum_set Neg _, hpiv_sum]
  let a := u i
  let b := u j
  have hmemPos (k : Fin n) : k ∈ Pos ↔ 0 < u k := by rw [hPos]; simp
  have hmemNeg (k : Fin n) : k ∈ Neg ↔ u k < 0 := by rw [hNeg]; simp
  have hle_P {k : Fin n} (hk : 0 ≤ u k) : (u k) ^ 2 ≤ P := by
    rcases eq_or_lt_of_le hk with hk0 | hkpos
    · rw [← hk0]; simpa using hP0
    · exact Finset.single_le_sum (f := fun p : Fin n => (u p) ^ 2)
        (fun _ _ => sq_nonneg _) ((hmemPos k).mpr hkpos)
  have hle_Q {k : Fin n} (hk : u k ≤ 0) : (u k) ^ 2 ≤ Q := by
    rcases eq_or_lt_of_le hk with hk0 | hkneg
    · rw [hk0]; simpa using hQ0
    · exact Finset.single_le_sum (f := fun q : Fin n => (u q) ^ 2)
        (fun _ _ => sq_nonneg _) ((hmemNeg k).mpr hkneg)
  have hle_P2 (hi0 : 0 ≤ u i) (hj0 : 0 ≤ u j) : (u i) ^ 2 + (u j) ^ 2 ≤ P := by
    rcases eq_or_lt_of_le hi0 with hi_z | hi_p
    · rw [← hi_z]; simpa using hle_P hj0
    · rcases eq_or_lt_of_le hj0 with hj_z | hj_p
      · rw [← hj_z]; simpa using hle_P hi0
      · have hpair := Finset.add_sum_erase Pos (fun p => (u p) ^ 2) ((hmemPos i).mpr hi_p)
        have hmem_j : j ∈ Pos.erase i := Finset.mem_erase.mpr ⟨hij.ne', (hmemPos j).mpr hj_p⟩
        have hj_le : (u j) ^ 2 ≤ ∑ p ∈ Pos.erase i, (u p) ^ 2 :=
          Finset.single_le_sum (f := fun p : Fin n => (u p) ^ 2) (fun _ _ => sq_nonneg _) hmem_j
        change (u i) ^ 2 + ∑ p ∈ Pos.erase i, (u p) ^ 2 = P at hpair
        linarith
  have hle_Q2 (hi0 : u i ≤ 0) (hj0 : u j ≤ 0) : (u i) ^ 2 + (u j) ^ 2 ≤ Q := by
    rcases eq_or_lt_of_le hi0 with hi_z | hi_n
    · rw [hi_z]; simpa using hle_Q hj0
    · rcases eq_or_lt_of_le hj0 with hj_z | hj_n
      · rw [hj_z]; simpa using hle_Q hi0
      · have hpair := Finset.add_sum_erase Neg (fun q => (u q) ^ 2) ((hmemNeg i).mpr hi_n)
        have hmem_j : j ∈ Neg.erase i := Finset.mem_erase.mpr ⟨hij.ne', (hmemNeg j).mpr hj_n⟩
        have hj_le : (u j) ^ 2 ≤ ∑ q ∈ Neg.erase i, (u q) ^ 2 :=
          Finset.single_le_sum (f := fun q : Fin n => (u q) ^ 2) (fun _ _ => sq_nonneg _) hmem_j
        change (u i) ^ 2 + ∑ q ∈ Neg.erase i, (u q) ^ 2 = Q at hpair
        linarith
  rcases le_total 0 a with ha_nn | ha_np <;> rcases le_total 0 b with hb_nn | hb_np
  · have hiN : ¬ i ∈ Neg := by rw [hmemNeg]; linarith
    have hjN : ¬ j ∈ Neg := by rw [hmemNeg]; linarith
    have hiP : (if i ∈ Pos then a ^ 2 else 0) = a ^ 2 := by
      by_cases hi : i ∈ Pos
      · rw [if_pos hi]
      · rw [hmemPos] at hi
        have ha0 : a = 0 := by linarith
        rw [if_neg (by rw [hmemPos]; linarith), ha0]; norm_num
    have hjP : (if j ∈ Pos then b ^ 2 else 0) = b ^ 2 := by
      by_cases hj : j ∈ Pos
      · rw [if_pos hj]
      · rw [hmemPos] at hj
        have hb0 : b = 0 := by linarith
        rw [if_neg (by rw [hmemPos]; linarith), hb0]; norm_num
    rw [if_neg hiN, if_neg hjN]
    simp only [hiN, hjN, and_false, ↓reduceIte, add_zero, mul_zero, sub_zero]
    dsimp [a, b] at hiP hjP
    rw [hiP, hjP]
    have hrem : 0 ≤ P + Q - (a ^ 2 + b ^ 2) := by linarith [hle_P2 ha_nn hb_nn]
    have hnonneg : 0 ≤ Q * (2 * P * (P + Q - (a ^ 2 + b ^ 2)) + Q * (a ^ 2 + b ^ 2) + 6 * P * (a * b)) :=
      mul_nonneg hQ0 (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hP0) hrem)
        (mul_nonneg hQ0 (add_nonneg (sq_nonneg a) (sq_nonneg b))))
        (mul_nonneg (mul_nonneg (by norm_num) hP0) (mul_nonneg ha_nn hb_nn)))
    have hid2 : P * Q * (6 - 3 * (a - b) ^ 2) - (4 * P * Q - Q * (a ^ 2 + b ^ 2)) =
        Q * (2 * P * (P + Q - (a ^ 2 + b ^ 2)) + Q * (a ^ 2 + b ^ 2) + 6 * P * (a * b)) -
          (P + Q - 1) * Q * (2 * P + a ^ 2 + b ^ 2) := by ring
    have hPQ0 : P + Q - 1 = 0 := by linarith
    rw [hPQ0, zero_mul, zero_mul, sub_zero] at hid2
    have hfinal : 4 * P * Q - Q * (a ^ 2 + b ^ 2) ≤ P * Q * (6 - 3 * (a - b) ^ 2) := by linarith
    simpa [P, Q, a, b] using hfinal
  · have hiN : ¬ i ∈ Neg := by rw [hmemNeg]; linarith
    have hjP : ¬ j ∈ Pos := by rw [hmemPos]; linarith
    have hiP : (if i ∈ Pos then a ^ 2 else 0) = a ^ 2 := by
      by_cases hi : i ∈ Pos
      · rw [if_pos hi]
      · rw [hmemPos] at hi
        have ha0 : a = 0 := by linarith
        rw [if_neg (by rw [hmemPos]; linarith), ha0]; norm_num
    have hjN : (if j ∈ Neg then b ^ 2 else 0) = b ^ 2 := by
      by_cases hj : j ∈ Neg
      · rw [if_pos hj]
      · rw [hmemNeg] at hj
        have hb0 : b = 0 := by linarith
        rw [if_neg (by rw [hmemNeg]; linarith), hb0]; norm_num
    have hpiv : (if i ∈ Pos ∧ j ∈ Neg then a ^ 2 * b ^ 2 else 0) = a ^ 2 * b ^ 2 := by
      by_cases h : i ∈ Pos ∧ j ∈ Neg
      · rw [if_pos h]
      · rw [if_neg h]
        rcases not_and_or.mp h with hi | hj
        · rw [hmemPos] at hi
          have ha0 : a = 0 := by linarith
          simp [ha0]
        · rw [hmemNeg] at hj
          have hb0 : b = 0 := by linarith
          simp [hb0]
    rw [if_neg hjP, if_neg hiN]
    simp only [hjP, hiN, and_false, ↓reduceIte, add_zero, zero_add]
    dsimp [a, b] at hiP hjN hpiv
    rw [hiP, hjN, hpiv]
    have hPa : 0 ≤ P - a ^ 2 := sub_nonneg.mpr (hle_P ha_nn)
    have hQb : 0 ≤ Q - b ^ 2 := sub_nonneg.mpr (hle_Q hb_np)
    have hnonneg : 0 ≤ 2 * (P - a ^ 2) * (Q - b ^ 2) + 3 * (Q * a + P * b) ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPa) hQb) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hid2 : P * Q * (6 - 3 * (a - b) ^ 2) - (4 * P * Q - Q * a ^ 2 - P * b ^ 2 - 2 * (a ^ 2 * b ^ 2)) =
        2 * (P - a ^ 2) * (Q - b ^ 2) + 3 * (Q * a + P * b) ^ 2 -
          3 * (P + Q - 1) * (Q * a ^ 2 + P * b ^ 2) := by ring
    have hPQ0 : P + Q - 1 = 0 := by linarith
    rw [hPQ0, mul_zero, zero_mul, sub_zero] at hid2
    have hfinal : 4 * P * Q - Q * a ^ 2 - P * b ^ 2 - 2 * (a ^ 2 * b ^ 2) ≤
        P * Q * (6 - 3 * (a - b) ^ 2) := by linarith
    simpa [P, Q, a, b] using hfinal
  · have hiP : ¬ i ∈ Pos := by rw [hmemPos]; linarith
    have hjN : ¬ j ∈ Neg := by rw [hmemNeg]; linarith
    have hiN : (if i ∈ Neg then a ^ 2 else 0) = a ^ 2 := by
      by_cases hi : i ∈ Neg
      · rw [if_pos hi]
      · rw [hmemNeg] at hi
        have ha0 : a = 0 := by linarith
        rw [if_neg (by rw [hmemNeg]; linarith), ha0]; norm_num
    have hjP : (if j ∈ Pos then b ^ 2 else 0) = b ^ 2 := by
      by_cases hj : j ∈ Pos
      · rw [if_pos hj]
      · rw [hmemPos] at hj
        have hb0 : b = 0 := by linarith
        rw [if_neg (by rw [hmemPos]; linarith), hb0]; norm_num
    have hpiv : (if j ∈ Pos ∧ i ∈ Neg then b ^ 2 * a ^ 2 else 0) = b ^ 2 * a ^ 2 := by
      by_cases h : j ∈ Pos ∧ i ∈ Neg
      · rw [if_pos h]
      · rw [if_neg h]
        rcases not_and_or.mp h with hj | hi
        · rw [hmemPos] at hj
          have hb0 : b = 0 := by linarith
          simp [hb0]
        · rw [hmemNeg] at hi
          have ha0 : a = 0 := by linarith
          simp [ha0]
    rw [if_neg hiP, if_neg hjN]
    simp only [hiP, hjN, and_false, ↓reduceIte, zero_add, add_zero]
    dsimp [a, b] at hiN hjP hpiv
    rw [hiN, hjP, hpiv]
    have hPb : 0 ≤ P - b ^ 2 := sub_nonneg.mpr (hle_P hb_nn)
    have hQa : 0 ≤ Q - a ^ 2 := sub_nonneg.mpr (hle_Q ha_np)
    have hnonneg : 0 ≤ 2 * (P - b ^ 2) * (Q - a ^ 2) + 3 * (Q * b + P * a) ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPb) hQa) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hid2 : P * Q * (6 - 3 * (a - b) ^ 2) - (4 * P * Q - Q * b ^ 2 - P * a ^ 2 - 2 * (b ^ 2 * a ^ 2)) =
        2 * (P - b ^ 2) * (Q - a ^ 2) + 3 * (Q * b + P * a) ^ 2 -
          3 * (P + Q - 1) * (Q * b ^ 2 + P * a ^ 2) := by ring
    have hPQ0 : P + Q - 1 = 0 := by linarith
    rw [hPQ0, mul_zero, zero_mul, sub_zero] at hid2
    have hfinal : 4 * P * Q - Q * b ^ 2 - P * a ^ 2 - 2 * (b ^ 2 * a ^ 2) ≤
        P * Q * (6 - 3 * (a - b) ^ 2) := by linarith
    simpa [P, Q, a, b] using hfinal
  · have hiP : ¬ i ∈ Pos := by rw [hmemPos]; linarith
    have hjP : ¬ j ∈ Pos := by rw [hmemPos]; linarith
    have hiN : (if i ∈ Neg then a ^ 2 else 0) = a ^ 2 := by
      by_cases hi : i ∈ Neg
      · rw [if_pos hi]
      · rw [hmemNeg] at hi
        have ha0 : a = 0 := by linarith
        rw [if_neg (by rw [hmemNeg]; linarith), ha0]; norm_num
    have hjN : (if j ∈ Neg then b ^ 2 else 0) = b ^ 2 := by
      by_cases hj : j ∈ Neg
      · rw [if_pos hj]
      · rw [hmemNeg] at hj
        have hb0 : b = 0 := by linarith
        rw [if_neg (by rw [hmemNeg]; linarith), hb0]; norm_num
    rw [if_neg hiP, if_neg hjP]
    simp only [hiP, hjP, false_and, ↓reduceIte, add_zero, mul_zero, sub_zero]
    dsimp [a, b] at hiN hjN
    rw [hiN, hjN]
    have hrem : 0 ≤ P + Q - (a ^ 2 + b ^ 2) := by linarith [hle_Q2 ha_np hb_np]
    have hnonneg : 0 ≤ P * (2 * Q * (P + Q - (a ^ 2 + b ^ 2)) + P * (a ^ 2 + b ^ 2) + 6 * Q * (a * b)) :=
      mul_nonneg hP0 (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hQ0) hrem)
        (mul_nonneg hP0 (add_nonneg (sq_nonneg a) (sq_nonneg b))))
        (mul_nonneg (mul_nonneg (by norm_num) hQ0) (mul_nonneg_of_nonpos_of_nonpos ha_np hb_np)))
    have hid2 : P * Q * (6 - 3 * (a - b) ^ 2) - (4 * P * Q - P * (a ^ 2 + b ^ 2)) =
        P * (2 * Q * (P + Q - (a ^ 2 + b ^ 2)) + P * (a ^ 2 + b ^ 2) + 6 * Q * (a * b)) -
          (P + Q - 1) * P * (2 * Q + a ^ 2 + b ^ 2) := by ring
    have hPQ0 : P + Q - 1 = 0 := by linarith
    rw [hPQ0, zero_mul, zero_mul, sub_zero] at hid2
    have hfinal : 4 * P * Q - P * (a ^ 2 + b ^ 2) ≤ P * Q * (6 - 3 * (a - b) ^ 2) := by linarith
    simpa [P, Q, a, b] using hfinal

private lemma exists_pivot_le_three_mul {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) (u : Fin n → ℝ)
    (hu_sum : ∑ k, u k = 0) (hu_sq : ∑ k, (u k) ^ 2 = 1) :
    ∃ p q : Fin n, p < q ∧
      capVal p q w ≤ 3 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2) := by
  let Pos := Finset.univ.filter (fun k : Fin n => 0 < u k)
  let Neg := Finset.univ.filter (fun k : Fin n => u k < 0)
  let P : ℝ := ∑ p ∈ Pos, (u p) ^ 2
  let Q : ℝ := ∑ q ∈ Neg, (u q) ^ 2
  have hPQ1 : P + Q = 1 := by
    have hpart : ∀ k : Fin n, (u k) ^ 2 =
        (if 0 < u k then (u k) ^ 2 else 0) + (if u k < 0 then (u k) ^ 2 else 0) := fun k => by
      rcases lt_trichotomy (u k) 0 with hk | hk | hk
      · rw [if_neg (not_lt.mpr hk.le), if_pos hk, zero_add]
      · rw [hk]; simp
      · rw [if_pos hk, if_neg (not_lt.mpr hk.le), add_zero]
    have hsum1 : ∑ k : Fin n, (u k) ^ 2 = P + Q := by
      dsimp [P, Q, Pos, Neg]
      rw [Finset.sum_congr rfl fun k _ => hpart k, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter]
    linarith [hu_sq]
  have hP_pos : 0 < P := by
    by_contra! hle
    have hP0 : P = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hno_pos : ∀ k : Fin n, u k ≤ 0 := by
      intro k
      by_contra! hpos
      have hk_mem : k ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
      have hle_P : (u k) ^ 2 ≤ P :=
        Finset.single_le_sum (f := fun p : Fin n => (u p) ^ 2) (fun _ _ => sq_nonneg _) hk_mem
      have : 0 < (u k) ^ 2 := sq_pos_of_pos hpos
      linarith
    have hall0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), u k = 0 := by
      intro k hk
      by_contra hne
      have hkneg : u k < 0 := lt_of_le_of_ne (hno_pos k) hne
      have hsum_neg : ∑ j : Fin n, u j < ∑ _j : Fin n, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hno_pos j) ⟨k, hk, hkneg⟩
      simp only [Finset.sum_const_zero] at hsum_neg
      linarith
    have hsq0 : ∑ k : Fin n, (u k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hall0 k hk]; norm_num
    linarith
  have hQ_pos : 0 < Q := by
    by_contra! hle
    have hQ0 : Q = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hno_neg : ∀ k : Fin n, 0 ≤ u k := by
      intro k
      by_contra! hneg
      have hk_mem : k ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hneg⟩
      have hle_Q : (u k) ^ 2 ≤ Q :=
        Finset.single_le_sum (f := fun q : Fin n => (u q) ^ 2) (fun _ _ => sq_nonneg _) hk_mem
      have : 0 < (u k) ^ 2 := sq_pos_of_ne_zero hneg.ne
      linarith
    have hall0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), u k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hno_neg j).mp hu_sum
    have hsq0 : ∑ k : Fin n, (u k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hall0 k hk]; norm_num
    linarith
  let F := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2)
  have havg : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capVal p q w ≤ (P * Q) * (3 * F) := by
    have h1 : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capVal p q w =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capCost p q i j := by
      unfold capVal
      simp_rw [Finset.mul_sum]
      have hswap_qi : ∀ p ∈ Pos, ∑ q ∈ Neg, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (u p) ^ 2 * (u q) ^ 2 * (w i j * capCost p q i j) =
          ∑ i : Fin n, ∑ q ∈ Neg, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (u p) ^ 2 * (u q) ^ 2 * (w i j * capCost p q i j) :=
        fun p _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap_qi, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hswap_qj : ∀ p ∈ Pos, ∑ q ∈ Neg, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (u p) ^ 2 * (u q) ^ 2 * (w i j * capCost p q i j) =
          ∑ j ∈ Finset.univ.filter (fun j => i < j), ∑ q ∈ Neg,
            (u p) ^ 2 * (u q) ^ 2 * (w i j * capCost p q i j) :=
        fun p _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap_qj, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have h2 : (P * Q) * (3 * F) =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (P * Q * (6 - 3 * (u i - u j) ^ 2)) := by
      calc
        (P * Q) * (3 * F) = (3 * (P * Q)) *
            ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2) := by
          dsimp [F]; ring
        _ = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              w i j * (P * Q * (6 - 3 * (u i - u j) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_left
      (edge_avg_ineq u Pos Neg rfl rfl hPQ1 hij) (hw i j hij)
  have hsum_w : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 = P * Q := by
    dsimp [P, Q]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hexists : ∃ p ∈ Pos, ∃ q ∈ Neg, capVal p q w ≤ 3 * F := by
    by_contra! hgt
    have hstrict : ∀ p ∈ Pos, ∀ q ∈ Neg,
        (u p) ^ 2 * (u q) ^ 2 * (3 * F) < (u p) ^ 2 * (u q) ^ 2 * capVal p q w := by
      intro p hp q hq
      have hp0 : 0 < (u p) ^ 2 := sq_pos_of_pos (Finset.mem_filter.mp hp).2
      have hq0 : 0 < (u q) ^ 2 := sq_pos_of_ne_zero (Finset.mem_filter.mp hq).2.ne
      exact mul_lt_mul_of_pos_left (hgt p hp q hq) (mul_pos hp0 hq0)
    have hP_ne : Pos.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [P, h] at hP_pos
    have hQ_ne : Neg.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [Q, h] at hQ_pos
    have hlt_sum : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * (3 * F) <
        ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * capVal p q w := by
      refine Finset.sum_lt_sum (fun p hp => Finset.sum_le_sum fun q hq =>
          (hstrict p hp q hq).le) ?_
      obtain ⟨p0, hp0⟩ := hP_ne
      obtain ⟨q0, hq0⟩ := hQ_ne
      exact ⟨p0, hp0, Finset.sum_lt_sum (fun q hq => (hstrict p0 hp0 q hq).le)
        ⟨q0, hq0, hstrict p0 hp0 q0 hq0⟩⟩
    have hL : ∑ p ∈ Pos, ∑ q ∈ Neg, (u p) ^ 2 * (u q) ^ 2 * (3 * F) = (P * Q) * (3 * F) := by
      simp_rw [← Finset.sum_mul, hsum_w]
    linarith
  obtain ⟨p, hp, q, hq, hpq_bound⟩ := hexists
  have hp_pos := (Finset.mem_filter.mp hp).2
  have hq_neg := (Finset.mem_filter.mp hq).2
  have hpq_ne : p ≠ q := fun heq => by linarith [heq ▸ hp_pos]
  rcases lt_or_gt_of_ne hpq_ne with hpq | hqp
  · exact ⟨p, q, hpq, hpq_bound⟩
  · exact ⟨q, p, hqp, (capVal_comm q p w).symm ▸ hpq_bound⟩

private lemma minEigenvalue_τ_ge {n : ℕ} {τ : Rows n} (hn : 2 ≤ n) (ht : isPartition τ)
    (hτ0 : τ ⟨0, by omega⟩ = 2) (hτ_last : τ ⟨n - 1, by omega⟩ = 0)
    (hτ_mid : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → 1 ≤ τ i)
    (w : Fin n → Fin n → ℝ) :
    ∃ u : Fin n → ℝ, (∑ k, u k = 0) ∧ (∑ k, (u k) ^ 2 = 1) ∧
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2)) ≤
        minEigenvalue τ w := by
  let S_std : Set (Fin n → ℝ) := {u | (∑ k, u k = 0) ∧ (∑ k, (u k) ^ 2 = 1)}
  let F : (Fin n → ℝ) → ℝ := fun u =>
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * (2 - (u i - u j) ^ 2)
  have hcont : Continuous F := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_const.sub (((continuous_apply i).sub (continuous_apply j)).pow 2))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (S_std_isCompact n).exists_isMinOn (S_std_nonempty hn) hcont.continuousOn
  refine ⟨u₀, hu₀_mem.1, hu₀_mem.2, ?_⟩
  unfold minEigenvalue
  apply le_csInf
  · obtain ⟨T_can, _, _⟩ := exists_canonical_tableau hn ht hτ0 hτ_last hτ_mid
    have hne : polytabloid T_can ≠ 0 := by
      intro h0
      have h1 := polytabloid_self_row T_can
      simp [h0] at h1
    exact ⟨energy w (polytabloid T_can) / ∑ tab : Tabloid n, (polytabloid T_can tab) ^ 2,
      polytabloid T_can, Submodule.subset_span ⟨T_can, rfl⟩, hne, rfl⟩
  · rintro _ ⟨y, hy_mem, hy_ne, rfl⟩
    obtain ⟨u, hu_sum, hu_sq, hray⟩ :=
      specht_rayleigh_eq hn ht hτ0 hτ_last hτ_mid w hy_mem hy_ne
    rw [hray]
    exact hu₀_min ⟨hu_sum, hu_sq⟩

theorem main_aux : OMA.R_arxiv_2610_22151_R1.H1 := by
  intro n σ τ hs ht hd r hr hthin w hw
  have hn : 2 ≤ n := n_ge_two ht hr
  have hr0 : r = ⟨0, by omega⟩ := r_eq_zero hn ht hr hthin
  have hτ0 : τ ⟨0, by omega⟩ = 2 := hr0 ▸ hr
  have hτ1 : ∀ k ≠ (⟨0, by omega⟩ : Fin n), τ k ≤ 1 := hr0 ▸ hthin
  have hσ0 : 2 ≤ σ ⟨0, by omega⟩ := σ_zero_ge_two hn hd hτ0
  obtain ⟨hτ_last, hτ_mid⟩ := τ_last_zero_and_mid_pos hn ht hτ0 hτ1
  obtain ⟨u, hu_sum, hu_sq, hF_le⟩ :=
    minEigenvalue_τ_ge hn ht hτ0 hτ_last hτ_mid w
  obtain ⟨p, q, hpq, hcap_le⟩ := exists_pivot_le_three_mul w hw u hu_sum hu_sq
  have hlower := two_mul_minEigenvalue_le_capVal hn hs hσ0 w hw hpq.ne
  refine ⟨p, q, hpq, ?_⟩
  change 2 * minEigenvalue σ w ≤ capVal p q w ∧ capVal p q w ≤ 3 * minEigenvalue τ w
  exact ⟨hlower, hcap_le.trans (mul_le_mul_of_nonneg_left hF_le (by norm_num))⟩

end OMA.P_arxiv_2610_22151_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_22151_R1.H1 :=
  OMA.P_arxiv_2610_22151_R1_H1.main_aux
