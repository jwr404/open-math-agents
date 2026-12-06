import OMAStatements.S_mo_423860

open scoped BigOperators InnerProductSpace
open Mo423860

namespace OMA.P_mo_423860

private noncomputable def monomExp (d k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (d - k)

private lemma monomExp_injective {d : ℕ} : Function.Injective (monomExp d) := by
  intro i j hij
  have h0 := congrArg (fun f => f 0) hij
  simpa [monomExp] using h0

private noncomputable def evalHom (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun v := ∑ k : Fin (d + 1),
    (v k) • (MvPolynomial.X 0 ^ k.val * MvPolynomial.X 1 ^ (d - k.val))
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma X_pow_mul_X_pow (a b : ℕ) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ a *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ b =
    MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (1 : ℂ) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, mul_one]

private lemma evalHom_injective (d : ℕ) : Function.Injective (evalHom d) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext k
  have hcoeff := congrArg (MvPolynomial.coeff (monomExp d k.val)) hv
  simp only [evalHom, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_zero,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  have hsum :
      (∑ j : Fin (d + 1), v j *
        MvPolynomial.coeff (monomExp d k.val)
          (MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val))) = v k := by
    rw [Finset.sum_eq_single k]
    · rw [X_pow_mul_X_pow, MvPolynomial.coeff_monomial]
      simp [monomExp]
    · intro j _ hjk
      rw [X_pow_mul_X_pow, MvPolynomial.coeff_monomial, if_neg, mul_zero]
      intro h
      exact hjk (Fin.ext (monomExp_injective h))
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum] at hcoeff
  simpa using hcoeff

private def coeffNat {d : ℕ} (u : Exponents d) (k : ℕ) : ℕ :=
  if u.a ≤ k then u.c.choose (k - u.a) else 0

private noncomputable def vec {d : ℕ} (u : Exponents d) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun k : Fin (d + 1) => (coeffNat u k.val : ℂ))

private lemma evalHom_vec_clean {d : ℕ} (u : Exponents d) : evalHom d (vec u) = binary u := by
  unfold evalHom vec binary
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  rw [add_pow, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (coeffNat u k : ℂ) •
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (d - k)))]
  have htot := u.total
  have hsub :
      ∑ k ∈ Finset.range (d + 1),
        (coeffNat u k : ℂ) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (d - k)) =
      ∑ k ∈ (Finset.range (u.c + 1)).image (fun j => u.a + j),
        (coeffNat u k : ℂ) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (d - k)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro k hk hnot
      have hzero : coeffNat u k = 0 := by
        unfold coeffNat
        split_ifs with hle
        · apply Nat.choose_eq_zero_of_lt
          by_contra h
          push_neg at h
          apply hnot
          refine Finset.mem_image.mpr ⟨k - u.a, ?_, by omega⟩
          rw [Finset.mem_range]
          omega
        · rfl
      simp [hzero]
  rw [hsub, Finset.sum_image (by intro i _ j _ hij; exact Nat.add_left_cancel hij)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hd : d - (u.a + j) = u.b + (u.c - j) := by omega
  rw [hd]
  simp only [coeffNat, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [MvPolynomial.smul_eq_C_mul]
  simp only [pow_add, map_natCast]
  ring

private lemma coeffNat_mul_sum {d : ℕ} (u v : Exponents d) :
    (∑ k ∈ Finset.range (d + 1), coeffNat u k * coeffNat v k) = decorationCount u v := by
  have hu := u.total
  have hv := v.total
  unfold decorationCount
  split_ifs with hle
  · set m := d - (u.a + v.b)
    rw [Nat.add_choose_eq]
    have hsubset :
        ∑ k ∈ Finset.range (d + 1), coeffNat u k * coeffNat v k =
        ∑ k ∈ (Finset.range (m + 1)).image (fun i => u.a + i), coeffNat u k * coeffNat v k := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro k hk hnot
        unfold coeffNat
        split_ifs with h1 h2
        · have hgt : v.c < k - v.a := by
            by_contra h
            push_neg at h
            apply hnot
            refine Finset.mem_image.mpr ⟨k - u.a, ?_, by omega⟩
            rw [Finset.mem_range]
            omega
          rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
        · simp
        · simp
        · simp
    rw [hsubset, Finset.sum_image (by intro i _ j _ hij; exact Nat.add_left_cancel hij)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u.c.choose i * v.c.choose j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    unfold coeffNat
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    split_ifs with hva
    · congr 1
      have hle_vc : u.a + i - v.a ≤ v.c := by omega
      rw [← Nat.choose_symm hle_vc]
      congr 1
      omega
    · have hgt : v.c < m - i := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  · refine Finset.sum_eq_zero fun k _ => ?_
    unfold coeffNat
    split_ifs with h1 h2
    · have hgt : v.c < k - v.a := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    · simp
    · simp
    · simp

private lemma inner_vec {d : ℕ} (u v : Exponents d) :
    ⟪vec u, vec v⟫_ℂ = (decorationCount u v : ℂ) := by
  rw [PiLp.inner_apply]
  have h1 :
      (∑ k : Fin (d + 1), ⟪(vec u) k, (vec v) k⟫_ℂ) =
      ((∑ k ∈ Finset.range (d + 1), coeffNat u k * coeffNat v k : ℕ) : ℂ) := by
    simp only [vec, RCLike.inner_apply, map_natCast]
    rw [Fin.sum_univ_eq_sum_range (fun k => (coeffNat v k : ℂ) * (coeffNat u k : ℂ))]
    push_cast
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h1, coeffNat_mul_sum]

private lemma det_gram_eq_matchingBalance {d : ℕ} (t : Finset (Exponents d)) :
    (Matrix.gram ℂ (fun x : t => vec x.val)).det = (matchingBalance t : ℂ) := by
  rw [Matrix.det_apply]
  unfold matchingBalance
  simp only [Matrix.gram_apply, inner_vec, Int.cast_sum, Int.cast_mul, Int.cast_prod,
    Int.cast_natCast, Units.smul_def, zsmul_eq_mul]

private lemma linearIndependent_binary_iff {d : ℕ} (t : Finset (Exponents d)) :
    LinearIndependent ℂ (fun x : t => binary x.val) ↔ matchingBalance t ≠ 0 := by
  have hcomp : (fun x : t => binary x.val) = evalHom d ∘ (fun x : t => vec x.val) :=
    funext fun x => (evalHom_vec_clean x.val).symm
  rw [hcomp, LinearMap.linearIndependent_iff_of_injOn _ (evalHom_injective d).injOn]
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, det_gram_eq_matchingBalance]
  exact Int.cast_ne_zero

end OMA.P_mo_423860

theorem OMA.solution : type_of% @OMA.S_mo_423860.main := by
  intro d s
  set M : Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
    Submodule.span ℂ (binary '' (s : Set (Exponents d)))
  have hfin : FiniteDimensional ℂ M :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image binary)
  apply le_antisymm
  · obtain ⟨B, hBsub, hBspan, hBli⟩ :=
      exists_linearIndependent ℂ (binary '' (s : Set (Exponents d)))
    have hBfin : B.Finite := (s.finite_toSet.image binary).subset hBsub
    have hchoose : ∀ p : B, ∃ u ∈ s, binary u = p.val := fun p => hBsub p.property
    choose f hf_mem hf_eq using hchoose
    have hf_inj : Function.Injective f := by
      intro p q hpq
      apply Subtype.ext
      rw [← hf_eq p, ← hf_eq q, hpq]
    letI : Fintype B := hBfin.fintype
    let t : Finset (Exponents d) := Finset.univ.image f
    have hts : t ⊆ s := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
      exact hf_mem p
    have ht_card : t.card = Fintype.card B := Finset.card_image_of_injective _ hf_inj
    have hli_t : LinearIndependent ℂ (fun x : t => binary x.val) := by
      let e : t ≃ B :=
        { toFun := fun x =>
            ⟨binary x.val, by
              rcases Finset.mem_image.mp x.property with ⟨p, _, hx⟩
              rw [← hx, hf_eq p]
              exact p.property⟩
          invFun := fun p => ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩
          left_inv := fun x => by
            rcases Finset.mem_image.mp x.property with ⟨p, _, hx⟩
            apply Subtype.ext
            dsimp
            have h1 : (⟨binary x.val, by
              rw [← hx, hf_eq p]
              exact p.property⟩ : B) = p := Subtype.ext (by dsimp; rw [← hx, hf_eq p])
            rw [h1, hx]
          right_inv := fun p => by
            apply Subtype.ext
            exact hf_eq p }
      have hcomp : (fun x : t => binary x.val) = ((↑) : B → MvPolynomial (Fin 2) ℂ) ∘ e := by
        ext x
        rfl
      rw [hcomp]
      exact hBli.comp e e.injective
    have hmb : matchingBalance t ≠ 0 :=
      (OMA.P_mo_423860.linearIndependent_binary_iff t).mp hli_t
    have hrank_le : Module.finrank ℂ M ≤ t.card := by
      have hspan_eq : M = Submodule.span ℂ B := hBspan.symm
      rw [hspan_eq, ht_card]
      have hle := finrank_span_le_card (R := ℂ) B
      simpa [Set.toFinset_card] using hle
    refine le_trans hrank_le ?_
    have hmem : t ∈ s.powerset := Finset.mem_powerset.mpr hts
    have hle_sup := Finset.le_sup (f := fun t => if matchingBalance t = 0 then 0 else t.card) hmem
    simpa [hmb] using hle_sup
  · refine Finset.sup_le fun t ht => ?_
    split_ifs with hmb
    · exact Nat.zero_le _
    · have hts : t ⊆ s := Finset.mem_powerset.mp ht
      have hli : LinearIndependent ℂ (fun x : t => binary x.val) :=
        (OMA.P_mo_423860.linearIndependent_binary_iff t).mpr hmb
      let g : t → M := fun x =>
        ⟨binary x.val, Submodule.subset_span ⟨x.val, hts x.property, rfl⟩⟩
      have hli_M : LinearIndependent ℂ g := by
        have hcomp : M.subtype ∘ g = (fun x : t => binary x.val) := rfl
        exact hli.of_comp M.subtype
      simpa using hli_M.fintype_card_le_finrank
