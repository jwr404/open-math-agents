import OMAReductions.R_mo_448220_R1

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace OMA.P_mo_448220_R1_H1

section CharTwo

private lemma mod2_add_self {k : Type*} {V : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] (v : V) : v + v = 0 := by
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  calc v + v = (2 : ℕ) • v := (two_nsmul v).symm
    _ = (2 : k) • v := (Nat.cast_smul_eq_nsmul k 2 v).symm
    _ = (0 : k) • v := by rw [h2]
    _ = 0 := zero_smul k v

private lemma mod2_neg_eq {k : Type*} {V : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] (v : V) : -v = v :=
  neg_eq_iff_add_eq_zero.mpr (mod2_add_self (k := k) v)

private lemma units_smul_eq_self {k G : Type} [Field k] [CharP k 2] [Group G]
    {X Y : Rep k G} (u : ℤˣ) (f : X ⟶ Y) : u • f = f := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul]
    ext1
    apply Representation.IntertwiningMap.ext
    ext x
    change -(f.hom x) = f.hom x
    exact mod2_neg_eq (k := k) (f.hom x)

end CharTwo

section CyclicTwo

private lemma regular_ext {G k : Type} [Group G] [Field k]
    {A : Rep k G} {f f' : Rep.leftRegular k G ⟶ A}
    (h : f.hom (MonoidAlgebra.single 1 1) = f'.hom (MonoidAlgebra.single 1 1)) : f = f' :=
  (Rep.leftRegularHomEquiv A).injective h

private lemma regular_generator {G k : Type} [Group G] [Field k] {A : Rep k G} (v : A) :
    (Rep.leftRegularHom A v).hom (MonoidAlgebra.single 1 1) = v := by
  simp

private lemma g_ne_one {G : Type} [Group G] [Fintype G] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) : g ≠ 1 := by
  intro h1
  have hall : (Finset.univ : Finset G) = {1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    obtain ⟨m, rfl⟩ := hg x
    simp [h1]
  have hcard : Fintype.card G = 1 := by
    rw [← Finset.card_univ, hall, Finset.card_singleton]
  omega

private lemma g_sq_eq_one {G : Type} [Group G] [Fintype G] (hG : Fintype.card G = 2)
    (g : G) : g ^ 2 = 1 := by
  simpa [hG] using pow_card_eq_one (x := g)

private lemma univ_eq_pair {G : Type} [DecidableEq G] [Group G] [Fintype G]
    (hG : Fintype.card G = 2) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (Finset.univ : Finset G) = {1, g} := by
  have hg1 : g ≠ 1 := g_ne_one hG g hg
  have hsub : ({1, g} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({1, g} : Finset G).card = (Finset.univ : Finset G).card := by
    rw [Finset.card_pair hg1.symm, Finset.card_univ, hG]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

private lemma leftRegular_ρ_single {G k : Type} [Group G] [Field k] (x y : G) :
    (Rep.leftRegular k G).ρ x (MonoidAlgebra.single y (1 : k)) =
      MonoidAlgebra.single (x * y) (1 : k) :=
  Representation.ofMulAction_single x y (1 : k)

private lemma d_succ_apply_single {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (n m : ℕ) :
    ((Rep.FiniteCyclicGroup.resolution k g hg).complex.d (n + 1) n).hom
        (MonoidAlgebra.single (g ^ m) (1 : k)) =
      MonoidAlgebra.single (g ^ m) (1 : k) + MonoidAlgebra.single (g ^ (m + 1)) (1 : k) := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let K := P.complex
  have hrel : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
  have hd_e : (K.d (n + 1) n).hom (MonoidAlgebra.single 1 (1 : k)) =
      MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k) := by
    have hK : K.d (n + 1) n =
        if Even (n + 1) then (Rep.leftRegular k G).norm
        else Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G) := by
      dsimp only [K, P, Rep.FiniteCyclicGroup.resolution,
        Rep.FiniteCyclicGroup.chainComplexFunctor]
      rw [HomologicalComplex.alternatingConst_d]
      exact if_pos hrel
    rw [hK]
    by_cases he : Even (n + 1)
    · rw [if_pos he]
      change ((Rep.leftRegular k G).norm).hom (MonoidAlgebra.single 1 (1 : k)) = _
      rw [Rep.norm_apply, Representation.norm, LinearMap.coe_sum, Finset.sum_apply,
        univ_eq_pair hG g hg, Finset.sum_pair (g_ne_one hG g hg).symm]
      rw [leftRegular_ρ_single, leftRegular_ρ_single, mul_one, mul_one]
      rfl
    · rw [if_neg he]
      change ((Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G)).hom
        (MonoidAlgebra.single 1 (1 : k))) = _
      have hsub : ((Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G)).hom
          (MonoidAlgebra.single 1 (1 : k))) =
          (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 (1 : k)) -
            MonoidAlgebra.single 1 (1 : k) := rfl
      rw [hsub, leftRegular_ρ_single, mul_one, sub_eq_add_neg, mod2_neg_eq (k := k), add_comm]
      rfl
  have hcomm : (K.d (n + 1) n).hom (MonoidAlgebra.single (g ^ m) (1 : k)) =
      (Rep.leftRegular k G).ρ (g ^ m)
        ((K.d (n + 1) n).hom (MonoidAlgebra.single 1 (1 : k))) := by
    have hmul : (MonoidAlgebra.single (g ^ m) (1 : k) : K.X (n + 1)) =
        (K.X (n + 1)).ρ (g ^ m) (MonoidAlgebra.single 1 (1 : k)) := by
      change MonoidAlgebra.single (g ^ m) (1 : k) =
        (Rep.leftRegular k G).ρ (g ^ m) (MonoidAlgebra.single 1 (1 : k))
      rw [leftRegular_ρ_single, mul_one]
    rw [hmul]
    exact Rep.hom_comm_apply (K.d (n + 1) n) (g ^ m) (MonoidAlgebra.single 1 (1 : k))
  rw [hcomm, hd_e]
  change (Rep.leftRegular k G).ρ (g ^ m)
      (MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k)) = _
  rw [map_add, leftRegular_ρ_single, leftRegular_ρ_single, mul_one, ← pow_succ]

end CyclicTwo

section CoassociativeCoproduct

private lemma ιTensorObj_ρ_apply {G k : Type} [CommGroup G] [Field k]
    (K₁ K₂ : ChainComplex (Rep k G) ℕ) {i₁ i₂ j : ℕ} (h : i₁ + i₂ = j)
    (x : G) (u : K₁.X i₁) (v : K₂.X i₂) :
    ((K₁ ⊗ K₂).X j).ρ x ((ιTensorObj K₁ K₂ i₁ i₂ j h).hom (u ⊗ₜ[k] v)) =
      (ιTensorObj K₁ K₂ i₁ i₂ j h).hom ((K₁.X i₁).ρ x u ⊗ₜ[k] (K₂.X i₂).ρ x v) := by
  rw [← Rep.hom_comm_apply]
  rfl

private noncomputable def Δf {G k : Type} [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.X n ⟶
      ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex).X n :=
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  Rep.leftRegularHom _
    (∑ i : Fin (n + 1),
      (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
        ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
          (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))))

private noncomputable def eX {G k : Type} [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a : ℕ) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.X a :=
  MonoidAlgebra.single 1 (1 : k)

private noncomputable def egX {G k : Type} [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (a m : ℕ) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex.X a :=
  MonoidAlgebra.single (g ^ m) (1 : k)

private lemma Δf_comm_rhs {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    (Δf g hg n).hom ((K.d (n + 1) n).hom (eX (k := k) g hg (n + 1))) =
      ∑ i : Fin (n + 1),
        (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) i +
            egX (k := k) g hg i 1 ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) := by
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  have hd0 : (K.d (n + 1) n).hom (eX (k := k) g hg (n + 1)) =
      eX (k := k) g hg n + egX (k := k) g hg n 1 := by
    have hds := d_succ_apply_single (k := k) hG g hg n 0
    rw [pow_zero, zero_add] at hds
    exact hds
  change (Δf g hg n).hom ((K.d (n + 1) n).hom (eX (k := k) g hg (n + 1))) = _
  rw [hd0, map_add]
  have hΔ0 : (Δf g hg n).hom (eX (k := k) g hg n) =
      ∑ i : Fin (n + 1),
        (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) i) := by
    change (Rep.leftRegularHom _ _).hom (MonoidAlgebra.single 1 (1 : k)) = _
    rw [regular_generator]
    rfl
  have hΔ1 : (Δf g hg n).hom (egX (k := k) g hg n 1) =
      ∑ i : Fin (n + 1),
        (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (egX (k := k) g hg i 1 ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) := by
    have hmul : egX (k := k) g hg n 1 = (K.X n).ρ g (eX (k := k) g hg n) := by
      change MonoidAlgebra.single (g ^ 1) (1 : k) =
        (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 (1 : k))
      rw [leftRegular_ρ_single, mul_one, pow_one]
    rw [hmul, Rep.hom_comm_apply, hΔ0, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ιTensorObj_ρ_apply]
    have hleft : (K.X i).ρ g (eX (k := k) g hg i) = egX (k := k) g hg i 1 := by
      change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 (1 : k)) =
        MonoidAlgebra.single (g ^ 1) (1 : k)
      rw [leftRegular_ρ_single, mul_one, pow_one]
    have hright : (K.X (n - i)).ρ g (egX (k := k) g hg (n - i) i) =
        egX (k := k) g hg (n - i) (i + 1) := by
      change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)) =
        MonoidAlgebra.single (g ^ ((i : ℕ) + 1)) (1 : k)
      rw [leftRegular_ρ_single, ← pow_succ']
    rw [hleft, hright]
  rw [hΔ0, hΔ1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add]

private lemma Δf_comm_d1 {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    let c := ComplexShape.down ℕ
    (∑ j : Fin (n + 2),
      (mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c j (n + 1 - j) n).hom
        (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j)) =
      ∑ i : Fin (n + 1),
        (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          ((eX (k := k) g hg i + egX (k := k) g hg i 1) ⊗ₜ[k]
            egX (k := k) g hg (n - i) (i + 1)) := by
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let c := ComplexShape.down ℕ
  change (∑ j : Fin (n + 2),
      (mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c j (n + 1 - j) n).hom
        (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j)) = _
  rw [Fin.sum_univ_succ]
  have hzero : mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c 0 (n + 1 - 0) n = 0 := by
    apply mapBifunctor.d₁_eq_zero
    intro hrel
    change _ + 1 = 0 at hrel
    omega
  have hz0 : (mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c 0
      (n + 1 - 0) n).hom
        (eX (k := k) g hg 0 ⊗ₜ[k] egX (k := k) g hg (n + 1 - 0) 0) = 0 := by
    rw [hzero]
    rfl
  rw [Fin.val_zero, hz0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ]
  have hrel : c.Rel (i.val + 1) i.val := rfl
  have hpi : ComplexShape.π c c c ⟨i.val, n - i.val⟩ = n := by
    change i.val + (n - i.val) = n
    omega
  have hsub_eq : n + 1 - (i.val + 1) = n - i.val := by omega
  have hd1 := mapBifunctor.d₁_eq K K (curriedTensor (Rep k G)) c hrel (n - i.val) n hpi
  rw [units_smul_eq_self] at hd1
  have hterm1 :
      mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c (i.val + 1) (n + 1 - (i.val + 1)) n =
        (K.d (i.val + 1) i.val ▷ K.X (n - i.val)) ≫
          ιTensorObj K K i.val (n - i.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) := by
    rw [hsub_eq]
    exact hd1
  change (mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c (i.val + 1) (n + 1 - (i.val + 1)) n).hom
      (eX (k := k) g hg (i.val + 1) ⊗ₜ[k] egX (k := k) g hg (n + 1 - (i.val + 1)) (i.val + 1)) = _
  rw [hterm1]
  change (ιTensorObj K K i.val (n - i.val) n _).hom
    (((K.d (i.val + 1) i.val).hom (eX (k := k) g hg (i.val + 1))) ⊗ₜ[k]
      egX (k := k) g hg (n - i.val) (i.val + 1)) = _
  have hd_e : (K.d (i.val + 1) i.val).hom (eX (k := k) g hg (i.val + 1)) =
      eX (k := k) g hg i.val + egX (k := k) g hg i.val 1 := by
    have hds := d_succ_apply_single (k := k) hG g hg i.val 0
    rw [pow_zero, zero_add] at hds
    exact hds
  rw [hd_e]

private lemma Δf_comm_d2 {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    let c := ComplexShape.down ℕ
    (∑ j : Fin (n + 2),
      (mapBifunctor.d₂ K K (curriedTensor (Rep k G)) c j (n + 1 - j) n).hom
        (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j)) =
      ∑ i : Fin (n + 1),
        (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (eX (k := k) g hg i ⊗ₜ[k]
            (egX (k := k) g hg (n - i) i + egX (k := k) g hg (n - i) (i + 1))) := by
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let c := ComplexShape.down ℕ
  change (∑ j : Fin (n + 2),
      (mapBifunctor.d₂ K K (curriedTensor (Rep k G)) c j (n + 1 - j) n).hom
        (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j)) = _
  rw [Fin.sum_univ_castSucc]
  have hzero :
      mapBifunctor.d₂ K K (curriedTensor (Rep k G)) c (n + 1) (n + 1 - (n + 1)) n = 0 := by
    apply mapBifunctor.d₂_eq_zero
    rw [Nat.sub_self]
    intro hrel
    change _ + 1 = 0 at hrel
    omega
  have hz0 : (mapBifunctor.d₂ K K (curriedTensor (Rep k G)) c
      (n + 1) (n + 1 - (n + 1)) n).hom
        (eX (k := k) g hg (n + 1) ⊗ₜ[k] egX (k := k) g hg (n + 1 - (n + 1)) (n + 1)) = 0 := by
    rw [hzero]
    rfl
  rw [Fin.val_last, hz0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrel : c.Rel (n + 1 - i.val) (n - i.val) := by
    change (n - i.val) + 1 = n + 1 - i.val
    omega
  have hpi : ComplexShape.π c c c ⟨i.val, n - i.val⟩ = n := by
    change i.val + (n - i.val) = n
    omega
  have hd2 := mapBifunctor.d₂_eq K K (curriedTensor (Rep k G)) c i.val hrel n hpi
  rw [units_smul_eq_self] at hd2
  change (mapBifunctor.d₂ K K (curriedTensor (Rep k G)) c i.val (n + 1 - i.val) n).hom
      (eX (k := k) g hg i.val ⊗ₜ[k] egX (k := k) g hg (n + 1 - i.val) i.val) = _
  rw [hd2]
  change (ιTensorObj K K i.val (n - i.val) n _).hom
    (eX (k := k) g hg i.val ⊗ₜ[k]
      ((K.d (n + 1 - i.val) (n - i.val)).hom (egX (k := k) g hg (n + 1 - i.val) i.val))) = _
  have hd_m : (K.d (n + 1 - i.val) (n - i.val)).hom (egX (k := k) g hg (n + 1 - i.val) i.val) =
      egX (k := k) g hg (n - i.val) i.val + egX (k := k) g hg (n - i.val) (i.val + 1) := by
    have hm : n + 1 - i.val = (n - i.val) + 1 := by omega
    change (K.d (n + 1 - i.val) (n - i.val)).hom (MonoidAlgebra.single (g ^ i.val) (1 : k)) =
      MonoidAlgebra.single (g ^ i.val) (1 : k) + MonoidAlgebra.single (g ^ (i.val + 1)) (1 : k)
    rw [hm]
    exact d_succ_apply_single (k := k) hG g hg (n - i.val) i.val
  rw [hd_m]

private lemma Δf_comm {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    Δf g hg (n + 1) ≫
        ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
          (Rep.FiniteCyclicGroup.resolution k g hg).complex).d (n + 1) n =
      (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (n + 1) n ≫ Δf g hg n := by
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let c := ComplexShape.down ℕ
  apply regular_ext
  change (((K ⊗ K).d (n + 1) n).hom ((Δf g hg (n + 1)).hom (eX (k := k) g hg (n + 1)))) =
      (Δf g hg n).hom ((K.d (n + 1) n).hom (eX (k := k) g hg (n + 1)))
  have hLHS :
      (((K ⊗ K).d (n + 1) n).hom ((Δf g hg (n + 1)).hom (eX (k := k) g hg (n + 1)))) =
        ∑ i : Fin (n + 1),
          (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
            (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) i +
              egX (k := k) g hg i 1 ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) := by
    have hΔsucc : (Δf g hg (n + 1)).hom (eX (k := k) g hg (n + 1)) =
        ∑ j : Fin (n + 2),
          (ιTensorObj K K j (n + 1 - j) (n + 1) (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom
            (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j) := by
      change (Rep.leftRegularHom _ _).hom (MonoidAlgebra.single 1 (1 : k)) = _
      rw [regular_generator]
      rfl
    rw [hΔsucc, map_sum]
    have hd_split : (K ⊗ K).d (n + 1) n =
        mapBifunctor.D₁ K K (curriedTensor (Rep k G)) c (n + 1) n +
          mapBifunctor.D₂ K K (curriedTensor (Rep k G)) c (n + 1) n := rfl
    have hterm (j : Fin (n + 2)) :
        ((K ⊗ K).d (n + 1) n).hom
            ((ιTensorObj K K j (n + 1 - j) (n + 1) (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom
              (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j)) =
          (mapBifunctor.d₁ K K (curriedTensor (Rep k G)) c j (n + 1 - j) n).hom
              (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j) +
          (mapBifunctor.d₂ K K (curriedTensor (Rep k G)) c j (n + 1 - j) n).hom
              (eX (k := k) g hg j ⊗ₜ[k] egX (k := k) g hg (n + 1 - j) j) := by
      change (ιTensorObj K K j (n + 1 - j) (n + 1) _ ≫ (K ⊗ K).d (n + 1) n).hom _ = _
      rw [hd_split, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
      rfl
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Δf_comm_d1 hG g hg n, Δf_comm_d2 hG g hg n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
    congr 1
    calc (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1) +
            egX (k := k) g hg i 1 ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) +
          (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) i +
            eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1))
        = (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1) +
            eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) +
            (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) i +
              egX (k := k) g hg i 1 ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) := by abel
      _ = 0 + (eX (k := k) g hg i ⊗ₜ[k] egX (k := k) g hg (n - i) i +
            egX (k := k) g hg i 1 ⊗ₜ[k] egX (k := k) g hg (n - i) (i + 1)) := by
            rw [mod2_add_self (k := k)]
      _ = _ := zero_add _
  rw [hLHS, Δf_comm_rhs hG g hg n]

private noncomputable def Δhom {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (Rep.FiniteCyclicGroup.resolution k g hg).complex ⟶
      (Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        (Rep.FiniteCyclicGroup.resolution k g hg).complex where
  f := Δf g hg
  comm' := by
    rintro i j ⟨rfl⟩
    exact Δf_comm hG g hg j

private lemma term23_eq {G k : Type} [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    {n m₁₂ a₁ a₂ a₃ b₁ b₂ b₃ m' : ℕ}
    (ha1 : a₁ + a₂ = m₁₂) (ha2 : m₁₂ + a₃ = n)
    (hc1 : b₂ + b₃ = m') (hc2 : b₁ + m' = n)
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃)
    (x y z : G) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    ((ιTensorObj K K a₁ a₂ m₁₂ ha1 ▷ K.X a₃) ≫
        ιTensorObj (K ⊗ K) K m₁₂ a₃ n ha2 ≫
        (α_ K K K).hom.f n).hom
      ((MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single y (1 : k)) ⊗ₜ[k]
        MonoidAlgebra.single z (1 : k)) =
    ((K.X b₁ ◁ ιTensorObj K K b₂ b₃ m' hc1) ≫
        ιTensorObj K (K ⊗ K) b₁ m' n hc2).hom
      (MonoidAlgebra.single x (1 : k) ⊗ₜ[k]
        (MonoidAlgebra.single y (1 : k) ⊗ₜ[k] MonoidAlgebra.single z (1 : k))) := by
  subst h₁ h₂ h₃ ha1 hc1
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let c := ComplexShape.down ℕ
  let F := curriedTensor (Rep k G)
  have hr : ComplexShape.r c c c c c (a₁, a₂, a₃) = n := by
    change (a₁ + a₂) + a₃ = n
    exact ha2
  have h1 :
      (ιTensorObj K K a₁ a₂ (a₁ + a₂) rfl ▷ K.X a₃) ≫
          ιTensorObj (K ⊗ K) K (a₁ + a₂) a₃ n ha2 =
        mapBifunctor₁₂.ι F F K K K c c a₁ a₂ a₃ n hr :=
    (mapBifunctor₁₂.ι_eq F F K K K c c a₁ a₂ a₃ (a₁ + a₂) n rfl ha2).symm
  have h2 :
      (K.X a₁ ◁ ιTensorObj K K a₂ a₃ (a₂ + a₃) rfl) ≫
          ιTensorObj K (K ⊗ K) a₁ (a₂ + a₃) n hc2 =
        mapBifunctor₂₃.ι F F K K K c c c a₁ a₂ a₃ n hr :=
    (mapBifunctor₂₃.ι_eq F F K K K c c c a₁ a₂ a₃ (a₂ + a₃) n rfl hc2).symm
  have hassoc :
      mapBifunctor₁₂.ι F F K K K c c a₁ a₂ a₃ n hr ≫
          (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) K K K c c c n).hom =
        (α_ (K.X a₁) (K.X a₂) (K.X a₃)).hom ≫
          mapBifunctor₂₃.ι F F K K K c c c a₁ a₂ a₃ n hr :=
    ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso (Rep k G)) K K K c c c a₁ a₂ a₃ n hr
  change (((ιTensorObj K K a₁ a₂ (a₁ + a₂) rfl ▷ K.X a₃) ≫
      ιTensorObj (K ⊗ K) K (a₁ + a₂) a₃ n ha2) ≫
      (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) K K K c c c n).hom).hom _ = _
  rw [h1, hassoc, ← h2]
  rfl

private noncomputable def lhsTerm {G k : Type} [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ)
    (m : Fin (n + 1)) (i : Fin (m + 1)) :
    ↑(((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
          (Rep.FiniteCyclicGroup.resolution k g hg).complex)).X n) :=
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  ((ιTensorObj K K i (m - i) m (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) ▷ K.X (n - m)) ≫
      ιTensorObj (K ⊗ K) K m (n - m) n (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)) ≫
      (α_ K K K).hom.f n).hom
    ((eX g hg i ⊗ₜ[k] egX g hg (m - i) i) ⊗ₜ[k] egX g hg (n - m) m)

private noncomputable def rhsTerm {G k : Type} [CommGroup G] [Fintype G] [Field k]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ)
    (i : Fin (n + 1)) (j : Fin (n - i + 1)) :
    ↑(((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
        ((Rep.FiniteCyclicGroup.resolution k g hg).complex ⊗
          (Rep.FiniteCyclicGroup.resolution k g hg).complex)).X n) :=
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  ((K.X i ◁ ιTensorObj K K j (n - i - j) (n - i)
      (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))) ≫
    ιTensorObj K (K ⊗ K) i (n - i) n
      (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
    (eX g hg i ⊗ₜ[k] (egX g hg j i ⊗ₜ[k] egX g hg (n - i - j) (i + j)))

private lemma hΔ_eX {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    ((Δhom (k := k) hG g hg).f m).hom (eX g hg m) =
      ∑ i : Fin (m + 1),
        (ιTensorObj K K i (m - i) m (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (eX g hg i ⊗ₜ[k] egX g hg (m - i) i) := by
  change (Rep.leftRegularHom _ _).hom (MonoidAlgebra.single 1 (1 : k)) = _
  rw [regular_generator]
  rfl

private lemma Δ_coassoc_lhs {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    let Δ := Δhom (k := k) hG g hg
    ((Δ ▷ K).f n ≫ (α_ K K K).hom.f n).hom ((Δ.f n).hom (eX g hg n)) =
      ∑ m : Fin (n + 1), ∑ i : Fin (m + 1), lhsTerm (k := k) g hg n m i := by
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let Δ := Δhom (k := k) hG g hg
  let c := ComplexShape.down ℕ
  change ((α_ K K K).hom.f n).hom (((Δ ▷ K).f n).hom ((Δ.f n).hom (eX g hg n))) = _
  rw [hΔ_eX hG g hg n, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmap :
      ((Δ ▷ K).f n).hom
          ((ιTensorObj K K m (n - m) n (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))).hom
            (eX g hg m ⊗ₜ[k] egX g hg (n - m) m)) =
        (ιTensorObj (K ⊗ K) K m (n - m) n (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))).hom
          ((Δ.f m).hom (eX g hg m) ⊗ₜ[k] egX g hg (n - m) m) := by
    change (ιTensorObj K K m (n - m) n _ ≫ (mapBifunctorMap Δ (𝟙 K) (curriedTensor (Rep k G)) c).f n).hom
      (eX g hg m ⊗ₜ[k] egX g hg (n - m) m) = _
    rw [ι_mapBifunctorMap]
    rfl
  rw [hmap, hΔ_eX hG g hg m, TensorProduct.sum_tmul, map_sum, map_sum]
  rfl

private lemma Δ_coassoc_rhs {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
    let Δ := Δhom (k := k) hG g hg
    ((K ◁ Δ).f n).hom ((Δ.f n).hom (eX g hg n)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n - i + 1), rhsTerm (k := k) g hg n i j := by
  let K := (Rep.FiniteCyclicGroup.resolution k g hg).complex
  let Δ := Δhom (k := k) hG g hg
  let c := ComplexShape.down ℕ
  have hΔn0 : (Δ.f n).hom (eX g hg n) =
      ∑ i : Fin (n + 1),
        (ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (eX g hg i ⊗ₜ[k] egX g hg (n - i) i) := hΔ_eX hG g hg n
  change ((K ◁ Δ).f n).hom ((Δ.f n).hom (eX g hg n)) = _
  rw [hΔn0, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmap :
      ((K ◁ Δ).f n).hom
          ((ιTensorObj K K i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
            (eX g hg i ⊗ₜ[k] egX g hg (n - i) i)) =
        (ιTensorObj K (K ⊗ K) i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (eX g hg i ⊗ₜ[k] (Δ.f (n - i)).hom (egX g hg (n - i) i)) := by
    change (ιTensorObj K K i (n - i) n _ ≫ (mapBifunctorMap (𝟙 K) Δ (curriedTensor (Rep k G)) c).f n).hom
      (eX g hg i ⊗ₜ[k] egX g hg (n - i) i) = _
    rw [ι_mapBifunctorMap]
    rfl
  have hΔ_eg :
      (Δ.f (n - i)).hom (egX g hg (n - i) i) =
        ∑ j : Fin (n - i + 1),
          (ιTensorObj K K j (n - i - j) (n - i)
            (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).hom
            (egX g hg j i ⊗ₜ[k] egX g hg (n - i - j) (i + j)) := by
    have hmul : egX g hg (n - i) i = (K.X (n - i)).ρ (g ^ (i : ℕ)) (eX g hg (n - i)) := by
      change MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k) =
        (Rep.leftRegular k G).ρ (g ^ (i : ℕ)) (MonoidAlgebra.single 1 (1 : k))
      rw [leftRegular_ρ_single, mul_one]
    rw [hmul, Rep.hom_comm_apply, hΔ_eX hG g hg (n - i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ιTensorObj_ρ_apply]
    have hleft : (K.X j).ρ (g ^ (i : ℕ)) (eX g hg j) = egX g hg j i := by
      change (Rep.leftRegular k G).ρ (g ^ (i : ℕ)) (MonoidAlgebra.single 1 (1 : k)) =
        MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k)
      rw [leftRegular_ρ_single, mul_one]
    have hright : (K.X (n - i - j)).ρ (g ^ (i : ℕ)) (egX g hg (n - i - j) j) =
        egX g hg (n - i - j) (i + j) := by
      change (Rep.leftRegular k G).ρ (g ^ (i : ℕ)) (MonoidAlgebra.single (g ^ (j : ℕ)) (1 : k)) =
        MonoidAlgebra.single (g ^ ((i : ℕ) + (j : ℕ))) (1 : k)
      rw [leftRegular_ρ_single, ← pow_add]
    rw [hleft, hright]
  rw [hmap, hΔ_eg, TensorProduct.tmul_sum, map_sum]
  rfl

private lemma Δ_coassoc {G k : Type} [DecidableEq G] [CommGroup G] [Fintype G]
    [Field k] [CharP k 2] (hG : Fintype.card G = 2)
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    let P := Rep.FiniteCyclicGroup.resolution k g hg
    let Δ := Δhom hG g hg
    Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
      Δ ≫ P.complex ◁ Δ := by
  let P := Rep.FiniteCyclicGroup.resolution k g hg
  let K := P.complex
  let Δ := Δhom (k := k) hG g hg
  apply HomologicalComplex.Hom.ext
  funext n
  apply regular_ext
  change ((Δ ▷ K).f n ≫ (α_ K K K).hom.f n).hom ((Δ.f n).hom (eX g hg n)) =
      ((K ◁ Δ).f n).hom ((Δ.f n).hom (eX g hg n))
  rw [Δ_coassoc_lhs hG g hg n, Δ_coassoc_rhs hG g hg n]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun ⟨m, i⟩ _ =>
      ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt))⟩,
       ⟨m.val - i.val, by dsimp; have := i.isLt; have := m.isLt; omega⟩⟩)
    (fun ⟨i, j⟩ _ =>
      ⟨⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩,
       ⟨i.val, by dsimp; have := j.isLt; omega⟩⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, i⟩ _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro ⟨i, j⟩ _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · rintro ⟨m, i⟩ _
    refine Sigma.ext (Fin.ext (by have := i.isLt; dsimp; omega)) ?_
    refine (Fin.heq_ext_iff (by have := i.isLt; dsimp; omega)).mpr ?_
    rfl
  · rintro ⟨i, j⟩ _
    refine Sigma.ext (Fin.ext rfl) ?_
    refine (Fin.heq_ext_iff rfl).mpr ?_
    dsimp
    omega
  · rintro ⟨m, i⟩ _
    have hm1 : i.val + (m.val - i.val) = m.val := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
    dsimp only [lhsTerm, rhsTerm]
    have hexp : egX (k := k) g hg (n - i.val - (m.val - i.val)) (i.val + (m.val - i.val)) =
        egX (k := k) g hg (n - i.val - (m.val - i.val)) m.val := by
      change MonoidAlgebra.single (g ^ (i.val + (m.val - i.val))) (1 : k) =
        MonoidAlgebra.single (g ^ m.val) (1 : k)
      rw [hm1]
    rw [hexp]
    exact term23_eq g hg hm1 (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
      (by have := i.isLt; have := m.isLt; omega) (by have := i.isLt; have := m.isLt; omega)
      rfl rfl (by have := i.isLt; have := m.isLt; omega) 1 (g ^ i.val) (g ^ m.val)

end CoassociativeCoproduct

private theorem main_aux : OMA.R_mo_448220_R1.H1 := by
  intro G k _ _ _ _ hG g hg
  classical
  refine ⟨Δhom (k := k) hG g hg, ?_, Δ_coassoc hG g hg⟩
  intro n
  rfl

end OMA.P_mo_448220_R1_H1

theorem OMA.solution : OMA.R_mo_448220_R1.H1 :=
  OMA.P_mo_448220_R1_H1.main_aux
