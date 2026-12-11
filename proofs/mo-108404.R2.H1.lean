import OMAReductions.R_mo_108404_R2

namespace OMA_mo_108404_R2_H1

open scoped TensorProduct

section ScalarHelpers

lemma smul_module_comm {k H V : Type} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]
    (c : k) (h : H) (v : V) : h • (c • v) = c • (h • v) := by
  have hc : c • (1 : H) = algebraMap k H c := Algebra.smul_def c 1 |>.trans (mul_one _)
  calc
    h • (c • v) = h • ((c • (1 : H)) • v) := by rw [smul_assoc, one_smul]
    _ = (h * (c • (1 : H))) • v := smul_smul h (c • (1 : H)) v
    _ = ((c • (1 : H)) * h) • v := by rw [hc, ← Algebra.commutes]
    _ = (c • h) • v := by rw [smul_mul_assoc, one_mul]
    _ = c • (h • v) := smul_assoc c h v

def hMulLin {k H V : Type} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]
    (h : H) : V →ₗ[k] V where
  toFun v := h • v
  map_add' _ _ := smul_add h _ _
  map_smul' c v := by
    simp only [RingHom.id_apply]
    exact smul_module_comm c h v

lemma hMulLin_one {k H V : Type} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V] :
    (hMulLin (1 : H) : V →ₗ[k] V) = LinearMap.id := by
  ext v; simp [hMulLin]

lemma hMulLin_mul {k H V : Type} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V] (a b : H) :
    (hMulLin (a * b) : V →ₗ[k] V) = hMulLin a ∘ₗ hMulLin b := by
  ext v; simp [hMulLin, mul_smul]

end ScalarHelpers

section ColModule

structure Col (k : Type) (n : ℕ) where
  vec : Fin n → k

instance {k : Type} {n : ℕ} [Field k] : Zero (Col k n) := ⟨⟨0⟩⟩
instance {k : Type} {n : ℕ} [Field k] : Add (Col k n) := ⟨fun x y => ⟨x.vec + y.vec⟩⟩
instance {k : Type} {n : ℕ} [Field k] : Neg (Col k n) := ⟨fun x => ⟨-x.vec⟩⟩
instance {k : Type} {n : ℕ} [Field k] : Sub (Col k n) := ⟨fun x y => ⟨x.vec - y.vec⟩⟩
instance {k : Type} {n : ℕ} [Field k] : SMul ℕ (Col k n) := ⟨fun m x => ⟨m • x.vec⟩⟩
instance {k : Type} {n : ℕ} [Field k] : SMul ℤ (Col k n) := ⟨fun m x => ⟨m • x.vec⟩⟩

lemma Col.ext' {k : Type} {n : ℕ} {x y : Col k n} (h : ∀ i, x.vec i = y.vec i) : x = y := by
  cases x; cases y; simp only [Col.mk.injEq]; exact funext h

instance {k : Type} {n : ℕ} [Field k] : AddCommGroup (Col k n) :=
  Function.Injective.addCommGroup Col.vec (fun _ _ h => Col.ext' (congrFun h))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma Col.add_vec {k : Type} {n : ℕ} [Field k] (x y : Col k n) : (x + y).vec = x.vec + y.vec := rfl
lemma Col.zero_vec {k : Type} {n : ℕ} [Field k] : (0 : Col k n).vec = 0 := rfl
lemma Col.neg_vec {k : Type} {n : ℕ} [Field k] (x : Col k n) : (-x).vec = -x.vec := rfl

section ColInstances
variable {k H : Type} [Field k] [Ring H] [Algebra k H] {n : ℕ} (π : H →ₐ[k] Matrix (Fin n) (Fin n) k)

def colModuleH : Module H (Col k n) where
  smul h x := ⟨Matrix.mulVec (π h) x.vec⟩
  one_smul x := congrArg Col.mk (by rw [map_one, Matrix.one_mulVec])
  mul_smul a b x := by
    change Col.mk (Matrix.mulVec (π (a * b)) x.vec) = Col.mk (Matrix.mulVec (π a) (Matrix.mulVec (π b) x.vec))
    rw [map_mul, Matrix.mulVec_mulVec]
  smul_zero h := congrArg Col.mk (Matrix.mulVec_zero (π h))
  smul_add h x y := congrArg Col.mk (Matrix.mulVec_add (π h) x.vec y.vec)
  add_smul a b x := by
    change Col.mk (Matrix.mulVec (π (a + b)) x.vec) = Col.mk (Matrix.mulVec (π a) x.vec + Matrix.mulVec (π b) x.vec)
    rw [map_add, Matrix.add_mulVec]
  zero_smul x := congrArg Col.mk (by rw [map_zero, Matrix.zero_mulVec])

instance colModuleK {k : Type} {n : ℕ} [Field k] : Module k (Col k n) where
  smul c x := ⟨c • x.vec⟩
  one_smul x := congrArg Col.mk (one_smul k x.vec)
  mul_smul a b x := congrArg Col.mk (mul_smul a b x.vec)
  smul_zero c := congrArg Col.mk (smul_zero c)
  smul_add c x y := congrArg Col.mk (smul_add c x.vec y.vec)
  add_smul a b x := congrArg Col.mk (add_smul a b x.vec)
  zero_smul x := congrArg Col.mk (zero_smul k x.vec)

lemma col_isScalarTower :
    @IsScalarTower k H (Col k n) _ (colModuleH π).toSMul colModuleK.toSMul := by
  let _ := colModuleH π
  refine ⟨fun c h x => ?_⟩
  change Col.mk (Matrix.mulVec (π (c • h)) x.vec) = Col.mk (c • Matrix.mulVec (π h) x.vec)
  rw [map_smul, Matrix.smul_mulVec]

def colLinearEquivFun : Col k n ≃ₗ[k] (Fin n → k) where
  toFun x := x.vec
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma col_finrank : Module.finrank k (Col k n) = n := by
  rw [(colLinearEquivFun (k := k) (n := n)).finrank_eq, Module.finrank_fin_fun]

end ColInstances

end ColModule

section HopfCharacters

structure HopfChar (k H : Type) [CommSemiring k] [Semiring H] [Algebra k H] where
  toAlgHom : H →ₐ[k] k

lemma HopfChar.ext {k H : Type} [CommSemiring k] [Semiring H] [Algebra k H]
    {χ ψ : HopfChar k H} (h : χ.toAlgHom = ψ.toAlgHom) : χ = ψ := by
  cases χ; cases ψ; simp only [HopfChar.mk.injEq]; exact h

section CharGroup
variable {k H : Type} [Field k] [Ring H] [HopfAlgebra k H]

private def charMulAlgHom (χ ψ : HopfChar k H) : H →ₐ[k] k :=
  (Algebra.TensorProduct.lmul' k (S := k)).comp
    ((Algebra.TensorProduct.map χ.toAlgHom ψ.toAlgHom).comp (Bialgebra.comulAlgHom k H))

private lemma charMul_apply (χ ψ : HopfChar k H) (h : H) :
    (charMulAlgHom χ ψ) h =
      ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
        (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap))
          (Coalgebra.comul (R := k) h) := rfl

private def charInvAlgHom (χ : HopfChar k H) : H →ₐ[k] k :=
  AlgHom.ofLinearMap
    (χ.toAlgHom.toLinearMap.comp (HopfAlgebra.antipode k))
    (by simp [HopfAlgebra.antipode_one])
    (fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        HopfAlgebra.antipode_mul_antidistrib, map_mul, mul_comm])

private def tripleMulL (χ ψ φ : HopfChar k H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] k :=
  (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
    (TensorProduct.map
      ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
        (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap))
      φ.toAlgHom.toLinearMap)

private def tripleMulR (χ ψ φ : HopfChar k H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] k :=
  (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
    (TensorProduct.map
      χ.toAlgHom.toLinearMap
      ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
        (TensorProduct.map ψ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap)))

private lemma tripleMulL_eq_tripleMulR (χ ψ φ : HopfChar k H) :
    tripleMulR χ ψ φ = (tripleMulL χ ψ φ).comp (TensorProduct.assoc k H H H).symm.toLinearMap := by
  apply TensorProduct.ext'
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [tripleMulL, tripleMulR, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_assoc]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

instance : Group (HopfChar k H) where
  mul χ ψ := ⟨charMulAlgHom χ ψ⟩
  one := ⟨Bialgebra.counitAlgHom k H⟩
  inv χ := ⟨charInvAlgHom χ⟩
  mul_assoc χ ψ φ := by
    apply HopfChar.ext; ext h
    have hL : charMulAlgHom ⟨charMulAlgHom χ ψ⟩ φ h =
        tripleMulL χ ψ φ ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h)) := by
      have h1 : TensorProduct.map (charMulAlgHom χ ψ).toLinearMap φ.toAlgHom.toLinearMap =
          (TensorProduct.map
            ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
              (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap))
            φ.toAlgHom.toLinearMap) ∘ₗ (Coalgebra.comul (R := k)).rTensor H := by
        apply TensorProduct.ext'
        intro a b
        rfl
      rw [charMul_apply, LinearMap.comp_apply, h1]
      rfl
    have hR : charMulAlgHom χ ⟨charMulAlgHom ψ φ⟩ h =
        tripleMulR χ ψ φ ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul (R := k) h)) := by
      have h1 : TensorProduct.map χ.toAlgHom.toLinearMap (charMulAlgHom ψ φ).toLinearMap =
          (TensorProduct.map
            χ.toAlgHom.toLinearMap
            ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
              (TensorProduct.map ψ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap))) ∘ₗ
            (Coalgebra.comul (R := k)).lTensor H := by
        apply TensorProduct.ext'
        intro a b
        rfl
      rw [charMul_apply, LinearMap.comp_apply, h1]
      rfl
    change charMulAlgHom ⟨charMulAlgHom χ ψ⟩ φ h = charMulAlgHom χ ⟨charMulAlgHom ψ φ⟩ h
    rw [hL, hR, tripleMulL_eq_tripleMulR, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Coalgebra.coassoc_symm_apply]
  one_mul χ := by
    apply HopfChar.ext; ext h
    change charMulAlgHom ⟨Bialgebra.counitAlgHom k H⟩ χ h = χ.toAlgHom h
    have h1 : TensorProduct.map (Bialgebra.counitAlgHom k H).toLinearMap χ.toAlgHom.toLinearMap =
        TensorProduct.map (LinearMap.id : k →ₗ[k] k) χ.toAlgHom.toLinearMap ∘ₗ
          (Coalgebra.counit (R := k)).rTensor H := by
      apply TensorProduct.ext'
      intro a b
      rfl
    rw [charMul_apply, LinearMap.comp_apply, h1, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  mul_one χ := by
    apply HopfChar.ext; ext h
    change charMulAlgHom χ ⟨Bialgebra.counitAlgHom k H⟩ h = χ.toAlgHom h
    have h1 : TensorProduct.map χ.toAlgHom.toLinearMap (Bialgebra.counitAlgHom k H).toLinearMap =
        TensorProduct.map χ.toAlgHom.toLinearMap (LinearMap.id : k →ₗ[k] k) ∘ₗ
          (Coalgebra.counit (R := k)).lTensor H := by
      apply TensorProduct.ext'
      intro a b
      rfl
    rw [charMul_apply, LinearMap.comp_apply, h1, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
    simp
  inv_mul_cancel χ := by
    apply HopfChar.ext; ext h
    change charMulAlgHom ⟨charInvAlgHom χ⟩ χ h = Bialgebra.counitAlgHom k H h
    rw [charMul_apply]
    let r := Coalgebra.Repr.arbitrary k h
    have h1 : Coalgebra.comul (R := k) h = ∑ i ∈ r.index, r.left i ⊗ₜ[k] r.right i := r.eq.symm
    rw [h1, map_sum]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    have hterm : ∀ i ∈ r.index,
        (Algebra.TensorProduct.lmul' k (S := k)) (charInvAlgHom χ (r.left i) ⊗ₜ[k] χ.toAlgHom (r.right i)) =
          χ.toAlgHom (HopfAlgebra.antipode k (r.left i) * r.right i) := by
      intro i _
      rw [Algebra.TensorProduct.lmul'_apply_tmul]
      change χ.toAlgHom (HopfAlgebra.antipode k (r.left i)) * χ.toAlgHom (r.right i) = _
      rw [map_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum,
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r, χ.toAlgHom.commutes]
    rfl

end CharGroup

section CharEquiv
variable {k H : Type} [Field k] [Ring H] [Algebra k H]
  {m : ℕ} {r : Fin m → ℕ} (hr : ∀ i, NeZero (r i))
  (e : H ≃ₐ[k] Π i : Fin m, Matrix (Fin (r i)) (Fin (r i)) k)

private def matEval00 (n : ℕ) (hn : n = 1) : Matrix (Fin n) (Fin n) k →ₐ[k] k where
  toFun M := M ⟨0, hn ▸ Nat.zero_lt_one⟩ ⟨0, hn ▸ Nat.zero_lt_one⟩
  map_one' := by simp
  map_mul' A B := by
    simp only [Matrix.mul_apply]
    have huniv : (Finset.univ : Finset (Fin n)) = {⟨0, hn ▸ Nat.zero_lt_one⟩} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext
      omega
    rw [huniv, Finset.sum_singleton]
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' c := by simp [Matrix.algebraMap_eq_diagonal]

private lemma pi_eval_algHom_char_unique
    (φ : (Π i : Fin m, Matrix (Fin (r i)) (Fin (r i)) k) →ₐ[k] k) :
    ∃! i : Fin m, φ (Pi.single i 1) = 1 := by
  let p : Fin m → Π j : Fin m, Matrix (Fin (r j)) (Fin (r j)) k := fun i => Pi.single i 1
  have hp_idem : ∀ i, p i * p i = p i := fun i => by
    ext j a b
    by_cases h : j = i
    · subst h; simp [p]
    · simp [p, Pi.single_eq_of_ne h]
  have hp_orth : ∀ i j, i ≠ j → p i * p j = 0 := fun i j hij => by
    ext l a b
    by_cases h1 : l = i
    · subst h1
      have hs := Pi.single_eq_of_ne (M := fun t => Matrix (Fin (r t)) (Fin (r t)) k) hij
        (1 : Matrix (Fin (r j)) (Fin (r j)) k)
      simp only [p, Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply, Matrix.zero_apply,
        hs]
    · simp [p, Pi.single_eq_of_ne h1]
  have hp_sum : ∑ i : Fin m, p i = 1 := by
    ext j a b
    simp [p, Finset.sum_apply]
  have h01 : ∀ i, φ (p i) = 0 ∨ φ (p i) = 1 := by
    intro i
    have hi : φ (p i) ^ 2 = φ (p i) := by rw [pow_two, ← map_mul, hp_idem]
    exact eq_zero_or_one_of_sq_eq_self hi
  have hsum1 : ∑ i : Fin m, φ (p i) = 1 := by rw [← map_sum, hp_sum, map_one]
  have hex : ∃ i : Fin m, φ (p i) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin m, φ (p i) = 0 := Finset.sum_eq_zero fun i _ => h i
    rw [h0] at hsum1
    exact zero_ne_one hsum1
  obtain ⟨i, hi0⟩ := hex
  have hi1 : φ (p i) = 1 := (h01 i).resolve_left hi0
  refine ⟨i, hi1, fun j hj => ?_⟩
  by_contra hji
  have := congrArg φ (hp_orth i j (Ne.symm hji))
  rw [map_mul, hi1, hj, mul_one, map_zero] at this
  exact one_ne_zero this

private lemma char_factor_rank_one
    (hr : ∀ i, NeZero (r i))
    (φ : (Π i : Fin m, Matrix (Fin (r i)) (Fin (r i)) k) →ₐ[k] k)
    {i : Fin m} (hi : φ (Pi.single i 1) = 1) : r i = 1 := by
  by_contra hne
  have hpos : 0 < r i := (hr i).pos
  have hge2 : 2 ≤ r i := by omega
  let E : Fin (r i) → Fin (r i) → (Π j : Fin m, Matrix (Fin (r j)) (Fin (r j)) k) :=
    fun x y => Pi.single i (Matrix.of fun u v => if u = x ∧ v = y then 1 else 0)
  have hE_mul : ∀ a b c : Fin (r i), E a b * E b c = E a c := by
    intro a b c
    ext j u v
    by_cases hj : j = i
    · subst hj
      simp only [E, Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single b]
      · split_ifs <;> simp_all
      · intro x _ hx; simp [hx]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · simp [E, Pi.single_eq_of_ne hj]
  have hE_orth : ∀ a b c d : Fin (r i), b ≠ c → E a b * E c d = 0 := by
    intro a b c d hbc
    ext j u v
    by_cases hj : j = i
    · subst hj
      simp only [E, Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Matrix.of_apply,
        Pi.zero_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases h1 : x = b
        · subst h1; simp [hbc]
        · simp [h1]
    · simp [E, Pi.single_eq_of_ne hj]
  let a0 : Fin (r i) := ⟨0, by omega⟩
  let a1 : Fin (r i) := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := by intro h; exact absurd (congrArg Fin.val h) Nat.zero_ne_one
  have hφ_eq : ∀ c : Fin (r i), φ (E c c) = φ (E a0 a0) := by
    intro c
    have h1 := congrArg φ (hE_mul a0 c a0)
    have h2 := congrArg φ (hE_mul c a0 c)
    rw [map_mul] at h1 h2
    rw [← h2, mul_comm, h1]
  have hφ_sq : φ (E a0 a0) * φ (E a0 a0) = 0 := by
    calc
      φ (E a0 a0) * φ (E a0 a0) = φ (E a0 a0) * φ (E a1 a1) := by rw [hφ_eq a1]
      _ = φ (E a0 a0 * E a1 a1) := (map_mul _ _ _).symm
      _ = φ 0 := by rw [hE_orth a0 a0 a1 a1 ha01]
      _ = 0 := map_zero φ
  have hφ0 : φ (E a0 a0) = 0 := mul_self_eq_zero.mp hφ_sq
  have hsumE : (∑ c : Fin (r i), E c c) = Pi.single i 1 := by
    ext j u v
    by_cases hj : j = i
    · subst hj
      simp only [E, Finset.sum_apply, Pi.single_eq_same, Matrix.sum_apply, Matrix.of_apply,
        Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp
      · simp only [huv, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ => by
          by_cases hcu : u = c
          · subst hcu; simp [Ne.symm huv]
          · simp [hcu]
    · simp [E, Finset.sum_apply, Pi.single_eq_of_ne hj]
  have h10 : (1 : k) = 0 := by
    calc
      (1 : k) = φ (Pi.single i 1) := hi.symm
      _ = φ (∑ c : Fin (r i), E c c) := by rw [hsumE]
      _ = ∑ c : Fin (r i), φ (E c c) := map_sum _ _ _
      _ = ∑ _c : Fin (r i), (0 : k) := Finset.sum_congr rfl fun c _ => by rw [hφ_eq c, hφ0]
      _ = 0 := Finset.sum_const_zero
  exact one_ne_zero h10

private noncomputable def hopfCharEquiv
    (hr : ∀ i, NeZero (r i))
    (e : H ≃ₐ[k] Π i : Fin m, Matrix (Fin (r i)) (Fin (r i)) k) :
    HopfChar k H ≃ {i : Fin m // r i = 1} where
  toFun χ :=
    let φ := χ.toAlgHom.comp e.symm.toAlgHom
    let i := Classical.choose (pi_eval_algHom_char_unique φ)
    ⟨i, char_factor_rank_one hr φ (Classical.choose_spec (pi_eval_algHom_char_unique φ)).1⟩
  invFun s :=
    ⟨(matEval00 (r s.1) s.2).comp ((Pi.evalAlgHom k _ s.1).comp e.toAlgHom)⟩
  left_inv χ := by
    apply HopfChar.ext; ext h
    dsimp only
    let φ := χ.toAlgHom.comp e.symm.toAlgHom
    let hi := Classical.choose_spec (pi_eval_algHom_char_unique φ)
    set i := Classical.choose (pi_eval_algHom_char_unique φ)
    set hri : r i = 1 := char_factor_rank_one hr φ hi.1
    change (matEval00 (r i) hri) (e h i) = χ.toAlgHom h
    have hmul : Pi.single i (1 : Matrix (Fin (r i)) (Fin (r i)) k) * e h =
        (e h i ⟨0, hri ▸ Nat.zero_lt_one⟩ ⟨0, hri ▸ Nat.zero_lt_one⟩) •
          Pi.single i (1 : Matrix (Fin (r i)) (Fin (r i)) k) := by
      ext j a b
      by_cases hj : j = i
      · subst hj
        have ha : a = ⟨0, hri ▸ Nat.zero_lt_one⟩ := by ext; omega
        have hb : b = ⟨0, hri ▸ Nat.zero_lt_one⟩ := by ext; omega
        subst ha hb
        simp
      · simp [Pi.single_eq_of_ne hj]
    have hφ := congrArg φ hmul
    rw [map_mul, hi.1, one_mul, map_smul, hi.1, smul_eq_mul, mul_one] at hφ
    simpa [φ, matEval00] using hφ.symm
  right_inv s := by
    rcases s with ⟨i, hi⟩
    apply Subtype.ext
    dsimp only
    let χ : HopfChar k H := ⟨(matEval00 (r i) hi).comp ((Pi.evalAlgHom k _ i).comp e.toAlgHom)⟩
    let φ := χ.toAlgHom.comp e.symm.toAlgHom
    have hSpec := Classical.choose_spec (pi_eval_algHom_char_unique φ)
    refine (hSpec.2 i ?_).symm
    change (matEval00 (r i) hi) (e (e.symm (Pi.single i 1)) i) = 1
    simp [matEval00]

end CharEquiv

end HopfCharacters

section AdjointEnd

structure AdEnd (k H V : Type) [Semiring k] [AddCommMonoid V] [Module k V] where
  toLin : V →ₗ[k] V

lemma AdEnd.ext' {k H V : Type} [Semiring k] [AddCommMonoid V] [Module k V]
    {f g : AdEnd k H V} (h : f.toLin = g.toLin) : f = g := by
  cases f; cases g; simp only [AdEnd.mk.injEq]; exact h

instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : Zero (AdEnd k H V) := ⟨⟨0⟩⟩
instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : Add (AdEnd k H V) :=
  ⟨fun f g => ⟨f.toLin + g.toLin⟩⟩
instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : Neg (AdEnd k H V) :=
  ⟨fun f => ⟨-f.toLin⟩⟩
instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : Sub (AdEnd k H V) :=
  ⟨fun f g => ⟨f.toLin - g.toLin⟩⟩
instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : SMul ℕ (AdEnd k H V) :=
  ⟨fun n f => ⟨n • f.toLin⟩⟩
instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : SMul ℤ (AdEnd k H V) :=
  ⟨fun z f => ⟨z • f.toLin⟩⟩

instance {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : AddCommGroup (AdEnd k H V) :=
  Function.Injective.addCommGroup AdEnd.toLin (fun _ _ h => AdEnd.ext' h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

section AdInstances
variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]

def adPhi : H →ₗ[k] H →ₗ[k] (V →ₗ[k] V) →ₗ[k] (V →ₗ[k] V) where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun f => hMulLin a ∘ₗ f ∘ₗ hMulLin (HopfAlgebra.antipode k b)
          map_add' := fun f g => by ext v; simp [hMulLin]
          map_smul' := fun c f => by
            ext v
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
              RingHom.id_apply, hMulLin, LinearMap.coe_mk, AddHom.coe_mk]
            exact smul_module_comm c a _ }
      map_add' := fun b₁ b₂ => by
        ext f v
        simp [map_add, hMulLin, add_smul, map_add, smul_add]
      map_smul' := fun c b => by
        ext f v
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.coe_comp, Function.comp_apply, hMulLin, map_smul, smul_assoc, map_smul]
        exact smul_module_comm c a _ }
  map_add' a₁ a₂ := by
    ext b f v
    simp [hMulLin, add_smul]
  map_smul' c a := by
    ext b f v
    simp [hMulLin, smul_assoc]

lemma adPhi_apply (a b : H) (f : V →ₗ[k] V) (v : V) :
    adPhi (V := V) a b f v = a • f (HopfAlgebra.antipode k b • v) := rfl

def adAct (h : H) : (V →ₗ[k] V) →ₗ[k] (V →ₗ[k] V) :=
  TensorProduct.lift (adPhi (k := k) (H := H) (V := V)) (Coalgebra.comul (R := k) h)

lemma adAct_one (f : V →ₗ[k] V) : adAct (k := k) (H := H) 1 f = f := by
  ext v
  simp [adAct, Bialgebra.comul_one, Algebra.TensorProduct.one_def, adPhi_apply,
    HopfAlgebra.antipode_one]

lemma adAct_mul (a b : H) (f : V →ₗ[k] V) :
    adAct (k := k) (H := H) (a * b) f = adAct a (adAct b f) := by
  rw [adAct, Bialgebra.comul_mul]
  change (TensorProduct.lift (adPhi (k := k) (H := H) (V := V))
    (Coalgebra.comul (R := k) a * Coalgebra.comul (R := k) b)) f =
    (TensorProduct.lift (adPhi (k := k) (H := H) (V := V)) (Coalgebra.comul (R := k) a))
      ((TensorProduct.lift (adPhi (k := k) (H := H) (V := V)) (Coalgebra.comul (R := k) b)) f)
  induction (Coalgebra.comul (R := k) a) using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ y₁ =>
    induction (Coalgebra.comul (R := k) b) using TensorProduct.induction_on with
    | zero => simp
    | tmul x₂ y₂ =>
      ext v
      simp [Algebra.TensorProduct.tmul_mul_tmul, adPhi_apply,
        HopfAlgebra.antipode_mul_antidistrib, mul_smul]
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply, ht₁, ht₂]
  | add s₁ s₂ hs₁ hs₂ =>
    simp only [add_mul, map_add, LinearMap.add_apply, hs₁, hs₂]

instance adModuleK {k H V : Type} [Field k] [AddCommGroup V] [Module k V] : Module k (AdEnd k H V) where
  smul c f := ⟨c • f.toLin⟩
  one_smul f := congrArg AdEnd.mk (one_smul k f.toLin)
  mul_smul a b f := congrArg AdEnd.mk (mul_smul a b f.toLin)
  smul_zero c := congrArg AdEnd.mk (smul_zero c)
  smul_add c f g := congrArg AdEnd.mk (smul_add c f.toLin g.toLin)
  add_smul a b f := congrArg AdEnd.mk (add_smul a b f.toLin)
  zero_smul f := congrArg AdEnd.mk (zero_smul k f.toLin)

noncomputable instance adModuleH : Module H (AdEnd k H V) where
  smul h f := ⟨adAct h f.toLin⟩
  one_smul f := congrArg AdEnd.mk (adAct_one f.toLin)
  mul_smul a b f := congrArg AdEnd.mk (adAct_mul a b f.toLin)
  smul_zero h := congrArg AdEnd.mk (map_zero (adAct (k := k) (H := H) (V := V) h))
  smul_add h f g := congrArg AdEnd.mk (map_add (adAct (k := k) (H := H) (V := V) h) f.toLin g.toLin)
  add_smul a b f := congrArg AdEnd.mk (by
    change adAct (a + b) f.toLin = adAct a f.toLin + adAct b f.toLin
    simp [adAct, map_add])
  zero_smul f := congrArg AdEnd.mk (by simp [adAct, map_zero])

instance ad_isScalarTower : IsScalarTower k H (AdEnd k H V) := by
  refine ⟨fun c h f => ?_⟩
  apply AdEnd.ext'; ext v
  change (adAct (c • h) f.toLin) v = c • (adAct h f.toLin) v
  simp [adAct, map_smul]

def adEndLinearEquiv : AdEnd k H V ≃ₗ[k] (V →ₗ[k] V) where
  toFun f := f.toLin
  invFun f := ⟨f⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AdInstances

end AdjointEnd

section Twisting
variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]

noncomputable def twistEnd (χ : HopfChar k H) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map χ.toAlgHom (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

lemma twistEnd_apply (χ : HopfChar k H) (h : H) :
    twistEnd χ h = (Algebra.TensorProduct.lid k H)
      (TensorProduct.map χ.toAlgHom.toLinearMap LinearMap.id (Coalgebra.comul (R := k) h)) := rfl

lemma twistEnd_one : twistEnd (k := k) (H := H) 1 = AlgHom.id k H := by
  ext h
  rw [twistEnd_apply]
  have h1 : TensorProduct.map (1 : HopfChar k H).toAlgHom.toLinearMap (LinearMap.id : H →ₗ[k] H) =
      TensorProduct.map (LinearMap.id : k →ₗ[k] k) (LinearMap.id : H →ₗ[k] H) ∘ₗ
        (Coalgebra.counit (R := k)).rTensor H := by
    apply TensorProduct.ext'
    intro a b
    rfl
  rw [LinearMap.congr_fun h1 (Coalgebra.comul (R := k) h), LinearMap.comp_apply,
    Coalgebra.rTensor_counit_comul]
  simp

lemma twistEnd_mul (χ ψ : HopfChar k H) :
    twistEnd (χ * ψ) = (twistEnd ψ).comp (twistEnd χ) := by
  ext h
  let mL : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
    (Algebra.TensorProduct.lid k H).toLinearMap.comp
      (TensorProduct.map
        ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
          (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap))
        LinearMap.id)
  let mR : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (Algebra.TensorProduct.lid k H).toLinearMap.comp
      (TensorProduct.map χ.toAlgHom.toLinearMap
        ((Algebra.TensorProduct.lid k H).toLinearMap.comp
          (TensorProduct.map ψ.toAlgHom.toLinearMap LinearMap.id)))
  have hmLR : mR = mL.comp (TensorProduct.assoc k H H H).symm.toLinearMap := by
    apply TensorProduct.ext'
    intro a x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      simp only [mL, mR, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lid_tmul, mul_smul]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hL : twistEnd (χ * ψ) h = mL ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h)) := by
    have hf : TensorProduct.map (charMulAlgHom χ ψ).toLinearMap (LinearMap.id : H →ₗ[k] H) =
        (TensorProduct.map
          ((Algebra.TensorProduct.lmul' k (S := k)).toLinearMap.comp
            (TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap))
          LinearMap.id) ∘ₗ (Coalgebra.comul (R := k)).rTensor H := by
      apply TensorProduct.ext'
      intro a b
      rfl
    have hmul : (χ * ψ).toAlgHom = charMulAlgHom χ ψ := rfl
    rw [twistEnd_apply, hmul, LinearMap.congr_fun hf (Coalgebra.comul (R := k) h)]
    rfl
  have hR : (twistEnd ψ) (twistEnd χ h) =
      mR ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul (R := k) h)) := by
    have hf : (TensorProduct.map (LinearMap.id : k →ₗ[k] k) (twistEnd ψ).toLinearMap) ∘ₗ
        TensorProduct.map χ.toAlgHom.toLinearMap (LinearMap.id : H →ₗ[k] H) =
        TensorProduct.map χ.toAlgHom.toLinearMap
          ((Algebra.TensorProduct.lid k H).toLinearMap.comp
            (TensorProduct.map ψ.toAlgHom.toLinearMap LinearMap.id)) ∘ₗ
          (Coalgebra.comul (R := k)).lTensor H := by
      apply TensorProduct.ext'
      intro a b
      rfl
    have hlid : ∀ t : k ⊗[k] H,
        (twistEnd ψ) (Algebra.TensorProduct.lid k H t) =
          Algebra.TensorProduct.lid k H (TensorProduct.map (LinearMap.id : k →ₗ[k] k) (twistEnd ψ).toLinearMap t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c b => simp [map_smul]
      | add x y hx hy => simp [map_add, hx, hy]
    conv_lhs => rhs; rw [twistEnd_apply]
    rw [hlid, ← LinearMap.comp_apply, hf]
    rfl
  rw [hL, show (twistEnd ψ).comp (twistEnd χ) h = (twistEnd ψ) (twistEnd χ h) from rfl, hR, hmLR]
  exact congrArg mL (Coalgebra.coassoc_symm_apply h).symm

structure Twist (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H] (χ : HopfChar k H) where
  of : V

lemma Twist.ext' {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    {x y : Twist k H V χ} (h : x.of = y.of) : x = y := by
  cases x; cases y; simp only [Twist.mk.injEq]; exact h

instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : Zero (Twist k H V χ) := ⟨⟨0⟩⟩
instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : Add (Twist k H V χ) := ⟨fun x y => ⟨x.of + y.of⟩⟩
instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : Neg (Twist k H V χ) := ⟨fun x => ⟨-x.of⟩⟩
instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : Sub (Twist k H V χ) := ⟨fun x y => ⟨x.of - y.of⟩⟩
instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : SMul ℕ (Twist k H V χ) := ⟨fun n x => ⟨n • x.of⟩⟩
instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : SMul ℤ (Twist k H V χ) := ⟨fun z x => ⟨z • x.of⟩⟩

instance {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : AddCommGroup (Twist k H V χ) :=
  Function.Injective.addCommGroup Twist.of (fun _ _ h => Twist.ext' h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma Twist.of_add {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] (x y : Twist k H V χ) : (x + y).of = x.of + y.of := rfl

lemma Twist.of_zero {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H] {χ : HopfChar k H}
    [AddCommGroup V] : (0 : Twist k H V χ).of = 0 := rfl

section TwistInstances
variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]

instance twistModuleK (χ : HopfChar k H) : Module k (Twist k H V χ) where
  smul c x := ⟨c • x.of⟩
  one_smul x := congrArg Twist.mk (one_smul k x.of)
  mul_smul a b x := congrArg Twist.mk (mul_smul a b x.of)
  smul_zero c := congrArg Twist.mk (smul_zero c)
  smul_add c x y := congrArg Twist.mk (smul_add c x.of y.of)
  add_smul a b x := congrArg Twist.mk (add_smul a b x.of)
  zero_smul x := congrArg Twist.mk (zero_smul k x.of)

noncomputable instance twistModuleH (χ : HopfChar k H) : Module H (Twist k H V χ) where
  smul h x := ⟨twistEnd χ h • x.of⟩
  one_smul x := congrArg Twist.mk (by rw [map_one, one_smul])
  mul_smul a b x := congrArg Twist.mk (by
    change twistEnd χ (a * b) • x.of = twistEnd χ a • (twistEnd χ b • x.of)
    rw [map_mul, mul_smul])
  smul_zero h := congrArg Twist.mk (smul_zero (twistEnd χ h))
  smul_add h x y := congrArg Twist.mk (smul_add (twistEnd χ h) x.of y.of)
  add_smul a b x := congrArg Twist.mk (by
    change twistEnd χ (a + b) • x.of = twistEnd χ a • x.of + twistEnd χ b • x.of
    rw [map_add, add_smul])
  zero_smul x := congrArg Twist.mk (by rw [map_zero, zero_smul])

instance twist_isScalarTower (χ : HopfChar k H) :
    IsScalarTower k H (Twist k H V χ) := by
  refine ⟨fun c h x => ?_⟩
  change Twist.mk (twistEnd χ (c • h) • x.of) = Twist.mk (c • (twistEnd χ h • x.of))
  rw [map_smul, smul_assoc]

lemma twistEnd_inv_comp (χ : HopfChar k H) :
    (twistEnd χ).comp (twistEnd χ⁻¹) = AlgHom.id k H := by
  rw [← twistEnd_mul, inv_mul_cancel, twistEnd_one]

lemma twistEnd_comp_inv (χ : HopfChar k H) :
    (twistEnd χ⁻¹).comp (twistEnd χ) = AlgHom.id k H := by
  rw [← twistEnd_mul, mul_inv_cancel, twistEnd_one]

lemma twistEnd_surjective (χ : HopfChar k H) : Function.Surjective (twistEnd (k := k) (H := H) χ) := by
  intro h
  refine ⟨twistEnd χ⁻¹ h, ?_⟩
  exact AlgHom.congr_fun (twistEnd_inv_comp χ) h

omit [Module k V] [IsScalarTower k H V] in
lemma twist_isSimpleModule (χ : HopfChar k H) (hV : IsSimpleModule H V) :
    IsSimpleModule H (Twist k H V χ) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  obtain ⟨hNontriv, hSurj⟩ := (isSimpleModule_iff_toSpanSingleton_surjective (R := H) (M := V)).mp hV
  refine ⟨?_, ?_⟩
  · obtain ⟨v₁, v₂, hne⟩ := hNontriv
    exact ⟨⟨v₁⟩, ⟨v₂⟩, fun h => hne (congrArg Twist.of h)⟩
  · intro x hx w
    have hx0 : x.of ≠ 0 := fun h => hx (Twist.ext' h)
    obtain ⟨h, hh⟩ := hSurj x.of hx0 w.of
    obtain ⟨h', hh'⟩ := twistEnd_surjective χ h
    refine ⟨h', ?_⟩
    apply Twist.ext'
    change twistEnd χ h' • x.of = w.of
    rw [hh']
    exact hh

end TwistInstances

section AdjointTwistEquiv
variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]

private lemma adAct_eq_char_smul_iff (f : V →ₗ[k] V) (χ : HopfChar k H) :
    (∀ h : H, adAct (k := k) (H := H) h f = χ.toAlgHom h • f) ↔
      (∀ (h : H) (v : V), f (twistEnd χ h • v) = h • f v) := by
  constructor
  · intro had h v
    let B : H →ₗ[k] H →ₗ[k] V :=
      { toFun := fun a =>
          { toFun := fun b => (adAct (k := k) (H := H) a f) (b • v)
            map_add' := fun b₁ b₂ => by simp [add_smul]
            map_smul' := fun c b => by simp [smul_assoc] }
        map_add' := fun a₁ a₂ => by ext b; simp [adAct, map_add]
        map_smul' := fun c a => by ext b; simp [adAct, map_smul] }
    let L₁ : H ⊗[k] H →ₗ[k] V := TensorProduct.lift B
    let L₂ : H ⊗[k] H →ₗ[k] V :=
      { toFun := fun t => f (((Algebra.TensorProduct.lid k H).toLinearMap
          (TensorProduct.map χ.toAlgHom.toLinearMap LinearMap.id t)) • v)
        map_add' := fun x y => by
          change f (((Algebra.TensorProduct.lid k H)
            (TensorProduct.map χ.toAlgHom.toLinearMap LinearMap.id (x + y))) • v) = _
          rw [map_add, map_add, add_smul, map_add]
          rfl
        map_smul' := fun c x => by
          change f (((Algebra.TensorProduct.lid k H)
            (TensorProduct.map χ.toAlgHom.toLinearMap LinearMap.id (c • x))) • v) = _
          rw [LinearMap.map_smul, _root_.map_smul (Algebra.TensorProduct.lid k H) c, smul_assoc,
            f.map_smul]
          rfl }
    have hL12 : L₁ = L₂ := by
      apply TensorProduct.ext'
      intro a b
      change (adAct (k := k) (H := H) a f) (b • v) = f ((χ.toAlgHom a • b) • v)
      rw [had a, LinearMap.smul_apply, smul_assoc, ← map_smul]
    let innerR (a₁ : H) : H →ₗ[k] H →ₗ[k] V :=
      { toFun := fun a₂ =>
          { toFun := fun b => a₁ • f (HopfAlgebra.antipode k a₂ • (b • v))
            map_add' := fun b₁ b₂ => by simp [add_smul]
            map_smul' := fun c b => by
              simp only [RingHom.id_apply]
              rw [smul_assoc, smul_module_comm c (HopfAlgebra.antipode k a₂) (b • v),
                map_smul, smul_module_comm c a₁] }
        map_add' := fun x₁ x₂ => by ext b; simp [map_add, add_smul, smul_add]
        map_smul' := fun c x => by
          ext b
          simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
            map_smul, smul_assoc]
          exact smul_module_comm c a₁ _ }
    let outerR : H →ₗ[k] (H ⊗[k] H) →ₗ[k] V :=
      { toFun := fun a₁ => TensorProduct.lift (innerR a₁)
        map_add' := fun a₁ a₁' => by
          apply LinearMap.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a₂ b => simp [innerR, add_smul]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [LinearMap.add_apply, map_add] at ht₁ ht₂ ⊢
            rw [ht₁, ht₂]
        map_smul' := fun c a₁ => by
          apply LinearMap.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a₂ b => simp [innerR, smul_assoc]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [LinearMap.smul_apply, RingHom.id_apply, map_add] at ht₁ ht₂ ⊢
            rw [ht₁, ht₂] }
    let Rmap : H ⊗[k] (H ⊗[k] H) →ₗ[k] V := TensorProduct.lift outerR
    have hM : ∀ a b : H, L₁ (a ⊗ₜ[k] b) =
        Rmap (TensorProduct.assoc k H H H ((Coalgebra.comul (R := k) a) ⊗ₜ[k] b)) := by
      intro a b
      change (adAct (k := k) (H := H) a f) (b • v) = _
      rw [adAct]
      induction (Coalgebra.comul (R := k) a) using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
        simp [adPhi_apply, Rmap, outerR, innerR]
      | add t₁ t₂ ht₁ ht₂ =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul] at ht₁ ht₂ ⊢
        rw [ht₁, ht₂]
    have hL1_R : L₁ (Coalgebra.comul (R := k) h) =
        Rmap (TensorProduct.assoc k H H H ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h))) := by
      have hf : L₁ = Rmap ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (Coalgebra.comul (R := k)).rTensor H := by
        apply TensorProduct.ext'
        intro a b
        exact hM a b
      rw [hf]
      rfl
    let evCounitB : H →ₗ[k] k →ₗ[k] V :=
      { toFun := fun a₁ =>
          { toFun := fun c : k => c • (a₁ • f v)
            map_add' := fun c₁ c₂ => add_smul _ _ _
            map_smul' := fun c₁ c₂ => by simp [mul_smul] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun c => by simp [add_smul, smul_add]
        map_smul' := fun c a₁ => LinearMap.ext fun d => by
          simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
            smul_assoc]
          exact smul_comm d c (a₁ • f v) }
    have hR_eval : Rmap ∘ₗ (Coalgebra.comul (R := k)).lTensor H =
        (TensorProduct.lift evCounitB) ∘ₗ (Coalgebra.counit (R := k)).lTensor H := by
      apply TensorProduct.ext'
      intro a₁ y
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
      let r := Coalgebra.Repr.arbitrary k y
      have hy : Coalgebra.comul (R := k) y = ∑ j ∈ r.index, r.left j ⊗ₜ[k] r.right j := r.eq.symm
      rw [hy, TensorProduct.tmul_sum, map_sum]
      have hterm : ∀ j ∈ r.index,
          Rmap (a₁ ⊗ₜ[k] (r.left j ⊗ₜ[k] r.right j)) =
            a₁ • f ((HopfAlgebra.antipode k (r.left j) * r.right j) • v) := fun j _ => by
        simp [Rmap, outerR, innerR, mul_smul]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← map_sum, ← Finset.sum_smul,
        HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r, algebraMap_smul, map_smul,
        smul_module_comm]
      simp [evCounitB]
    calc
      f (twistEnd χ h • v) = L₂ (Coalgebra.comul (R := k) h) := by
        simp [L₂, twistEnd_apply]
      _ = L₁ (Coalgebra.comul (R := k) h) := by rw [← hL12]
      _ = Rmap (TensorProduct.assoc k H H H ((Coalgebra.comul (R := k)).rTensor H (Coalgebra.comul (R := k) h))) := hL1_R
      _ = Rmap ((Coalgebra.comul (R := k)).lTensor H (Coalgebra.comul (R := k) h)) := by
        rw [Coalgebra.coassoc_apply]
      _ = h • f v := by
        rw [← LinearMap.comp_apply, hR_eval, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
        simp [evCounitB]
  · intro htw h
    ext v
    let twB : H →ₗ[k] H →ₗ[k] H :=
      { toFun := fun a =>
          { toFun := fun b => twistEnd χ a * HopfAlgebra.antipode k b
            map_add' := fun b₁ b₂ => by simp [map_add, mul_add]
            map_smul' := fun c b => by simp [map_smul] }
        map_add' := fun a₁ a₂ => by ext b; simp [map_add, add_mul]
        map_smul' := fun c a => by ext b; simp [map_smul] }
    have had_eq : (adAct (k := k) (H := H) h f) v =
        f (((TensorProduct.lift twB) (Coalgebra.comul (R := k) h)) • v) := by
      rw [adAct]
      induction (Coalgebra.comul (R := k) h) using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [TensorProduct.lift.tmul, adPhi_apply, twB, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← htw a (HopfAlgebra.antipode k b • v), mul_smul]
      | add t₁ t₂ ht₁ ht₂ =>
        simp only [map_add, LinearMap.add_apply, add_smul] at ht₁ ht₂ ⊢
        rw [ht₁, ht₂]
    let innerN (a₁ : H) : H →ₗ[k] H →ₗ[k] H :=
      { toFun := fun a₂ =>
          { toFun := fun b => χ.toAlgHom a₁ • (a₂ * HopfAlgebra.antipode k b)
            map_add' := fun b₁ b₂ => by simp [map_add, mul_add, smul_add]
            map_smul' := fun c b => by simp [map_smul, smul_comm c] }
        map_add' := fun x₁ x₂ => by ext b; simp [add_mul, smul_add]
        map_smul' := fun c x => by ext b; simp [smul_comm c] }
    let outerN : H →ₗ[k] (H ⊗[k] H) →ₗ[k] H :=
      { toFun := fun a₁ => TensorProduct.lift (innerN a₁)
        map_add' := fun a₁ a₂ => by
          apply LinearMap.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a₂ b => simp [innerN, add_smul]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [LinearMap.add_apply, map_add] at ht₁ ht₂ ⊢
            rw [ht₁, ht₂]
        map_smul' := fun c a₁ => by
          apply LinearMap.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a₂ b => simp [innerN, mul_smul]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [LinearMap.smul_apply, RingHom.id_apply, map_add] at ht₁ ht₂ ⊢
            rw [ht₁, ht₂] }
    let N' : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := TensorProduct.lift outerN
    have hμ : TensorProduct.lift twB =
        N' ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (Coalgebra.comul (R := k)).rTensor H := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lift.tmul, twB,
        LinearMap.coe_mk, AddHom.coe_mk, twistEnd_apply]
      let ra := Coalgebra.Repr.arbitrary k a
      have ha : Coalgebra.comul (R := k) a = ∑ i ∈ ra.index, ra.left i ⊗ₜ[k] ra.right i := ra.eq.symm
      rw [ha]
      simp only [map_sum, TensorProduct.sum_tmul, Finset.sum_mul, N', outerN, innerN,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.assoc_tmul,
        TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        Algebra.TensorProduct.lid_tmul, smul_mul_assoc, LinearEquiv.coe_coe]
    let evCounitN : H →ₗ[k] k →ₗ[k] H :=
      { toFun := fun a₁ =>
          { toFun := fun c : k => (χ.toAlgHom a₁ * c) • (1 : H)
            map_add' := fun c₁ c₂ => by simp [mul_add, add_smul]
            map_smul' := fun c₁ c₂ => by simp [mul_left_comm, mul_smul] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun c => by simp [add_mul, add_smul]
        map_smul' := fun c a₁ => LinearMap.ext fun d => by simp [mul_smul] }
    have hN'_eval : N' ∘ₗ (Coalgebra.comul (R := k)).lTensor H =
        (TensorProduct.lift evCounitN) ∘ₗ (Coalgebra.counit (R := k)).lTensor H := by
      apply TensorProduct.ext'
      intro a₁ y
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
      let r := Coalgebra.Repr.arbitrary k y
      have hy : Coalgebra.comul (R := k) y = ∑ j ∈ r.index, r.left j ⊗ₜ[k] r.right j := r.eq.symm
      rw [hy, TensorProduct.tmul_sum, map_sum]
      have hterm : ∀ j ∈ r.index,
          N' (a₁ ⊗ₜ[k] (r.left j ⊗ₜ[k] r.right j)) =
            χ.toAlgHom a₁ • (r.left j * HopfAlgebra.antipode k (r.right j)) := fun j _ => by
        simp [N', outerN, innerN]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum,
        HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit r]
      simp [evCounitN, Algebra.smul_def]
    rw [had_eq, hμ, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Coalgebra.coassoc_apply, ← LinearMap.comp_apply, hN'_eval, LinearMap.comp_apply,
      Coalgebra.lTensor_counit_comul, TensorProduct.lift.tmul]
    simp [evCounitN, Algebra.smul_def]

end AdjointTwistEquiv

end Twisting

section EigenspacesAndSchur
variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]

def charEigenspace (χ : HopfChar k H) : Submodule H (AdEnd k H V) where
  carrier := {f | ∀ h : H, adAct (k := k) (H := H) h f.toLin = χ.toAlgHom h • f.toLin}
  zero_mem' h := by
    change adAct (k := k) (H := H) h (0 : V →ₗ[k] V) = χ.toAlgHom h • (0 : V →ₗ[k] V)
    simp
  add_mem' := by
    intro f g hf hg h
    change adAct (k := k) (H := H) h (f.toLin + g.toLin) = χ.toAlgHom h • (f.toLin + g.toLin)
    rw [map_add, hf h, hg h, smul_add]
  smul_mem' := by
    intro a f hf h
    change adAct (k := k) (H := H) h (adAct a f.toLin) = χ.toAlgHom h • (adAct a f.toLin)
    rw [hf a, map_smul, hf h, smul_comm]

lemma mem_charEigenspace_iff (χ : HopfChar k H) (f : AdEnd k H V) :
    f ∈ charEigenspace (k := k) (H := H) (V := V) χ ↔
      ∀ h : H, adAct (k := k) (H := H) h f.toLin = χ.toAlgHom h • f.toLin := Iff.rfl

noncomputable def charEigenspaceLinearEquiv (χ : HopfChar k H) :
    (charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k ≃ₗ[k]
      (Twist k H V χ →ₗ[H] V) where
  toFun f :=
    { toFun := fun x => f.1.toLin x.of
      map_add' := fun x y => by simp [Twist.of_add]
      map_smul' := fun h x => by
        change f.1.toLin (twistEnd χ h • x.of) = h • f.1.toLin x.of
        exact (adAct_eq_char_smul_iff f.1.toLin χ).mp f.2 h x.of }
  invFun g :=
    ⟨⟨{ toFun := fun v => g ⟨v⟩
        map_add' := fun v₁ v₂ => g.map_add ⟨v₁⟩ ⟨v₂⟩
        map_smul' := fun c v => by
          have h2 : c • (⟨v⟩ : Twist k H V χ) = algebraMap k H c • ⟨v⟩ :=
            (algebraMap_smul H c (⟨v⟩ : Twist k H V χ)).symm
          calc
            g ⟨c • v⟩ = g (c • (⟨v⟩ : Twist k H V χ)) := rfl
            _ = g (algebraMap k H c • ⟨v⟩) := by rw [h2]
            _ = algebraMap k H c • g ⟨v⟩ := g.map_smul (algebraMap k H c) ⟨v⟩
            _ = c • g ⟨v⟩ := algebraMap_smul H c (g ⟨v⟩) }⟩,
      by
        rw [Submodule.restrictScalars_mem, mem_charEigenspace_iff, adAct_eq_char_smul_iff]
        intro h v
        exact g.map_smul h ⟨v⟩⟩
  left_inv f := by apply Subtype.ext; apply AdEnd.ext'; ext v; rfl
  right_inv g := by ext x; cases x; rfl
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

lemma finrank_hom_simple_eq_one [IsAlgClosed k] [FiniteDimensional k V]
    (hV : IsSimpleModule H V) :
    Module.finrank k (V →ₗ[H] V) = 1 := by
  obtain ⟨hNontriv, _⟩ := (isSimpleModule_iff_toSpanSingleton_surjective (R := H) (M := V)).mp hV
  haveI : Nontrivial V := hNontriv
  have hscalar : ∀ g : V →ₗ[H] V, ∃ c : k, g = c • LinearMap.id := by
    intro g
    let gK : Module.End k V := g.restrictScalars k
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue gK
    refine ⟨c, ?_⟩
    let dmap : V →ₗ[H] V := g - c • LinearMap.id
    have hdnotinj : ¬ Function.Injective dmap := by
      intro hinj
      obtain ⟨v, hv_eig⟩ := hc.exists_hasEigenvector
      have hv0 : dmap v = 0 := by
        change g v - c • v = 0
        rw [show g v = gK v from rfl, hv_eig.apply_eq_smul, sub_self]
      have hd0 : dmap 0 = 0 := map_zero dmap
      exact hv_eig.2 (hinj (hv0.trans hd0.symm))
    rcases LinearMap.bijective_or_eq_zero (R := H) (M := V) (N := V) dmap with hbij | hzero
    · exact (hdnotinj hbij.1).elim
    · exact sub_eq_zero.mp hzero
  let e : k ≃ₗ[k] (V →ₗ[H] V) :=
    { toFun := fun c => c • LinearMap.id
      invFun := fun g => Classical.choose (hscalar g)
      left_inv := fun c => by
        obtain ⟨v, hv⟩ := @exists_ne V hNontriv 0
        have hspec := Classical.choose_spec (hscalar (c • LinearMap.id))
        have hpt := congrArg (fun (f : V →ₗ[H] V) => f v) hspec
        simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hpt
        exact smul_left_injective k hv hpt.symm
      right_inv := fun g => (Classical.choose_spec (hscalar g)).symm
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ LinearMap.id
      map_smul' := fun c₁ c₂ => by simp [mul_smul] }
  rw [← e.finrank_eq, Module.finrank_self]

open Classical in
lemma finrank_charEigenspace_eq [IsAlgClosed k] [FiniteDimensional k V]
    (hV : IsSimpleModule H V) (χ : HopfChar k H) :
    Module.finrank k ((charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k) =
      if Nonempty (Twist k H V χ ≃ₗ[H] V) then 1 else 0 := by
  have e0 := charEigenspaceLinearEquiv (k := k) (H := H) (V := V) χ
  rw [e0.finrank_eq]
  haveI : IsSimpleModule H (Twist k H V χ) := twist_isSimpleModule χ hV
  by_cases hIso : Nonempty (Twist k H V χ ≃ₗ[H] V)
  · rw [if_pos hIso]
    obtain ⟨iso⟩ := hIso
    let eH : (Twist k H V χ →ₗ[H] V) ≃ₗ[k] (V →ₗ[H] V) :=
      { toFun := fun g => g.comp iso.symm.toLinearMap
        invFun := fun f => f.comp iso.toLinearMap
        left_inv := fun g => by ext x; simp
        right_inv := fun f => by ext v; simp
        map_add' := fun g₁ g₂ => by ext v; simp
        map_smul' := fun c g => by
          ext v
          change c • g (iso.symm v) = _
          rfl }
    rw [eH.finrank_eq, finrank_hom_simple_eq_one hV]
  · rw [if_neg hIso]
    have hSub : Subsingleton (Twist k H V χ →ₗ[H] V) := by
      refine ⟨fun g₁ g₂ => ?_⟩
      have h0 : ∀ g : Twist k H V χ →ₗ[H] V, g = 0 := by
        intro g
        rcases LinearMap.bijective_or_eq_zero (R := H) (M := Twist k H V χ) (N := V) g with
          hbij | hzero
        · exact (hIso ⟨LinearEquiv.ofBijective g hbij⟩).elim
        · exact hzero
      rw [h0 g₁, h0 g₂]
    exact Module.finrank_zero_of_subsingleton

private lemma biSup_insert_submodule {α R M : Type*} [DecidableEq α]
    [Semiring R] [AddCommMonoid M] [Module R M]
    (a : α) (s : Finset α) (f : α → Submodule R M) :
    (⨆ x ∈ insert a s, f x) = f a ⊔ ⨆ x ∈ s, f x := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le x (le_iSup_of_le hxs le_rfl))
  · exact sup_le (le_iSup_of_le a (le_iSup_of_le (Finset.mem_insert_self a s) le_rfl))
      (iSup₂_le fun x hx => le_iSup_of_le x (le_iSup_of_le (Finset.mem_insert_of_mem hx) le_rfl))

private lemma restrictScalars_biSup_charEigenspace
    (s : Finset (HopfChar k H)) :
    ((⨆ χ ∈ s, charEigenspace (k := k) (H := H) (V := V) χ :
        Submodule H (AdEnd k H V)).restrictScalars k) =
      ⨆ χ ∈ s, (charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k := by
  ext f
  simp only [Submodule.restrictScalars_mem]
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert ψ s' hψ ih =>
    have hH : (⨆ χ ∈ insert ψ s', charEigenspace (k := k) (H := H) (V := V) χ) =
        charEigenspace ψ ⊔ ⨆ χ ∈ s', charEigenspace χ :=
      biSup_insert_submodule ψ s' (fun χ => charEigenspace (k := k) (H := H) (V := V) χ)
    have hK : (⨆ χ ∈ insert ψ s', (charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k :
          Submodule k (AdEnd k H V)) =
        (charEigenspace ψ).restrictScalars k ⊔
          ⨆ χ ∈ s', (charEigenspace χ).restrictScalars k :=
      biSup_insert_submodule ψ s' (fun χ => (charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k)
    rw [hH, hK, Submodule.mem_sup, Submodule.mem_sup]
    constructor <;> rintro ⟨g, hg, r, hr, rfl⟩
    · exact ⟨g, hg, r, (ih r).mp hr, rfl⟩
    · exact ⟨g, hg, r, (ih r).mpr hr, rfl⟩

lemma disjoint_charEigenspace_biSup (s : Finset (HopfChar k H)) (ψ : HopfChar k H) (hψ : ψ ∉ s) :
    Disjoint
      ((charEigenspace (k := k) (H := H) (V := V) ψ).restrictScalars k)
      ((⨆ χ ∈ s, charEigenspace (k := k) (H := H) (V := V) χ :
        Submodule H (AdEnd k H V)).restrictScalars k) := by
  classical
  rw [disjoint_iff]
  ext f
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_bot]
  constructor
  · rintro ⟨hfψ, hfs⟩
    revert hfψ hfs hψ
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ hfs
      simpa using hfs
    | @insert φ s' hφ ih =>
      intro hψ_not hfψ hfs
      rw [Finset.mem_insert, not_or] at hψ_not
      have hψφ : ψ ≠ φ := hψ_not.1
      have hψs' : ψ ∉ s' := hψ_not.2
      have hsup : (⨆ χ ∈ insert φ s', charEigenspace (k := k) (H := H) (V := V) χ) =
          charEigenspace φ ⊔ ⨆ χ ∈ s', charEigenspace χ :=
        biSup_insert_submodule φ s' (fun χ => charEigenspace (k := k) (H := H) (V := V) χ)
      rw [hsup, Submodule.mem_sup] at hfs
      obtain ⟨g, hgφ, r, hrs', hgr⟩ := hfs
      have hdiff : ∃ h : H, ψ.toAlgHom h ≠ φ.toAlgHom h := by
        by_contra h
        push Not at h
        exact hψφ (HopfChar.ext (AlgHom.ext h))
      obtain ⟨h, hh⟩ := hdiff
      have hr_inv : h • r ∈ ⨆ χ ∈ s', charEigenspace (k := k) (H := H) (V := V) χ :=
        Submodule.smul_mem _ h hrs'
      have hcomb : h • r - φ.toAlgHom h • r ∈
          ⨆ χ ∈ s', charEigenspace (k := k) (H := H) (V := V) χ := by
        refine Submodule.sub_mem _ hr_inv ?_
        rw [← algebraMap_smul H (φ.toAlgHom h) r]
        exact Submodule.smul_mem _ _ hrs'
      have hlhs : h • f - φ.toAlgHom h • f = (ψ.toAlgHom h - φ.toAlgHom h) • f := by
        rw [sub_smul]
        congr 1
        apply AdEnd.ext'; ext v
        exact congrArg (fun T : V →ₗ[k] V => T v) (hfψ h)
      have hrhs : h • (g + r) - φ.toAlgHom h • (g + r) = h • r - φ.toAlgHom h • r := by
        rw [smul_add, smul_add]
        have hg_eq : h • g = φ.toAlgHom h • g := by
          apply AdEnd.ext'; ext v
          exact congrArg (fun T : V →ₗ[k] V => T v) (hgφ h)
        rw [hg_eq]
        abel
      rw [← hgr, hrhs] at hlhs
      rw [hgr] at hlhs
      have hmem : f ∈ ⨆ χ ∈ s', charEigenspace (k := k) (H := H) (V := V) χ := by
        have hnz : ψ.toAlgHom h - φ.toAlgHom h ≠ 0 := sub_ne_zero.mpr hh
        have h1 : ((ψ.toAlgHom h - φ.toAlgHom h)⁻¹ • (ψ.toAlgHom h - φ.toAlgHom h) • f) ∈
            ⨆ χ ∈ s', charEigenspace (k := k) (H := H) (V := V) χ := by
          rw [← algebraMap_smul H (ψ.toAlgHom h - φ.toAlgHom h)⁻¹]
          exact Submodule.smul_mem _ _ (hlhs ▸ hcomb)
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h1
      exact ih hψs' hfψ hmem
  · intro hf
    rw [hf]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

open Classical in
lemma finrank_biSup_charEigenspace [FiniteDimensional k V] (s : Finset (HopfChar k H)) :
    Module.finrank k (⨆ χ ∈ s, (charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k :
      Submodule k (AdEnd k H V)) =
      ∑ χ ∈ s, Module.finrank k ((charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k) := by
  haveI : FiniteDimensional k (AdEnd k H V) :=
    (adEndLinearEquiv (k := k) (H := H) (V := V)).symm.finiteDimensional
  rw [← restrictScalars_biSup_charEigenspace (k := k) (H := H) (V := V) s]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert ψ s' hψ ih =>
    have hH : (⨆ χ ∈ insert ψ s', charEigenspace (k := k) (H := H) (V := V) χ) =
        charEigenspace ψ ⊔ ⨆ χ ∈ s', charEigenspace χ :=
      biSup_insert_submodule ψ s' (fun χ => charEigenspace (k := k) (H := H) (V := V) χ)
    have hsup : ((⨆ χ ∈ insert ψ s', charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k) =
        (charEigenspace (k := k) (H := H) (V := V) ψ).restrictScalars k ⊔
        ((⨆ χ ∈ s', charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k) := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup, hH]
    have hdisj := disjoint_charEigenspace_biSup (k := k) (H := H) (V := V) s' ψ hψ
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      ((charEigenspace (k := k) (H := H) (V := V) ψ).restrictScalars k)
      ((⨆ χ ∈ s', charEigenspace (k := k) (H := H) (V := V) χ).restrictScalars k)
    have hbot : Module.finrank k (⊥ : Submodule k (AdEnd k H V)) = 0 := by simp
    rw [hdisj.eq_bot, hbot, add_zero] at hdim
    rw [hsup, hdim, ih, Finset.sum_insert hψ]

open Classical in
lemma no_oneDim_submodule_dvd [IsSemisimpleRing H] [FiniteDimensional k V]
    (d : ℕ)
    (hdeg : ∀ (W : Type) [AddCommGroup W] [Module H W] [Module k W] [IsScalarTower k H W],
      IsSimpleModule H W → Module.finrank k W = 1 ∨ Module.finrank k W = d)
    (n : ℕ) :
    ∀ (U : Submodule H (AdEnd k H V)),
      Module.finrank k (U.restrictScalars k) = n →
      (∀ (S : Submodule H (AdEnd k H V)), S ≤ U → Module.finrank k (S.restrictScalars k) ≠ 1) →
      d ∣ Module.finrank k (U.restrictScalars k) := by
  haveI : FiniteDimensional k (AdEnd k H V) :=
    (adEndLinearEquiv (k := k) (H := H) (V := V)).symm.finiteDimensional
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hno1
    by_cases hn0 : Module.finrank k (U.restrictScalars k) = 0
    · rw [hn0]; exact dvd_zero d
    have hUpos : 0 < Module.finrank k (U.restrictScalars k) := Nat.pos_of_ne_zero hn0
    let P : ℕ → Prop := fun m => ∃ S : Submodule H (AdEnd k H V),
      S ≤ U ∧ 0 < Module.finrank k (S.restrictScalars k) ∧ Module.finrank k (S.restrictScalars k) = m
    have hex : ∃ m, P m := ⟨Module.finrank k (U.restrictScalars k), U, le_rfl, hUpos, rfl⟩
    let m := Nat.find hex
    obtain ⟨S, hSU, hSpos, hSm⟩ := Nat.find_spec hex
    have hS_simple : IsSimpleModule H S := by
      refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun T => ?_ }
      · obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hSpos
        refine ⟨⊥, ⊤, fun h => hx ?_⟩
        have hxbot : (⟨x.1, x.2⟩ : S) ∈ (⊥ : Submodule H S) := h ▸ Submodule.mem_top
        exact Subtype.ext (congrArg Subtype.val hxbot)
      · by_cases hT0 : T = ⊥
        · exact Or.inl hT0
        · refine Or.inr ?_
          let S' : Submodule H (AdEnd k H V) := T.map S.subtype
          have hS'S : S' ≤ S := by
            rintro _ ⟨x, hx, rfl⟩; exact x.2
          have hS'pos : 0 < Module.finrank k (S'.restrictScalars k) := by
            obtain ⟨x, hxT, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT0
            refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x.1, ⟨x, hxT, rfl⟩⟩, ?_⟩
            intro h
            have hval : (x : AdEnd k H V) = 0 := congrArg Subtype.val h
            exact hx0 (Subtype.ext hval)
          have hS'le : Module.finrank k (S'.restrictScalars k) ≤ Module.finrank k (S.restrictScalars k) :=
            Submodule.finrank_mono (show S'.restrictScalars k ≤ S.restrictScalars k from fun _ hy => hS'S hy)
          have hm_le : m ≤ Module.finrank k (S'.restrictScalars k) :=
            Nat.find_min' hex ⟨S', hS'S.trans hSU, hS'pos, rfl⟩
          have hfeq : Module.finrank k (S'.restrictScalars k) = Module.finrank k (S.restrictScalars k) :=
            le_antisymm hS'le (hSm ▸ hm_le)
          have hS'eq : S'.restrictScalars k = S.restrictScalars k :=
            Submodule.eq_of_le_of_finrank_eq hS'S hfeq
          rw [eq_top_iff]
          intro x _
          have hxS' : (x : AdEnd k H V) ∈ S' := by
            change (x : AdEnd k H V) ∈ S'.restrictScalars k
            rw [hS'eq]
            exact x.2
          obtain ⟨y, hyT, hyx⟩ := hxS'
          have : y = x := Subtype.ext hyx
          rwa [← this]
    have hSd : Module.finrank k (S.restrictScalars k) = d := by
      rcases hdeg S hS_simple with h1 | hd
      · exact (hno1 S hSU h1).elim
      · exact hd
    obtain ⟨C, hSC⟩ := exists_isCompl S
    let U' : Submodule H (AdEnd k H V) := U ⊓ C
    have hSU'_sup : S ⊔ U' = U := by
      refine le_antisymm (sup_le hSU inf_le_left) ?_
      intro u hu
      have hu_top : u ∈ S ⊔ C := hSC.codisjoint.eq_top ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hu_top ⊢
      obtain ⟨s, hs, c, hc, rfl⟩ := hu_top
      have hcU : c ∈ U := by
        have h1 := U.sub_mem hu (hSU hs)
        simpa [add_sub_cancel_left] using h1
      exact ⟨s, hs, c, ⟨hcU, hc⟩, rfl⟩
    have hSU'_inf : S ⊓ U' = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_left S inf_le_right).trans hSC.disjoint.eq_bot.le)
    have hU'_le : U' ≤ U := inf_le_left
    have hU_dim : Module.finrank k (S.restrictScalars k) + Module.finrank k (U'.restrictScalars k) =
        Module.finrank k (U.restrictScalars k) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (S.restrictScalars k) (U'.restrictScalars k)
      have hsupK : (S.restrictScalars k) ⊔ (U'.restrictScalars k) = U.restrictScalars k := by
        ext x; simp [← hSU'_sup]
      have hinfK : (S.restrictScalars k) ⊓ (U'.restrictScalars k) = ⊥ := by
        ext x
        simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_bot]
        refine ⟨fun ⟨hxS, hxU'⟩ => ?_, fun hx => by rw [hx]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
        rw [← Submodule.mem_bot (R := H), ← hSU'_inf]
        exact ⟨hxS, hxU'⟩
      have hbot : Module.finrank k (⊥ : Submodule k (AdEnd k H V)) = 0 := by simp
      rw [hsupK, hinfK, hbot, add_zero] at h1
      exact h1.symm
    have hU'_lt : Module.finrank k (U'.restrictScalars k) < n := by
      omega
    have hdU' : d ∣ Module.finrank k (U'.restrictScalars k) :=
      ih _ hU'_lt U' rfl fun T hTU' => hno1 T (hTU'.trans hU'_le)
    rw [← hU_dim, hSd]
    exact dvd_add dvd_rfl hdU'

end EigenspacesAndSchur

end OMA_mo_108404_R2_H1

theorem OMA.solution : OMA.R_mo_108404_R2.H1 := by
  intro k _ _ _ H _ _ _ _ d hdeg V _ _ _ _ hV
  have hVpos : 0 < Module.finrank k V := OMA.R_mo_108404_R2.finrank_pos_of_isSimpleModule k H V hV
  have hVfin : FiniteDimensional k V := by
    obtain ⟨hNontriv, hSurj⟩ :=
      (isSimpleModule_iff_toSpanSingleton_surjective (R := H) (M := V)).mp hV
    obtain ⟨w, hw⟩ := @exists_ne V hNontriv 0
    exact Module.Finite.of_surjective ((LinearMap.toSpanSingleton H V w).restrictScalars k) (hSurj w hw)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hVpos) with hV1 | hVgt1
  · rw [← hV1]; exact one_dvd _
  have hVd : Module.finrank k V = d := (hdeg V hV).resolve_left (ne_of_gt hVgt1)
  have hd_gt1 : 1 < d := hVd ▸ hVgt1
  -- Wedderburn-Artin decomposition
  obtain ⟨m, r, hr, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  have hr_deg : ∀ i : Fin m, r i = 1 ∨ r i = d := by
    intro i
    let π : H →ₐ[k] Matrix (Fin (r i)) (Fin (r i)) k := (Pi.evalAlgHom k _ i).comp e.toAlgHom
    letI := OMA_mo_108404_R2_H1.colModuleH π
    haveI := OMA_mo_108404_R2_H1.col_isScalarTower π
    have hCol_simple : IsSimpleModule H (OMA_mo_108404_R2_H1.Col k (r i)) := by
      rw [isSimpleModule_iff_toSpanSingleton_surjective]
      refine ⟨?_, ?_⟩
      · exact ⟨⟨fun _ => 1⟩, ⟨0⟩, fun h => by
          have := congrArg (fun x => x.vec ⟨0, (hr i).pos⟩) h
          exact one_ne_zero this⟩
      · intro x hx w
        have hx0 : ∃ j : Fin (r i), x.vec j ≠ 0 := by
          by_contra h
          push Not at h
          exact hx (OMA_mo_108404_R2_H1.Col.ext' h)
        obtain ⟨j, hj⟩ := hx0
        let M : Matrix (Fin (r i)) (Fin (r i)) k :=
          Matrix.of fun a b => if b = j then w.vec a * (x.vec j)⁻¹ else 0
        refine ⟨e.symm (Pi.single i M), ?_⟩
        apply OMA_mo_108404_R2_H1.Col.ext'
        intro a
        change Matrix.mulVec (π (e.symm (Pi.single i M))) x.vec a = w.vec a
        have hπ : π (e.symm (Pi.single i M)) = M := by simp [π]
        rw [hπ, Matrix.mulVec_apply, dotProduct]
        simp [M]
        rw [mul_assoc, inv_mul_cancel₀ hj, mul_one]
    have hfin := OMA_mo_108404_R2_H1.col_finrank (k := k) (n := r i)
    simpa [hfin] using hdeg (OMA_mo_108404_R2_H1.Col k (r i)) hCol_simple
  let s1 := Finset.univ.filter (fun i : Fin m => r i = 1)
  let sd := Finset.univ.filter (fun i : Fin m => ¬ (r i = 1))
  have hdimH : Module.finrank k H = s1.card + sd.card * d ^ 2 := by
    have h1 : Module.finrank k H = ∑ i : Fin m, (r i) ^ 2 := by
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, pow_two]
    have hs1 : ∑ i ∈ s1, (r i) ^ 2 = s1.card := by
      have hc : ∀ i ∈ s1, (r i) ^ 2 = 1 := fun i hi => by
        rw [(Finset.mem_filter.mp hi).2, one_pow]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    have hsd : ∑ i ∈ sd, (r i) ^ 2 = sd.card * d ^ 2 := by
      have hc : ∀ i ∈ sd, (r i) ^ 2 = d ^ 2 := fun i hi => by
        rw [(hr_deg i).resolve_left (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => r i = 1)]
    exact congrArg₂ (· + ·) hs1 hsd
  rw [hdimH, hVd]
  suffices hdvd : d ∣ s1.card by
    exact dvd_add hdvd (dvd_mul_of_dvd_right (dvd_pow_self d two_ne_zero) sd.card)
  -- Character group cardinality equals s1.card
  let eqv := OMA_mo_108404_R2_H1.hopfCharEquiv hr e
  letI : Fintype (OMA_mo_108404_R2_H1.HopfChar k H) := Fintype.ofEquiv {i : Fin m // r i = 1} eqv.symm
  have hcardG : Fintype.card (OMA_mo_108404_R2_H1.HopfChar k H) = s1.card := by
    rw [Fintype.card_congr eqv, Fintype.card_subtype]
  -- Adjoint module AdEnd k H V
  have hAdFin : FiniteDimensional k (OMA_mo_108404_R2_H1.AdEnd k H V) :=
    (OMA_mo_108404_R2_H1.adEndLinearEquiv (k := k) (H := H) (V := V)).symm.finiteDimensional
  have hAdDim : Module.finrank k (OMA_mo_108404_R2_H1.AdEnd k H V) = d * d := by
    rw [(OMA_mo_108404_R2_H1.adEndLinearEquiv (k := k) (H := H) (V := V)).finrank_eq,
      Module.finrank_linearMap, hVd]
  let W₁ : Submodule H (OMA_mo_108404_R2_H1.AdEnd k H V) :=
    ⨆ χ : OMA_mo_108404_R2_H1.HopfChar k H, OMA_mo_108404_R2_H1.charEigenspace χ
  obtain ⟨U, hWU⟩ := exists_isCompl W₁
  have hU_no1 : ∀ S : Submodule H (OMA_mo_108404_R2_H1.AdEnd k H V),
      S ≤ U → Module.finrank k (S.restrictScalars k) ≠ 1 := by
    intro S hSU hS1
    obtain ⟨f, hfS, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S) (by
      intro hbot
      rw [hbot, Submodule.restrictScalars_bot] at hS1
      simp at hS1)
    have hSpan : S.restrictScalars k = k ∙ f := by
      have hle : (k ∙ f : Submodule k (OMA_mo_108404_R2_H1.AdEnd k H V)) ≤ S.restrictScalars k :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfS)
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hS1, finrank_span_singleton hf0])).symm
    have hex_c : ∀ h : H, ∃ c : k, OMA_mo_108404_R2_H1.adAct (k := k) (H := H) h f.toLin = c • f.toLin := by
      intro h
      have hmem : h • f ∈ S.restrictScalars k := S.smul_mem h hfS
      rw [hSpan, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      exact congrArg OMA_mo_108404_R2_H1.AdEnd.toLin hc.symm
    let χ : H →ₐ[k] k :=
      { toFun := fun h => Classical.choose (hex_c h)
        map_one' := by
          have h1 := (OMA_mo_108404_R2_H1.adAct_one f.toLin).symm.trans (Classical.choose_spec (hex_c 1))
          have hf0' : f.toLin ≠ 0 := fun h => hf0 (OMA_mo_108404_R2_H1.AdEnd.ext' h)
          exact smul_left_injective k hf0' (h1.symm.trans (one_smul k f.toLin).symm)
        map_mul' := fun a b => by
          have hab := (OMA_mo_108404_R2_H1.adAct_mul a b f.toLin).symm.trans (Classical.choose_spec (hex_c (a * b)))
          have ha := Classical.choose_spec (hex_c a)
          have hb := Classical.choose_spec (hex_c b)
          have hf0' : f.toLin ≠ 0 := fun h => hf0 (OMA_mo_108404_R2_H1.AdEnd.ext' h)
          have hcomp : OMA_mo_108404_R2_H1.adAct a (OMA_mo_108404_R2_H1.adAct b f.toLin) =
              (Classical.choose (hex_c a) * Classical.choose (hex_c b)) • f.toLin := by
            conv_lhs => rw [hb, map_smul, ha, smul_smul, mul_comm]
          exact smul_left_injective k hf0' (hab.symm.trans hcomp)
        map_zero' := by
          have hzero : OMA_mo_108404_R2_H1.adAct (k := k) (H := H) (0 : H) f.toLin = 0 := by
            simp [OMA_mo_108404_R2_H1.adAct]
          have h0 := hzero.symm.trans (Classical.choose_spec (hex_c 0))
          have hf0' : f.toLin ≠ 0 := fun h => hf0 (OMA_mo_108404_R2_H1.AdEnd.ext' h)
          exact smul_left_injective k hf0' (h0.symm.trans (zero_smul k f.toLin).symm)
        map_add' := fun a b => by
          have hadd : OMA_mo_108404_R2_H1.adAct (k := k) (H := H) (a + b) f.toLin =
              OMA_mo_108404_R2_H1.adAct a f.toLin + OMA_mo_108404_R2_H1.adAct b f.toLin := by
            simp [OMA_mo_108404_R2_H1.adAct, map_add]
          have hab := hadd.symm.trans (Classical.choose_spec (hex_c (a + b)))
          have ha := Classical.choose_spec (hex_c a)
          have hb := Classical.choose_spec (hex_c b)
          have hf0' : f.toLin ≠ 0 := fun h => hf0 (OMA_mo_108404_R2_H1.AdEnd.ext' h)
          have hsum : OMA_mo_108404_R2_H1.adAct a f.toLin + OMA_mo_108404_R2_H1.adAct b f.toLin =
              (Classical.choose (hex_c a) + Classical.choose (hex_c b)) • f.toLin := by
            conv_lhs => rw [ha, hb, ← add_smul]
          exact smul_left_injective k hf0' (hab.symm.trans hsum)
        commutes' := fun c => by
          have hsm : OMA_mo_108404_R2_H1.adAct (k := k) (H := H) (algebraMap k H c) f.toLin = c • f.toLin := by
            rw [Algebra.algebraMap_eq_smul_one, OMA_mo_108404_R2_H1.adAct,
              LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply]
            exact congrArg (c • ·) (OMA_mo_108404_R2_H1.adAct_one f.toLin)
          have hc := hsm.symm.trans (Classical.choose_spec (hex_c (algebraMap k H c)))
          have hf0' : f.toLin ≠ 0 := fun h => hf0 (OMA_mo_108404_R2_H1.AdEnd.ext' h)
          exact (smul_left_injective k hf0' hc).symm }
    have hfW : f ∈ W₁ :=
      Submodule.mem_iSup_of_mem ⟨χ⟩ fun h => Classical.choose_spec (hex_c h)
    have hfU : f ∈ U := hSU hfS
    have hfbot : f ∈ W₁ ⊓ U := ⟨hfW, hfU⟩
    rw [hWU.disjoint.eq_bot, Submodule.mem_bot] at hfbot
    exact hf0 hfbot
  have hdU : d ∣ Module.finrank k (U.restrictScalars k) :=
    OMA_mo_108404_R2_H1.no_oneDim_submodule_dvd d hdeg _ U rfl hU_no1
  have hW_plus_U : Module.finrank k (W₁.restrictScalars k) + Module.finrank k (U.restrictScalars k) = d * d := by
    have hWU_k : IsCompl (W₁.restrictScalars k) (U.restrictScalars k) := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_bot]
        refine ⟨fun ⟨hxW, hxU⟩ => ?_, fun hx => by rw [hx]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
        rw [← Submodule.mem_bot (R := H), ← hWU.disjoint.eq_bot]
        exact ⟨hxW, hxU⟩
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hx : x ∈ W₁ ⊔ U := hWU.codisjoint.eq_top ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at hx ⊢
        exact hx
    rw [Submodule.finrank_add_eq_of_isCompl hWU_k, hAdDim]
  have hdW : d ∣ Module.finrank k (W₁.restrictScalars k) :=
    (Nat.dvd_add_left hdU).mp (hW_plus_U ▸ dvd_mul_right d d)
  have hW_eq_sum : Module.finrank k (W₁.restrictScalars k) =
      ∑ χ : OMA_mo_108404_R2_H1.HopfChar k H,
        Module.finrank k ((OMA_mo_108404_R2_H1.charEigenspace (V := V) χ).restrictScalars k) := by
    have hWk : W₁.restrictScalars k =
        ⨆ χ ∈ (Finset.univ : Finset (OMA_mo_108404_R2_H1.HopfChar k H)),
          (OMA_mo_108404_R2_H1.charEigenspace (V := V) χ).restrictScalars k := by
      ext f
      simp [W₁]
    rw [hWk, OMA_mo_108404_R2_H1.finrank_biSup_charEigenspace]
  -- Stabilizer subgroup
  let Stab : Subgroup (OMA_mo_108404_R2_H1.HopfChar k H) :=
    { carrier := {χ | Nonempty (OMA_mo_108404_R2_H1.Twist k H V χ ≃ₗ[H] V)}
      one_mem' := by
        refine ⟨{ toFun := fun x => x.of
                  invFun := fun v => ⟨v⟩
                  left_inv := fun x => by cases x; rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun h x => by
                    change OMA_mo_108404_R2_H1.twistEnd 1 h • x.of = h • x.of
                    rw [OMA_mo_108404_R2_H1.twistEnd_one, AlgHom.id_apply] }⟩
      mul_mem' := by
        intro χ ψ hχ hψ
        obtain ⟨e₁⟩ := hχ
        obtain ⟨e₂⟩ := hψ
        refine ⟨{ toFun := fun x => e₁ ⟨e₂ ⟨x.of⟩⟩
                  invFun := fun v => ⟨(e₂.symm (e₁.symm v).of).of⟩
                  left_inv := fun x => by
                    cases x
                    apply OMA_mo_108404_R2_H1.Twist.ext'
                    simp only [LinearEquiv.symm_apply_apply]
                  right_inv := fun v => by
                    change e₁ ⟨e₂ ⟨(e₂.symm (e₁.symm v).of).of⟩⟩ = v
                    have h2 : (⟨(e₂.symm (e₁.symm v).of).of⟩ : OMA_mo_108404_R2_H1.Twist k H V ψ) =
                        e₂.symm (e₁.symm v).of := by cases e₂.symm (e₁.symm v).of; rfl
                    rw [h2, e₂.apply_symm_apply]
                    have h1 : (⟨(e₁.symm v).of⟩ : OMA_mo_108404_R2_H1.Twist k H V χ) = e₁.symm v := by
                      cases e₁.symm v; rfl
                    rw [h1, e₁.apply_symm_apply]
                  map_add' := fun x y => by
                    change e₁ ⟨e₂ ⟨x.of + y.of⟩⟩ = e₁ ⟨e₂ ⟨x.of⟩⟩ + e₁ ⟨e₂ ⟨y.of⟩⟩
                    have h2 : e₂ ⟨x.of + y.of⟩ = e₂ ⟨x.of⟩ + e₂ ⟨y.of⟩ :=
                      e₂.map_add ⟨x.of⟩ ⟨y.of⟩
                    rw [h2]
                    exact e₁.map_add ⟨e₂ ⟨x.of⟩⟩ ⟨e₂ ⟨y.of⟩⟩
                  map_smul' := fun h x => by
                    change e₁ ⟨e₂ ⟨OMA_mo_108404_R2_H1.twistEnd (χ * ψ) h • x.of⟩⟩ = h • e₁ ⟨e₂ ⟨x.of⟩⟩
                    rw [OMA_mo_108404_R2_H1.twistEnd_mul, AlgHom.comp_apply]
                    have hstep2 : e₂ ⟨OMA_mo_108404_R2_H1.twistEnd ψ (OMA_mo_108404_R2_H1.twistEnd χ h) • x.of⟩ =
                        OMA_mo_108404_R2_H1.twistEnd χ h • e₂ ⟨x.of⟩ :=
                      e₂.map_smul (OMA_mo_108404_R2_H1.twistEnd χ h) ⟨x.of⟩
                    rw [hstep2]
                    exact e₁.map_smul h ⟨e₂ ⟨x.of⟩⟩ }⟩
      inv_mem' := by
        intro χ hχ
        obtain ⟨eχ⟩ := hχ
        refine ⟨{ toFun := fun x => (eχ.symm x.of).of
                  invFun := fun v => ⟨eχ ⟨v⟩⟩
                  left_inv := fun x => by
                    cases x with
                    | mk of =>
                      apply OMA_mo_108404_R2_H1.Twist.ext'
                      change eχ ⟨(eχ.symm of).of⟩ = of
                      exact eχ.apply_symm_apply of
                  right_inv := fun v => by
                    change (eχ.symm (eχ ⟨v⟩)).of = v
                    rw [eχ.symm_apply_apply]
                  map_add' := fun x y => by
                    change (eχ.symm (x.of + y.of)).of = (eχ.symm x.of).of + (eχ.symm y.of).of
                    rw [eχ.symm.map_add]
                    rfl
                  map_smul' := fun h x => by
                    change (eχ.symm (OMA_mo_108404_R2_H1.twistEnd χ⁻¹ h • x.of)).of =
                      h • (eχ.symm x.of).of
                    have heq : (eχ.symm (OMA_mo_108404_R2_H1.twistEnd χ⁻¹ h • x.of)) =
                        (OMA_mo_108404_R2_H1.twistEnd χ⁻¹ h • eχ.symm x.of) := by
                      apply eχ.injective
                      rw [eχ.map_smul, eχ.apply_symm_apply, eχ.apply_symm_apply]
                    have h_tw : (OMA_mo_108404_R2_H1.twistEnd χ⁻¹ h • eχ.symm x.of).of =
                        h • (eχ.symm x.of).of := by
                      change OMA_mo_108404_R2_H1.twistEnd χ (OMA_mo_108404_R2_H1.twistEnd χ⁻¹ h) •
                          (eχ.symm x.of).of = h • (eχ.symm x.of).of
                      rw [← AlgHom.comp_apply, OMA_mo_108404_R2_H1.twistEnd_inv_comp χ, AlgHom.id_apply]
                    exact (congrArg OMA_mo_108404_R2_H1.Twist.of heq).trans h_tw }⟩ }
  classical
  have hW_card : Module.finrank k (W₁.restrictScalars k) = Fintype.card Stab := by
    rw [hW_eq_sum]
    have hsum : (∑ χ : OMA_mo_108404_R2_H1.HopfChar k H,
        Module.finrank k ((OMA_mo_108404_R2_H1.charEigenspace (V := V) χ).restrictScalars k)) =
        ∑ χ : OMA_mo_108404_R2_H1.HopfChar k H, if χ ∈ Stab then 1 else 0 := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      exact OMA_mo_108404_R2_H1.finrank_charEigenspace_eq hV χ
    rw [hsum, Finset.sum_boole, Fintype.card_subtype]
    simp
  have hlag : Fintype.card Stab ∣ Fintype.card (OMA_mo_108404_R2_H1.HopfChar k H) := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card Stab
  rw [← hW_card, hcardG] at hlag
  exact dvd_trans hdW hlag

