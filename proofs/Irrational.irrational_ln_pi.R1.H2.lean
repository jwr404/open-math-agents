import OMAReductions.R_Irrational_irrational_ln_pi_R1
import Mathlib

namespace OMA.P_Irrational_irrational_ln_pi_R1_H2

open IntermediateField
open scoped Cardinal

lemma independent_generators_of_trdeg {ι : Type} [Finite ι] (v : ι → ℂ)
    (hDegree : Cardinal.mk ι ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range v))) :
    AlgebraicIndependent ℚ v := by
  let F := adjoin ℚ (Set.range v)
  let w : ι → F := fun i ↦ ⟨v i, subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have hTop : adjoin ℚ (Set.range w) = ⊤ := by
    have key : ∀ (alg : Algebra ℚ F), alg = F.algebra' →
        @adjoin ℚ Rat.instField F F.toField alg (Set.range w) = ⊤ := by
      rintro alg rfl
      apply lift_injective F
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    exact key DivisionRing.toRatAlgebra (Subsingleton.elim _ _)
  have hAlg : Algebra.IsAlgebraic (adjoin ℚ (Set.range w)) F := by
    rw [hTop]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hAlg
  have hBasis : IsTranscendenceBasis ℚ w :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ w hDegree
  change AlgebraicIndependent ℚ (F.val ∘ w)
  exact hBasis.1.map' (f := F.val) F.val.injective

end OMA.P_Irrational_irrational_ln_pi_R1_H2

theorem OMA.solution : OMA.R_Irrational_irrational_ln_pi_R1.H2 := by
  intro a b h
  let F := IntermediateField.adjoin ℚ ({(a : ℂ), Complex.I * (b : ℂ), 1, -1} : Set ℂ)
  let v : Fin 2 → ℂ := ![(a : ℂ), (b : ℂ)]
  let K := IntermediateField.adjoin ℚ (Set.range v)
  let L := IntermediateField.adjoin K ({Complex.I} : Set ℂ)
  have haK : (a : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hbK : (b : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have haL : (a : ℂ) ∈ L := L.algebraMap_mem ⟨(a : ℂ), haK⟩
  have hbL : (b : ℂ) ∈ L := L.algebraMap_mem ⟨(b : ℂ), hbK⟩
  have hIL : Complex.I ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_singleton Complex.I)
  have hFL : F ≤ L.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact haL
    · exact L.mul_mem hIL hbL
    · exact L.one_mem
    · exact L.neg_mem L.one_mem
  let φ : F →ₐ[ℚ] L :=
    { toFun := fun x ↦ ⟨x.1, hFL x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hφ_inj : Function.Injective φ :=
    fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : L → ℂ) hxy)
  have hFL_trdeg : Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ L :=
    trdeg_le_of_injective φ hφ_inj
  have hI_int : IsIntegral K Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by decide), ?_⟩
    simp [Complex.I_sq]
  have hKL_alg : Algebra.IsAlgebraic K L := by
    rw [show L = IntermediateField.adjoin K ({Complex.I} : Set ℂ) from rfl]
    exact IntermediateField.isAlgebraic_adjoin (fun x hx ↦ hx ▸ hI_int)
  have : FaithfulSMul K L :=
    (faithfulSMul_iff_algebraMap_injective K L).mpr (algebraMap K L).injective
  have : FaithfulSMul ℚ K :=
    (faithfulSMul_iff_algebraMap_injective ℚ K).mpr (algebraMap ℚ K).injective
  have hKL0 : Algebra.trdeg K L = 0 := trdeg_eq_zero
  have hL_eq_K : Algebra.trdeg ℚ L = Algebra.trdeg ℚ K := by
    have hadd := trdeg_add_eq ℚ K (A := L)
    rw [hKL0, add_zero] at hadd
    exact hadd.symm
  have h2K : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v)) :=
    h.trans (hFL_trdeg.trans_eq hL_eq_K)
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hMap : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘ (![a, b] : Fin 2 → ℝ) = v := by
    funext i
    fin_cases i <;> rfl
  rw [hMap]
  exact OMA.P_Irrational_irrational_ln_pi_R1_H2.independent_generators_of_trdeg v
    (by simpa only [Cardinal.mk_fin, Nat.cast_ofNat] using h2K)
