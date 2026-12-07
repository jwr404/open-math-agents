import OMAReductions.R_mo_452181_R1

-- Step mo-452181.R1.H2: hypothesis H2 of reduction mo-452181.R1
-- Credit: @jwr404

namespace OMA.P_mo_452181_R1_H2

open MeasureTheory Set Filter
open scoped Topology ENNReal
open OMA.S_mo_452181

section NaturalExtension

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Coordinate map `X → (∀ i : I, X)` sending `x` to `i ↦ T^[i - min I] x`. -/
private def phi (T : X → X) (I : Finset ℤ) (x : X) : ∀ _ : I, X :=
  if hI : I.Nonempty then
    fun i => T^[(i.1 - I.min' hI).toNat] x
  else
    fun i => (hI ⟨i.1, i.2⟩).elim

private lemma phi_continuous {T : X → X} (hT : Continuous T) (I : Finset ℤ) :
    Continuous (phi T I) := by
  unfold phi
  split_ifs with hI
  · exact continuous_pi fun i => hT.iterate _
  · exact continuous_pi fun i => (hI ⟨i.1, i.2⟩).elim

private lemma phi_measurable {T : X → X} (hT : Continuous T) (I : Finset ℤ) :
    Measurable (phi T I) := by
  unfold phi
  split_ifs with hI
  · exact measurable_pi_lambda _ fun i => (hT.iterate _).measurable
  · exact measurable_pi_lambda _ fun i => (hI ⟨i.1, i.2⟩).elim

/-- The finite-dimensional marginal `P I = μ.map (phi T I)`. -/
private noncomputable def P (μ : Measure X) (T : X → X) (I : Finset ℤ) :
    Measure (∀ _ : I, X) :=
  μ.map (phi T I)

private lemma isProbabilityMeasure_P (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (I : Finset ℤ) :
    IsProbabilityMeasure (P μ T I) :=
  Measure.isProbabilityMeasure_map (phi_measurable hT I).aemeasurable

private lemma isProjectiveMeasureFamily_P (μ : Measure X) {T : X → X}
    (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ => X) (P μ T) := by
  intro I J hJI
  change P μ T J = (P μ T I).map (Finset.restrict₂ (π := fun _ : ℤ => X) hJI)
  rw [P, P, Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℤ => X) hJI) (phi_measurable hT I)]
  by_cases hJ : J.Nonempty
  · have hI : I.Nonempty := hJ.mono hJI
    let d : ℕ := (J.min' hJ - I.min' hI).toNat
    have hcomp : Finset.restrict₂ (π := fun _ : ℤ => X) hJI ∘ phi T I = phi T J ∘ T^[d] := by
      funext x j
      simp only [Function.comp_apply, Finset.restrict₂, phi, dif_pos hI, dif_pos hJ]
      have h1 : I.min' hI ≤ J.min' hJ := Finset.min'_le I _ (hJI (Finset.min'_mem J hJ))
      have h2 : J.min' hJ ≤ j.1 := Finset.min'_le J j.1 j.2
      have hadd : (j.1 - I.min' hI).toNat = (j.1 - J.min' hJ).toNat + d := by
        dsimp only [d]; omega
      rw [hadd, Function.iterate_add_apply]
    rw [hcomp, ← Measure.map_map (phi_measurable hT J) (hT.iterate d).measurable,
      (hμ.iterate d).map_eq]
  · have hcomp : Finset.restrict₂ (π := fun _ : ℤ => X) hJI ∘ phi T I = phi T J := by
      funext x j
      exact (hJ ⟨j.1, j.2⟩).elim
    rw [hcomp]

/-- Continuity at `∅` of `projectiveFamilyContent` via compactness of `ℤ → X`
and inner regularity of `μ` on the compact metrizable space `X`. -/
private lemma content_tendsto_zero (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    let hP := isProjectiveMeasureFamily_P μ hT hμ
    let m := projectiveFamilyContent hP
    ∀ ⦃s : ℕ → Set (ℤ → X)⦄,
      (∀ n, s n ∈ measurableCylinders (fun _ : ℤ => X)) →
      Antitone s → (⋂ n, s n) = ∅ → Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  intro hP m s hs hanti hinter
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  haveI : ∀ I : Finset ℤ, IsProbabilityMeasure (P μ T I) := fun I => isProbabilityMeasure_P μ hT I
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨0, fun n _ => hε_top ▸ le_top⟩
  have hε0 : ε ≠ 0 := hε.ne'
  -- For each n, approximate s n from inside by a closed compact-base cylinder C n
  have hex : ∀ n : ℕ, ∃ C : Set (ℤ → X),
      C ∈ measurableCylinders (fun _ : ℤ => X) ∧
      C ⊆ s n ∧ IsClosed C ∧ m (s n \ C) ≤ ε / 2 ^ (n + 2) := by
    intro n
    obtain ⟨I, S, hS, hsn⟩ := (mem_measurableCylinders _).mp (hs n)
    have hA_meas : MeasurableSet (phi T I ⁻¹' S) := hS.preimage (phi_measurable hT I)
    have hδ0 : ε / 2 ^ (n + 2) ≠ 0 := by
      apply ENNReal.div_ne_zero.mpr
      exact ⟨hε0, ENNReal.pow_ne_top (by norm_num)⟩
    obtain ⟨KX, hKX_sub, hKX_comp, hKX_lt⟩ :=
      hA_meas.exists_isCompact_sdiff_lt (measure_ne_top μ _) hδ0
    let K : Set (∀ _ : I, X) := phi T I '' KX
    have hK_sub : K ⊆ S := image_subset_iff.mpr hKX_sub
    have hK_comp : IsCompact K := hKX_comp.image (phi_continuous hT I)
    have hK_closed : IsClosed K := hK_comp.isClosed
    have hK_meas : MeasurableSet K := hK_closed.measurableSet
    refine ⟨cylinder (α := fun _ : ℤ => X) I K,
      cylinder_mem_measurableCylinders (α := fun _ : ℤ => X) I K hK_meas, ?_, ?_, ?_⟩
    · rw [hsn]
      exact preimage_mono hK_sub
    · exact hK_closed.preimage (continuous_pi fun i => continuous_apply i.1)
    · have hdiff : s n \ cylinder I K = cylinder I (S \ K) := by
        rw [hsn]; rfl
      rw [hdiff, projectiveFamilyContent_cylinder hP (hS.diff hK_meas), P,
        Measure.map_apply (phi_measurable hT I) (hS.diff hK_meas)]
      have hsub : phi T I ⁻¹' (S \ K) ⊆ phi T I ⁻¹' S \ KX := by
        intro x hx
        refine ⟨hx.1, fun hxk => hx.2 ⟨x, hxk, rfl⟩⟩
      exact (measure_mono hsub).trans hKX_lt.le
  choose C hC_mem hC_sub hC_closed hC_diff using hex
  have hC_inter : (⋂ n, C n) = ∅ := by
    apply subset_eq_empty _ hinter
    exact iInter_mono hC_sub
  have hfin_sub : ∃ t : Finset ℕ, (univ : Set (ℤ → X)) ∩ ⋂ k ∈ t, C k = ∅ :=
    isCompact_univ.elim_finite_subfamily_closed C hC_closed (by rw [univ_inter, hC_inter])
  obtain ⟨t, ht⟩ := hfin_sub
  let N := t.sup id
  have hN_empty : (⋂ k ≤ N, C k) = ∅ := by
    apply subset_eq_empty _ (by simpa [univ_inter] using ht)
    intro y hy
    simp only [mem_iInter] at hy ⊢
    intro k hk
    exact hy k (Finset.le_sup (f := id) hk)
  have hsN_sub : s N ⊆ ⋃ k ≤ N, (s k \ C k) := by
    intro y hy
    have hnot : y ∉ ⋂ k ≤ N, C k := by rw [hN_empty]; exact notMem_empty y
    simp only [mem_iInter, not_forall] at hnot
    obtain ⟨k, hk, hyC⟩ := hnot
    exact mem_iUnion₂.mpr ⟨k, hk, hanti hk hy, hyC⟩
  have hdiff_mem : ∀ k, s k \ C k ∈ measurableCylinders (fun _ : ℤ => X) :=
    fun k => isSetRing_measurableCylinders.sdiff_mem (hs k) (hC_mem k)
  have hU_mem : (⋃ k ≤ N, (s k \ C k)) ∈ measurableCylinders (fun _ : ℤ => X) := by
    have : (⋃ k ≤ N, (s k \ C k)) = ⋃ k ∈ Finset.range (N + 1), (s k \ C k) := by
      ext y; simp [Nat.lt_succ_iff]
    rw [this]
    exact isSetRing_measurableCylinders.biUnion_mem (Finset.range (N + 1)) fun k _ => hdiff_mem k
  have hmN : m (s N) ≤ ε := by
    calc m (s N)
        ≤ m (⋃ k ≤ N, (s k \ C k)) :=
          projectiveFamilyContent_mono hP (hs N) hU_mem hsN_sub
      _ ≤ ∑ k ∈ Finset.range (N + 1), m (s k \ C k) :=
          projectiveFamilyContent_iUnion_le hP hdiff_mem N
      _ ≤ ∑ k ∈ Finset.range (N + 1), ε / 2 ^ (k + 2) :=
          Finset.sum_le_sum fun k _ => hC_diff k
      _ ≤ ε := by
          have hsum : ∑ k ∈ Finset.range (N + 1), (ε / 2 ^ (k + 2)) =
              ε * ∑ k ∈ Finset.range (N + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [div_eq_mul_inv, ENNReal.inv_pow]
          rw [hsum]
          have hgeo : ∑ k ∈ Finset.range (N + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) ≤ 1 := by
            calc ∑ k ∈ Finset.range (N + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)
                ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := ENNReal.sum_le_tsum _
              _ = ((2 : ℝ≥0∞)⁻¹) ^ 2 * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := by
                  rw [← ENNReal.tsum_mul_left]
                  congr 1; ext k; rw [pow_add, mul_comm]
              _ = ((2 : ℝ≥0∞)⁻¹) ^ 2 * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by
                  rw [ENNReal.tsum_geometric]
              _ ≤ 1 := by
                  have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
                    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
                    simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
                  rw [hhalf, sq, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
                    mul_one]
                  exact ENNReal.inv_le_one.mpr (by norm_num)
          calc ε * ∑ k ∈ Finset.range (N + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)
              ≤ ε * 1 := by gcongr
            _ = ε := mul_one ε
  exact ⟨N, fun n hn => (projectiveFamilyContent_mono hP (hs n) (hs N) (hanti hn)).trans hmN⟩

/-- The natural extension probability measure `ν` on `ℤ → X`. -/
private noncomputable def natExtMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    Measure (ℤ → X) :=
  let hP := isProjectiveMeasureFamily_P μ hT hμ
  let m := projectiveFamilyContent hP
  haveI : ∀ I : Finset ℤ, IsProbabilityMeasure (P μ T I) := fun I => isProbabilityMeasure_P μ hT I
  have hσadd := addContent_iUnion_eq_sum_of_tendsto_zero
    isSetRing_measurableCylinders m (fun _ _ => projectiveFamilyContent_ne_top hP)
    (content_tendsto_zero μ hT hμ)
  have hσsub := isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    isSetRing_measurableCylinders hσadd
  m.measure isSetRing_measurableCylinders.isSetSemiring generateFrom_measurableCylinders.ge hσsub

private lemma natExtMeasure_cylinder (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ)
    (I : Finset ℤ) {S : Set (∀ _ : I, X)} (hS : MeasurableSet S) :
    natExtMeasure μ hT hμ (cylinder I S) = P μ T I S := by
  unfold natExtMeasure
  dsimp only
  rw [AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm _
    (cylinder_mem_measurableCylinders (α := fun _ : ℤ => X) I S hS)]
  exact projectiveFamilyContent_cylinder _ hS

private lemma isProbabilityMeasure_natExtMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    IsProbabilityMeasure (natExtMeasure μ hT hμ) := by
  constructor
  have huniv : (univ : Set (ℤ → X)) = cylinder (∅ : Finset ℤ) univ := by
    ext y; simp [cylinder]
  rw [huniv, natExtMeasure_cylinder μ hT hμ ∅ MeasurableSet.univ]
  haveI := isProbabilityMeasure_P μ hT ∅
  exact measure_univ

/-- Left shift on `ℤ → X` as a measurable equivalence. -/
private def shift : (ℤ → X) ≃ᵐ (ℤ → X) where
  toFun y n := y (n + 1)
  invFun y n := y (n - 1)
  left_inv y := by ext n; simp
  right_inv y := by ext n; simp
  measurable_toFun := measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)
  measurable_invFun := measurable_pi_lambda _ fun n => measurable_pi_apply (n - 1)

private lemma shift_iterate (n : ℕ) (y : ℤ → X) (k : ℤ) :
    ((shift (X := X))^[n] y) k = y (k + n) := by
  induction n generalizing y k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((shift (X := X))^[n] y) (k + 1) = y (k + (n + 1 : ℕ))
    rw [ih]
    push_cast
    ring_nf

/-- Reindex a function on `I.map (addRight n)` back to `I`. -/
private def unshiftCoord (n : ℤ) (I : Finset ℤ)
    (f : ∀ _ : I.map (Equiv.addRight n).toEmbedding, X) : ∀ _ : I, X :=
  fun i => f ⟨i.1 + n, Finset.mem_map_of_mem _ i.2⟩

private lemma measurable_unshiftCoord (n : ℤ) (I : Finset ℤ) :
    Measurable (unshiftCoord (X := X) n I) :=
  measurable_pi_lambda _ fun i =>
    measurable_pi_apply
      (⟨i.1 + n, Finset.mem_map_of_mem _ i.2⟩ : I.map (Equiv.addRight n).toEmbedding)

private lemma preimage_shift_iterate_cylinder (n : ℕ) (I : Finset ℤ) (U : Set (∀ _ : I, X)) :
    (shift (X := X))^[n] ⁻¹' cylinder I U =
      cylinder (I.map (Equiv.addRight (n : ℤ)).toEmbedding) (unshiftCoord (n : ℤ) I ⁻¹' U) := by
  ext y
  simp only [mem_preimage, mem_cylinder]
  have heq : I.restrict ((shift (X := X))^[n] y) =
      unshiftCoord (n : ℤ) I ((I.map (Equiv.addRight (n : ℤ)).toEmbedding).restrict y) := by
    ext i
    exact shift_iterate n y i.1
  rw [heq]

private lemma unshiftCoord_comp_phi {T : X → X} (n : ℤ) (I : Finset ℤ) :
    unshiftCoord n I ∘ phi T (I.map (Equiv.addRight n).toEmbedding) = phi T I := by
  funext x i
  simp only [Function.comp_apply, unshiftCoord, phi]
  by_cases hI : I.Nonempty
  · have hIn : (I.map (Equiv.addRight n).toEmbedding).Nonempty := hI.map
    rw [dif_pos hIn, dif_pos hI]
    have hmin : (I.map (Equiv.addRight n).toEmbedding).min' hIn = I.min' hI + n := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_map_of_mem _ (Finset.min'_mem I hI))
      · rw [Finset.le_min'_iff]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
        have hj' := Finset.min'_le I j hj
        change I.min' hI + n ≤ j + n
        omega
    rw [hmin]
    have hsub : (i.1 + n - (I.min' hI + n)) = i.1 - I.min' hI := by ring
    rw [hsub]
  · exact (hI ⟨i.1, i.2⟩).elim

private lemma measurePreserving_shift (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    MeasurePreserving (shift (X := X)) (natExtMeasure μ hT hμ) (natExtMeasure μ hT hμ) := by
  let ν := natExtMeasure μ hT hμ
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_natExtMeasure μ hT hμ
  refine ⟨shift.measurable, ?_⟩
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℤ => X))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro s hs
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders _).mp hs
    have hcyl : MeasurableSet (cylinder (α := fun _ : ℤ => X) I U) :=
      hU.preimage (Finset.measurable_restrict (X := fun _ : ℤ => X) I)
    rw [Measure.map_apply shift.measurable hcyl]
    have h1 : shift ⁻¹' cylinder I U =
        cylinder (I.map (Equiv.addRight (1 : ℤ)).toEmbedding) (unshiftCoord (1 : ℤ) I ⁻¹' U) := by
      simpa using preimage_shift_iterate_cylinder (X := X) 1 I U
    rw [h1, natExtMeasure_cylinder μ hT hμ _ (hU.preimage (measurable_unshiftCoord 1 I)),
      natExtMeasure_cylinder μ hT hμ _ hU, P, P,
      Measure.map_apply (phi_measurable hT _) (hU.preimage (measurable_unshiftCoord 1 I)),
      Measure.map_apply (phi_measurable hT _) hU]
    rw [← preimage_comp, unshiftCoord_comp_phi]
  · rw [Measure.map_apply shift.measurable MeasurableSet.univ, preimage_univ]

private lemma measurePreserving_proj (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    MeasurePreserving (fun y : ℤ → X => y 0) (natExtMeasure μ hT hμ) μ := by
  refine ⟨measurable_pi_apply 0, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply 0) hA]
  let S0 : Set (∀ _ : ({0} : Finset ℤ), X) := {f | f ⟨0, Finset.mem_singleton_self 0⟩ ∈ A}
  have hS0 : MeasurableSet S0 :=
    hA.preimage (measurable_pi_apply (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset ℤ)))
  have hpre : (fun y : ℤ → X => y 0) ⁻¹' A = cylinder ({0} : Finset ℤ) S0 := by
    ext y; simp [cylinder, S0]
  rw [hpre, natExtMeasure_cylinder μ hT hμ {0} hS0, P,
    Measure.map_apply (phi_measurable hT {0}) hS0]
  have hpeq : phi T {0} ⁻¹' S0 = A := by
    ext x
    have hne : ({0} : Finset ℤ).Nonempty := Finset.singleton_nonempty 0
    simp [S0, phi, hne]
  rw [hpeq]

private lemma ae_factor (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) :
    ∀ᵐ y ∂(natExtMeasure μ hT hμ), (shift y) 0 = T (y 0) := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let ν := natExtMeasure μ hT hμ
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_natExtMeasure μ hT hμ
  rw [ae_iff]
  let I01 : Finset ℤ := {0, 1}
  have h0 : (0 : ℤ) ∈ I01 := by simp [I01]
  have h1 : (1 : ℤ) ∈ I01 := by simp [I01]
  let E : Set (∀ _ : I01, X) := {f | f ⟨1, h1⟩ = T (f ⟨0, h0⟩)}
  have hE_closed : IsClosed E :=
    isClosed_eq (continuous_apply (⟨1, h1⟩ : I01)) (hT.comp (continuous_apply (⟨0, h0⟩ : I01)))
  have hE_meas : MeasurableSet E := hE_closed.measurableSet
  have hset : {y : ℤ → X | ¬ (shift y) 0 = T (y 0)} = cylinder I01 Eᶜ := by
    ext y
    simp [cylinder, E, shift]
  rw [hset, natExtMeasure_cylinder μ hT hμ I01 hE_meas.compl, P,
    Measure.map_apply (phi_measurable hT I01) hE_meas.compl]
  have hempty : phi T I01 ⁻¹' Eᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, E, mem_setOf_eq]
    have hne : I01.Nonempty := ⟨0, h0⟩
    have hmin : I01.min' hne = 0 := by
      apply le_antisymm
      · exact Finset.min'_le I01 0 h0
      · rw [Finset.le_min'_iff]
        intro a ha
        simp only [I01, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> omega
    simp [phi, hne, hmin]
  rw [hempty, measure_empty]

/-- Every measurable set on `ℤ → X` can be approximated in symmetric difference by a measurable cylinder. -/
private lemma approx_by_cylinder (ν : Measure (ℤ → X)) [IsFiniteMeasure ν]
    {A : Set (ℤ → X)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C ∈ measurableCylinders (fun _ : ℤ => X), ν (symmDiff A C) < ε := by
  let 𝒞 := measurableCylinders (fun _ : ℤ => X)
  let 𝒜 : Set (Set (ℤ → X)) := {s | ∀ δ : ℝ≥0∞, 0 < δ → ∃ C ∈ 𝒞, ν (symmDiff s C) < δ}
  suffices hsub : ∀ s : Set (ℤ → X),
      MeasurableSet[MeasurableSpace.generateFrom (measurableCylinders (fun _ : ℤ => X))] s →
      s ∈ 𝒜 by
    have hA' : MeasurableSet[MeasurableSpace.generateFrom (measurableCylinders (fun _ : ℤ => X))] A := by
      have hgen : (MeasurableSpace.pi : MeasurableSpace (ℤ → X)) =
          MeasurableSpace.generateFrom (measurableCylinders (fun _ : ℤ => X)) :=
        generateFrom_measurableCylinders.symm
      exact hgen ▸ hA
    exact hsub A hA' ε hε
  intro s hs
  induction hs with
  | basic u hu =>
    intro δ hδ
    exact ⟨u, hu, by simpa using hδ⟩
  | empty =>
    intro δ hδ
    exact ⟨∅, empty_mem_measurableCylinders _, by simpa using hδ⟩
  | compl u _ ih =>
    intro δ hδ
    obtain ⟨C, hC, hlt⟩ := ih δ hδ
    have hCc : Cᶜ ∈ 𝒞 := by
      have : Cᶜ = univ \ C := by ext y; simp
      rw [this]
      exact isSetRing_measurableCylinders.sdiff_mem (univ_mem_measurableCylinders _) hC
    refine ⟨Cᶜ, hCc, ?_⟩
    have hsd : symmDiff uᶜ Cᶜ = symmDiff u C := by
      ext y; simp [symmDiff]; tauto
    rwa [hsd]
  | iUnion f hf ih =>
    intro δ hδ
    by_cases hδ_top : δ = ∞
    · subst hδ_top
      exact ⟨∅, empty_mem_measurableCylinders _, measure_lt_top ν _⟩
    -- Approximate ⋃ n, f n by finite union ⋃ n < N, f n
    have hmono : Monotone (fun N : ℕ => ⋃ n < N, f n) := by
      intro a b hab
      exact biUnion_subset_biUnion_left fun n (hn : n < a) => lt_of_lt_of_le hn hab
    have hunion : (⋃ N : ℕ, ⋃ n < N, f n) = ⋃ n, f n := by
      ext y; simp only [mem_iUnion]
      exact ⟨fun ⟨_, n, _, hy⟩ => ⟨n, hy⟩, fun ⟨n, hy⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hy⟩⟩
    have htend : Tendsto (fun N => ν (⋃ n < N, f n)) atTop (𝓝 (ν (⋃ n, f n))) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have hfin : ν (⋃ n, f n) ≠ ∞ := measure_ne_top ν _
    have hdiff_tend : Tendsto (fun N => ν ((⋃ n, f n) \ (⋃ n < N, f n))) atTop (𝓝 0) := by
      have heq : ∀ N, ν ((⋃ n, f n) \ (⋃ n < N, f n)) = ν (⋃ n, f n) - ν (⋃ n < N, f n) := by
        intro N
        have hgen : (MeasurableSpace.pi : MeasurableSpace (ℤ → X)) =
            MeasurableSpace.generateFrom (measurableCylinders (fun _ : ℤ => X)) :=
          generateFrom_measurableCylinders.symm
        have hfn_meas : ∀ n, MeasurableSet (f n) := fun n => hgen.symm ▸ hf n
        have hU_meas : MeasurableSet (⋃ n < N, f n) :=
          MeasurableSet.biUnion (to_countable _) fun n _ => hfn_meas n
        rw [measure_sdiff (iUnion₂_subset fun n _ => subset_iUnion f n)
          hU_meas.nullMeasurableSet (measure_ne_top ν _)]
      simp_rw [heq]
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ν (⋃ n, f n))) htend
        (Or.inl hfin)
      simpa [tsub_self] using this
    have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hdiff_tend) (δ / 2) hδ2
    have htail : ν ((⋃ n, f n) \ (⋃ n < N, f n)) ≤ δ / 2 := hN N le_rfl
    have hδN : 0 < δ / (2 * ((N : ℝ≥0∞) + 1)) := by
      apply ENNReal.div_pos hδ.ne'
      exact ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, by norm_num⟩)
    have hex : ∀ n : ℕ, ∃ C ∈ 𝒞, ν (symmDiff (f n) C) < δ / (2 * ((N : ℝ≥0∞) + 1)) :=
      fun n => ih n (δ / (2 * ((N : ℝ≥0∞) + 1))) hδN
    choose C hC_mem hC_lt using hex
    let U : Set (ℤ → X) := ⋃ n ∈ Finset.range N, C n
    have hU_mem : U ∈ 𝒞 :=
      isSetRing_measurableCylinders.biUnion_mem (Finset.range N) fun n _ => hC_mem n
    refine ⟨U, hU_mem, ?_⟩
    have hsd_sub : symmDiff (⋃ n, f n) U ⊆
        ((⋃ n, f n) \ (⋃ n < N, f n)) ∪ (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) := by
      intro y hy
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · by_cases hlt : y ∈ ⋃ n < N, f n
        · right
          simp only [mem_iUnion] at hlt
          obtain ⟨n, hn, hyn⟩ := hlt
          refine mem_biUnion (Finset.mem_range.mpr hn) (Or.inl ⟨hyn, ?_⟩)
          intro hyC
          exact hy2 (mem_biUnion (Finset.mem_range.mpr hn) hyC)
        · exact Or.inl ⟨hy1, hlt⟩
      · right
        simp only [U, mem_iUnion, Finset.mem_range] at hy1
        obtain ⟨n, hn, hyC⟩ := hy1
        refine mem_biUnion (Finset.mem_range.mpr hn) (Or.inr ⟨hyC, ?_⟩)
        intro hyn
        exact hy2 (mem_iUnion.mpr ⟨n, hyn⟩)
    calc ν (symmDiff (⋃ n, f n) U)
        ≤ ν (((⋃ n, f n) \ (⋃ n < N, f n)) ∪
            (⋃ n ∈ Finset.range N, symmDiff (f n) (C n))) := measure_mono hsd_sub
      _ ≤ ν ((⋃ n, f n) \ (⋃ n < N, f n)) +
            ν (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) := measure_union_le _ _
      _ ≤ δ / 2 + ∑ n ∈ Finset.range N, ν (symmDiff (f n) (C n)) :=
          add_le_add htail (measure_biUnion_finset_le _ _)
      _ < δ / 2 + δ / 2 := by
          have hsum_lt : ∑ n ∈ Finset.range N, ν (symmDiff (f n) (C n)) < δ / 2 := by
            calc ∑ n ∈ Finset.range N, ν (symmDiff (f n) (C n))
                ≤ ∑ _n ∈ Finset.range N, (δ / (2 * ((N : ℝ≥0∞) + 1))) :=
                  Finset.sum_le_sum fun n _ => (hC_lt n).le
              _ = (N : ℝ≥0∞) * (δ / (2 * ((N : ℝ≥0∞) + 1))) := by simp
              _ = (δ / 2) * ((N : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
                    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
                  ring
              _ < (δ / 2) * 1 := by
                  apply ENNReal.mul_lt_mul_right (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
                    (ENNReal.div_ne_top hδ_top (by norm_num))
                  rw [ENNReal.div_lt_iff (Or.inl (by positivity))
                    (Or.inl (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, by norm_num⟩)),
                    one_mul]
                  exact_mod_cast Nat.lt_succ_self N
              _ = δ / 2 := mul_one _
          exact ENNReal.add_lt_add_left (ENNReal.div_ne_top hδ_top (by norm_num)) hsum_lt
      _ = δ := ENNReal.add_halves δ

/-- Mixing of the shift on measurable cylinders. -/
private lemma mixing_cylinders (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) (hMix : IsMixing T μ)
    {A B : Set (ℤ → X)}
    (hA : A ∈ measurableCylinders (fun _ : ℤ => X))
    (hB : B ∈ measurableCylinders (fun _ : ℤ => X)) :
    let ν := natExtMeasure μ hT hμ
    Tendsto (fun n : ℕ => (ν (A ∩ (shift (X := X))^[n] ⁻¹' B)).toReal)
      atTop (𝓝 ((ν A).toReal * (ν B).toReal)) := by
  intro ν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_natExtMeasure μ hT hμ
  have hS : MeasurePreserving (shift (X := X)) ν ν := measurePreserving_shift μ hT hμ
  obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders _).mp hA
  obtain ⟨J, V, hV, rfl⟩ := (mem_measurableCylinders _).mp hB
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · let mI := I.min' hI
      let mJ := J.min' hJ
      let A' : Set X := phi T I ⁻¹' U
      let B' : Set X := phi T J ⁻¹' V
      have hA' : MeasurableSet A' := hU.preimage (phi_measurable hT I)
      have hB' : MeasurableSet B' := hV.preimage (phi_measurable hT J)
      have hνA : ν (cylinder I U) = μ A' := by
        rw [natExtMeasure_cylinder μ hT hμ I hU, P, Measure.map_apply (phi_measurable hT I) hU]
      have hνB : ν (cylinder J V) = μ B' := by
        rw [natExtMeasure_cylinder μ hT hμ J hV, P, Measure.map_apply (phi_measurable hT J) hV]
      rw [hνA, hνB]
      -- For large n, mI ≤ mJ + n
      have hshift_tend : Tendsto (fun n : ℕ => (mJ + (n : ℤ) - mI).toNat) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨(b + mI - mJ).toNat, fun n hn => ?_⟩
        omega
      have hlim := (hMix hA' hB').comp hshift_tend
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (mI - mJ).toNat] with n hn
      have hle : mI ≤ mJ + (n : ℤ) := by omega
      let Jn := J.map (Equiv.addRight (n : ℤ)).toEmbedding
      let K := I ∪ Jn
      have hIK : I ⊆ K := Finset.subset_union_left
      have hJnK : Jn ⊆ K := Finset.subset_union_right
      let W : Set (∀ _ : K, X) :=
        Finset.restrict₂ (π := fun _ : ℤ => X) hIK ⁻¹' U ∩
          (unshiftCoord (n : ℤ) J ∘ Finset.restrict₂ (π := fun _ : ℤ => X) hJnK) ⁻¹' V
      have hW : MeasurableSet W :=
        (hU.preimage (Finset.measurable_restrict₂ (X := fun _ : ℤ => X) hIK)).inter
          (hV.preimage ((measurable_unshiftCoord (n : ℤ) J).comp
            (Finset.measurable_restrict₂ (X := fun _ : ℤ => X) hJnK)))
      have hinter_eq : cylinder I U ∩ (shift (X := X))^[n] ⁻¹' cylinder J V = cylinder K W := by
        rw [preimage_shift_iterate_cylinder n J V]
        ext y
        simp only [mem_inter_iff, mem_cylinder, W, mem_preimage, Function.comp_apply]
        rfl
      have hK_ne : K.Nonempty := hI.mono hIK
      have hK_min : K.min' hK_ne = mI := by
        apply le_antisymm
        · exact Finset.min'_le K mI (hIK (Finset.min'_mem I hI))
        · rw [Finset.le_min'_iff]
          intro z hz
          rcases Finset.mem_union.mp hz with hzI | hzJn
          · exact Finset.min'_le I z hzI
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hzJn
            have hj' : mJ ≤ j := Finset.min'_le J j hj
            change mI ≤ j + (n : ℤ)
            omega
      have hpre_eq : phi T K ⁻¹' W = A' ∩ T^[(mJ + (n : ℤ) - mI).toNat] ⁻¹' B' := by
        ext x
        simp only [mem_preimage, mem_inter_iff, W, A', B', Function.comp_apply]
        have hleft : Finset.restrict₂ (π := fun _ : ℤ => X) hIK (phi T K x) = phi T I x := by
          ext i
          simp only [Finset.restrict₂, phi, dif_pos hK_ne, dif_pos hI, hK_min]
          rfl
        have hright : unshiftCoord (n : ℤ) J
            (Finset.restrict₂ (π := fun _ : ℤ => X) hJnK (phi T K x)) =
            phi T J (T^[(mJ + (n : ℤ) - mI).toNat] x) := by
          ext j
          simp only [unshiftCoord, Finset.restrict₂, phi, dif_pos hK_ne, dif_pos hJ, hK_min]
          have hj : mJ ≤ j.1 := Finset.min'_le J j.1 j.2
          have hadd : (j.1 + (n : ℤ) - mI).toNat =
              (j.1 - mJ).toNat + (mJ + (n : ℤ) - mI).toNat := by omega
          rw [hadd, Function.iterate_add_apply]
        rw [hleft, hright]
      dsimp only [Function.comp_apply]
      rw [hinter_eq, natExtMeasure_cylinder μ hT hμ K hW, P,
        Measure.map_apply (phi_measurable hT K) hW, hpre_eq]
    · -- J is empty, so cylinder J V is either ∅ or univ
      have hsub : Subsingleton (∀ _ : J, X) :=
        ⟨fun f g => funext fun j => (hJ ⟨j.1, j.2⟩).elim⟩
      rcases Set.eq_empty_or_nonempty V with rfl | ⟨v0, hv0⟩
      · simp [cylinder_empty]
      · have hVuniv : V = univ := eq_univ_of_forall fun v => by rwa [Subsingleton.elim v v0]
        subst hVuniv
        simp [cylinder_univ]
  · -- I is empty, so cylinder I U is either ∅ or univ
    have hsub : Subsingleton (∀ _ : I, X) :=
      ⟨fun f g => funext fun i => (hI ⟨i.1, i.2⟩).elim⟩
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨u0, hu0⟩
    · simp [cylinder_empty]
    · have hUuniv : U = univ := eq_univ_of_forall fun u => by rwa [Subsingleton.elim u u0]
      subst hUuniv
      have hcyl : cylinder I (univ : Set (∀ _ : I, X)) = (univ : Set (ℤ → X)) := by
        ext y; simp [cylinder]
      rw [hcyl]
      have heq : ∀ n : ℕ, (ν (univ ∩ (shift (X := X))^[n] ⁻¹' cylinder J V)).toReal =
          (ν (cylinder J V)).toReal := by
        intro n
        have hcyl_meas : MeasurableSet (cylinder (α := fun _ : ℤ => X) J V) :=
          hV.preimage (Finset.measurable_restrict (X := fun _ : ℤ => X) J)
        rw [univ_inter, (hS.iterate n).measure_preimage hcyl_meas.nullMeasurableSet]
      simp_rw [heq]
      simp [measure_univ]

private lemma toReal_measure_diff_le_symmDiff {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (A B : Set α) :
    |(ν A).toReal - (ν B).toReal| ≤ (ν (symmDiff A B)).toReal := by
  have h1 : ν A ≤ ν B + ν (symmDiff A B) := by
    calc ν A ≤ ν (B ∪ symmDiff A B) := measure_mono fun x hx => by
          by_cases hxB : x ∈ B
          · exact Or.inl hxB
          · exact Or.inr (Or.inl ⟨hx, hxB⟩)
      _ ≤ ν B + ν (symmDiff A B) := measure_union_le _ _
  have h2 : ν B ≤ ν A + ν (symmDiff A B) := by
    calc ν B ≤ ν (A ∪ symmDiff A B) := measure_mono fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · exact Or.inr (Or.inr ⟨hx, hxA⟩)
      _ ≤ ν A + ν (symmDiff A B) := measure_union_le _ _
  have h1' : (ν A).toReal ≤ (ν B).toReal + (ν (symmDiff A B)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at this
  have h2' : (ν B).toReal ≤ (ν A).toReal + (ν (symmDiff A B)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at this
  rw [abs_le]
  constructor <;> linarith

private lemma isMixing_shift (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ) (hMix : IsMixing T μ) :
    IsMixing (shift (X := X)) (natExtMeasure μ hT hμ) := by
  let ν := natExtMeasure μ hT hμ
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_natExtMeasure μ hT hμ
  have hS : MeasurePreserving (shift (X := X)) ν ν := measurePreserving_shift μ hT hμ
  intro A B hA hB
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 8) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨A', hA'_mem, hA'_lt⟩ := approx_by_cylinder ν hA hδ_pos
  obtain ⟨B', hB'_mem, hB'_lt⟩ := approx_by_cylinder ν hB hδ_pos
  have hA'_real : (ν (symmDiff A A')).toReal < ε / 8 := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hA'_lt
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hB'_real : (ν (symmDiff B B')).toReal < ε / 8 := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hB'_lt
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hcyl := mixing_cylinders μ hT hμ hMix hA'_mem hB'_mem
  rw [Metric.tendsto_atTop] at hcyl
  obtain ⟨N, hN⟩ := hcyl (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hcyl_n : |(ν (A' ∩ (shift (X := X))^[n] ⁻¹' B')).toReal -
      (ν A').toReal * (ν B').toReal| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have h1 : |(ν (A ∩ (shift (X := X))^[n] ⁻¹' B)).toReal -
      (ν (A' ∩ (shift (X := X))^[n] ⁻¹' B')).toReal| < ε / 4 := by
    have hsub : symmDiff (A ∩ (shift (X := X))^[n] ⁻¹' B) (A' ∩ (shift (X := X))^[n] ⁻¹' B') ⊆
        symmDiff A A' ∪ (shift (X := X))^[n] ⁻¹' (symmDiff B B') := by
      intro y hy
      rcases hy with ⟨⟨hyA, hyB⟩, hnot⟩ | ⟨⟨hyA', hyB'⟩, hnot⟩
      · by_cases hyA' : y ∈ A'
        · exact Or.inr (Or.inl ⟨hyB, fun hyB' => hnot ⟨hyA', hyB'⟩⟩)
        · exact Or.inl (Or.inl ⟨hyA, hyA'⟩)
      · by_cases hyA : y ∈ A
        · exact Or.inr (Or.inr ⟨hyB', fun hyB => hnot ⟨hyA, hyB⟩⟩)
        · exact Or.inl (Or.inr ⟨hyA', hyA⟩)
    have hB'_meas : MeasurableSet B' := by
      obtain ⟨J, V, hV, rfl⟩ := (mem_measurableCylinders _).mp hB'_mem
      exact hV.preimage (Finset.measurable_restrict J)
    have hmeas_sd : MeasurableSet (symmDiff B B') :=
      hB.symmDiff hB'_meas
    have hle : ν (symmDiff (A ∩ (shift (X := X))^[n] ⁻¹' B)
        (A' ∩ (shift (X := X))^[n] ⁻¹' B')) ≤ ν (symmDiff A A') + ν (symmDiff B B') := by
      calc ν (symmDiff (A ∩ (shift (X := X))^[n] ⁻¹' B) (A' ∩ (shift (X := X))^[n] ⁻¹' B'))
          ≤ ν (symmDiff A A' ∪ (shift (X := X))^[n] ⁻¹' (symmDiff B B')) := measure_mono hsub
        _ ≤ ν (symmDiff A A') + ν ((shift (X := X))^[n] ⁻¹' (symmDiff B B')) := measure_union_le _ _
        _ = ν (symmDiff A A') + ν (symmDiff B B') := by
            rw [(hS.iterate n).measure_preimage hmeas_sd.nullMeasurableSet]
    have hle_real : (ν (symmDiff (A ∩ (shift (X := X))^[n] ⁻¹' B)
        (A' ∩ (shift (X := X))^[n] ⁻¹' B'))).toReal ≤
        (ν (symmDiff A A')).toReal + (ν (symmDiff B B')).toReal := by
      have := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩) hle
      rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at this
    calc |(ν (A ∩ (shift (X := X))^[n] ⁻¹' B)).toReal -
            (ν (A' ∩ (shift (X := X))^[n] ⁻¹' B')).toReal|
        ≤ (ν (symmDiff (A ∩ (shift (X := X))^[n] ⁻¹' B)
            (A' ∩ (shift (X := X))^[n] ⁻¹' B'))).toReal :=
          toReal_measure_diff_le_symmDiff ν _ _
      _ ≤ (ν (symmDiff A A')).toReal + (ν (symmDiff B B')).toReal := hle_real
      _ < ε / 8 + ε / 8 := add_lt_add hA'_real hB'_real
      _ = ε / 4 := by ring
  have h2 : |(ν A').toReal * (ν B').toReal - (ν A).toReal * (ν B).toReal| < ε / 4 := by
    have hA_le : (ν A).toReal ≤ 1 := by
      simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ A))
    have hB'_le : (ν B').toReal ≤ 1 := by
      simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ B'))
    have hA_nn : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
    have hB'_nn : 0 ≤ (ν B').toReal := ENNReal.toReal_nonneg
    have hdiffA : |(ν A').toReal - (ν A).toReal| < ε / 8 := by
      rw [abs_sub_comm]
      exact (toReal_measure_diff_le_symmDiff ν A A').trans_lt hA'_real
    have hdiffB : |(ν B').toReal - (ν B).toReal| < ε / 8 := by
      rw [abs_sub_comm]
      exact (toReal_measure_diff_le_symmDiff ν B B').trans_lt hB'_real
    have hsplit : (ν A').toReal * (ν B').toReal - (ν A).toReal * (ν B).toReal =
        ((ν A').toReal - (ν A).toReal) * (ν B').toReal +
        (ν A).toReal * ((ν B').toReal - (ν B).toReal) := by ring
    rw [hsplit]
    calc |((ν A').toReal - (ν A).toReal) * (ν B').toReal +
            (ν A).toReal * ((ν B').toReal - (ν B).toReal)|
        ≤ |((ν A').toReal - (ν A).toReal) * (ν B').toReal| +
            |(ν A).toReal * ((ν B').toReal - (ν B).toReal)| := abs_add_le _ _
      _ = |(ν A').toReal - (ν A).toReal| * (ν B').toReal +
            (ν A).toReal * |(ν B').toReal - (ν B).toReal| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB'_nn, abs_of_nonneg hA_nn]
      _ ≤ |(ν A').toReal - (ν A).toReal| * 1 + 1 * |(ν B').toReal - (ν B).toReal| := by
          gcongr
      _ = |(ν A').toReal - (ν A).toReal| + |(ν B').toReal - (ν B).toReal| := by ring
      _ < ε / 8 + ε / 8 := add_lt_add hdiffA hdiffB
      _ = ε / 4 := by ring
  have htri1 := abs_sub_le (ν (A ∩ (shift (X := X))^[n] ⁻¹' B)).toReal
    (ν (A' ∩ (shift (X := X))^[n] ⁻¹' B')).toReal ((ν A).toReal * (ν B).toReal)
  have htri2 := abs_sub_le (ν (A' ∩ (shift (X := X))^[n] ⁻¹' B')).toReal
    ((ν A').toReal * (ν B').toReal) ((ν A).toReal * (ν B).toReal)
  linarith

end NaturalExtension

end OMA.P_mo_452181_R1_H2

theorem OMA.solution : OMA.R_mo_452181_R1.H2 := by
  intro X _ _ _ _ _ μ _ T hT hμ hMix
  exact ⟨ℤ → X, MeasurableSpace.pi,
    OMA.P_mo_452181_R1_H2.natExtMeasure μ hT hμ,
    OMA.P_mo_452181_R1_H2.isProbabilityMeasure_natExtMeasure μ hT hμ,
    OMA.P_mo_452181_R1_H2.shift,
    fun y => y 0,
    OMA.P_mo_452181_R1_H2.measurePreserving_shift μ hT hμ,
    OMA.P_mo_452181_R1_H2.isMixing_shift μ hT hμ hMix,
    OMA.P_mo_452181_R1_H2.measurePreserving_proj μ hT hμ,
    OMA.P_mo_452181_R1_H2.ae_factor μ hT hμ⟩
