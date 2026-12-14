import OMAReductions.R_wp_sphere_packing_R1_H2_R2

open scoped BigOperators
open MeasureTheory

namespace OMA.P_wp_sphere_packing_R1_H2_R2_H1

private noncomputable def s : ℝ := Real.sqrt 2

private lemma hs_pos : 0 < s := by
  unfold s
  positivity

private lemma hs_ne : s ≠ 0 := hs_pos.ne'

private lemma hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private noncomputable def eA : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun c j := if j = 4 then (c 0 + c 1 + c 2 + c 3 + 2 * c 4) * s else c j * s
  invFun x j := if j = 4 then (x 4 - x 0 - x 1 - x 2 - x 3) / (2 * s) else x j / s
  map_add' c₁ c₂ := by
    ext j
    fin_cases j <;> simp <;> ring
  map_smul' r c := by
    ext j
    fin_cases j <;> simp <;> ring
  left_inv c := by
    ext j
    fin_cases j <;> (simp [hs_ne]; try (field_simp [hs_ne]; ring))
  right_inv x := by
    ext j
    fin_cases j <;> (simp [hs_ne]; try (field_simp [hs_ne]; ring))

private noncomputable def b' : Module.Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
  (Pi.basisFun ℝ (Fin 5)).map eA

private noncomputable def b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  b'.map (EuclideanSpace.equiv (Fin 5) ℝ).symm.toLinearEquiv

private def Lset : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = s * z i}

private lemma Lset_eq_target :
    {x : EuclideanSpace ℝ (Fin 5) |
      ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i} = Lset := rfl

private def Lsub : Submodule ℤ (EuclideanSpace ℝ (Fin 5)) where
  carrier := Lset
  zero_mem' := ⟨0, by simp, fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨zx, hzx, hx⟩ ⟨zy, hzy, hy⟩
    refine ⟨zx + zy, ?_, fun i => ?_⟩
    · simpa [Finset.sum_add_distrib] using hzx.add hzy
    · simp [hx i, hy i, mul_add]
  smul_mem' := by
    rintro k x ⟨z, hz, hx⟩
    refine ⟨fun i => k * z i, ?_, fun i => ?_⟩
    · rw [← Finset.mul_sum]
      exact hz.mul_left k
    · simp [hx i]
      ring

private lemma b_mem_L (i : Fin 5) : b i ∈ Lsub := by
  change b i ∈ Lset
  have hbi (j : Fin 5) : b i j = eA (Pi.basisFun ℝ (Fin 5) i) j := rfl
  fin_cases i
  · refine ⟨![1, 0, 0, 0, 1], ⟨1, by decide⟩, fun j => ?_⟩
    rw [hbi j]
    fin_cases j <;> simp [eA, Pi.basisFun_apply]
  · refine ⟨![0, 1, 0, 0, 1], ⟨1, by decide⟩, fun j => ?_⟩
    rw [hbi j]
    fin_cases j <;> simp [eA, Pi.basisFun_apply]
  · refine ⟨![0, 0, 1, 0, 1], ⟨1, by decide⟩, fun j => ?_⟩
    rw [hbi j]
    fin_cases j <;> simp [eA, Pi.basisFun_apply]
  · refine ⟨![0, 0, 0, 1, 1], ⟨1, by decide⟩, fun j => ?_⟩
    rw [hbi j]
    fin_cases j <;> simp [eA, Pi.basisFun_apply]
  · refine ⟨![0, 0, 0, 0, 2], ⟨1, by decide⟩, fun j => ?_⟩
    rw [hbi j]
    fin_cases j <;> simp [eA, Pi.basisFun_apply, mul_comm]

private lemma span_b_eq_L :
    (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5))) = Lset := by
  have hsub : Submodule.span ℤ (Set.range b) = Lsub := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact b_mem_L i
    · intro x hx
      change x ∈ Lset at hx
      obtain ⟨z, hz, hx⟩ := hx
      obtain ⟨m, hm⟩ := hz
      rw [Fin.sum_univ_five] at hm
      let k : ℤ := m - z 0 - z 1 - z 2 - z 3
      have hk : z 4 - z 0 - z 1 - z 2 - z 3 = 2 * k := by
        dsimp [k]; omega
      let c : Fin 5 → ℤ := ![z 0, z 1, z 2, z 3, k]
      have hsum : x = ∑ i : Fin 5, c i • b i := by
        ext j
        have hsum_apply : (∑ i : Fin 5, c i • b i) j = ∑ i : Fin 5, (c i : ℝ) * b i j := by
          simp [Finset.sum_apply, zsmul_eq_mul]
        rw [hsum_apply, Fin.sum_univ_five, hx j]
        have hbi (i k' : Fin 5) : b i k' = eA (Pi.basisFun ℝ (Fin 5) i) k' := rfl
        have hk' : (z 4 : ℝ) = z 0 + z 1 + z 2 + z 3 + 2 * k := by
          exact_mod_cast (by omega : z 4 = z 0 + z 1 + z 2 + z 3 + 2 * k)
        fin_cases j <;> simp [c, hbi, eA, Pi.basisFun_apply, hk'] <;> ring
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  exact congrArg (SetLike.coe : Submodule ℤ (EuclideanSpace ℝ (Fin 5)) → Set (EuclideanSpace ℝ (Fin 5))) hsub

private lemma volume_fundamentalDomain_b :
    (volume (ZSpan.fundamentalDomain b)).toReal = 8 * Real.sqrt 2 := by
  have hpre :
      (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm ⁻¹' ZSpan.fundamentalDomain b' =
        ZSpan.fundamentalDomain b := by
    ext x
    simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain]
    have hrepr : b.repr x = b'.repr ((MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm x) := by
      simp [b, Module.Basis.map_repr]
      rfl
    rw [hrepr]
  have hvol : volume (ZSpan.fundamentalDomain b) = volume (ZSpan.fundamentalDomain b') := by
    rw [← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).measure_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm.measurableEmbedding _
  have htri : (Matrix.of b').BlockTriangular id := by
    intro i j hij
    change b' i j = 0
    have hbi : b' i j = eA (Pi.basisFun ℝ (Fin 5) i) j := rfl
    rw [hbi]
    fin_cases i <;> fin_cases j <;> simp_all [eA, Pi.basisFun_apply]
  have hdet : (Matrix.of b').det = 8 * s := by
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_five]
    have hdiag (i : Fin 5) : Matrix.of b' i i = eA (Pi.basisFun ℝ (Fin 5) i) i := rfl
    simp only [hdiag]
    have h0 : eA (Pi.basisFun ℝ (Fin 5) 0) 0 = s := by simp [eA, Pi.basisFun_apply]
    have h1 : eA (Pi.basisFun ℝ (Fin 5) 1) 1 = s := by simp [eA, Pi.basisFun_apply]
    have h2 : eA (Pi.basisFun ℝ (Fin 5) 2) 2 = s := by simp [eA, Pi.basisFun_apply]
    have h3 : eA (Pi.basisFun ℝ (Fin 5) 3) 3 = s := by simp [eA, Pi.basisFun_apply]
    have h4 : eA (Pi.basisFun ℝ (Fin 5) 4) 4 = 2 * s := by
      simp [eA, Pi.basisFun_apply]
    rw [h0, h1, h2, h3, h4]
    calc
      s * s * s * s * (2 * s) = 2 * (s ^ 2) ^ 2 * s := by ring
      _ = 8 * s := by rw [hs_sq]; ring
  rw [hvol, ZSpan.volume_fundamentalDomain b', hdet,
    abs_of_nonneg (by nlinarith [hs_pos]), ENNReal.toReal_ofReal (by nlinarith [hs_pos])]
  rfl

private lemma dist_sq_of_int (x : EuclideanSpace ℝ (Fin 5)) (m : Fin 5 → ℤ) :
    let y : Fin 5 → ℝ := fun i => x i / s
    let z : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i => s * m i)
    dist x z ^ 2 = 2 * ∑ i : Fin 5, (y i - m i) ^ 2 := by
  intro y z
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi : x i = s * y i := (mul_div_cancel₀ (x i) hs_ne).symm
  have hzi : z i = s * (m i : ℝ) := rfl
  rw [Real.dist_eq, sq_abs, hxi, hzi, ← mul_sub, mul_pow, hs_sq]

private lemma covering_L (x : EuclideanSpace ℝ (Fin 5)) :
    ∃ z ∈ Lset, dist x z < 2 := by
  let y : Fin 5 → ℝ := fun i => x i / s
  let n : Fin 5 → ℤ := fun i => round (y i)
  let δ : Fin 5 → ℝ := fun i => y i - n i
  have hδ : ∀ i : Fin 5, |δ i| ≤ 1 / 2 := fun i => abs_sub_round (y i)
  by_cases hev : Even (∑ i : Fin 5, n i)
  · let z : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i => s * n i)
    refine ⟨z, ⟨n, hev, fun i => rfl⟩, ?_⟩
    have hsq : dist x z ^ 2 = 2 * ∑ i : Fin 5, (y i - n i) ^ 2 := dist_sq_of_int x n
    have hterm (i : Fin 5) : (y i - n i) ^ 2 ≤ (1 / 4 : ℝ) := by
      have hi := abs_le.mp (hδ i)
      change - (1 / 2 : ℝ) ≤ y i - n i ∧ y i - n i ≤ 1 / 2 at hi
      nlinarith
    have hsum : (∑ i : Fin 5, (y i - n i) ^ 2) ≤ (5 / 4 : ℝ) := by
      calc
        (∑ i : Fin 5, (y i - n i) ^ 2) ≤ ∑ _i : Fin 5, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
        _ = 5 / 4 := by norm_num
    have hlt : dist x z ^ 2 < 4 := by linarith
    nlinarith [dist_nonneg (x := x) (y := z)]
  · obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 5)) (fun i => |δ i|)
        ⟨0, Finset.mem_univ _⟩
    let step : ℤ := if 0 ≤ δ i₀ then 1 else -1
    let m : Fin 5 → ℤ := Function.update n i₀ (n i₀ + step)
    have hmev : Even (∑ i : Fin 5, m i) := by
      have hsum_m : (∑ i : Fin 5, m i) = (∑ i : Fin 5, n i) + step := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) m (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) n (Finset.mem_univ i₀)
        have hrest : (∑ i ∈ Finset.univ.erase i₀, m i) = ∑ i ∈ Finset.univ.erase i₀, n i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ n
        have hi0 : m i₀ = n i₀ + step := Function.update_self i₀ _ n
        omega
      rw [hsum_m]
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hev
      dsimp only [step]
      split_ifs
      · exact ⟨k + 1, by omega⟩
      · exact ⟨k, by omega⟩
    let z : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i => s * m i)
    refine ⟨z, ⟨m, hmev, fun i => rfl⟩, ?_⟩
    have hsq : dist x z ^ 2 = 2 * ∑ i : Fin 5, (y i - m i) ^ 2 := dist_sq_of_int x m
    let t : ℝ := |δ i₀|
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht1 : t ≤ 1 / 2 := hδ i₀
    have hi₀_sq : (y i₀ - m i₀) ^ 2 = (1 - t) ^ 2 := by
      have hm0 : m i₀ = n i₀ + step := Function.update_self i₀ _ n
      rw [hm0]
      dsimp only [step, t]
      split_ifs with hpos
      · rw [abs_of_nonneg hpos]
        push_cast
        dsimp only [δ]
        ring
      · rw [abs_of_neg (lt_of_not_ge hpos)]
        push_cast
        dsimp only [δ]
        ring
    have hother_sq (i : Fin 5) (hi : i ≠ i₀) : (y i - m i) ^ 2 ≤ t ^ 2 := by
      have hmi : m i = n i := Function.update_of_ne hi _ n
      rw [hmi]
      have hmax := abs_le.mp (hi₀_max i (Finset.mem_univ i))
      change -t ≤ y i - n i ∧ y i - n i ≤ t at hmax
      nlinarith
    have hsum_split :
        (∑ i : Fin 5, (y i - m i) ^ 2) =
          (y i₀ - m i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (y i - m i) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i => (y i - m i) ^ 2) (Finset.mem_univ i₀)).symm
    have hrest_le : (∑ i ∈ Finset.univ.erase i₀, (y i - m i) ^ 2) ≤ 4 * t ^ 2 := by
      calc
        (∑ i ∈ Finset.univ.erase i₀, (y i - m i) ^ 2) ≤ ∑ _i ∈ Finset.univ.erase i₀, t ^ 2 :=
          Finset.sum_le_sum fun i hi => hother_sq i (Finset.ne_of_mem_erase hi)
        _ = 4 * t ^ 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin]
          norm_num
    have hbound : dist x z ^ 2 ≤ 2 * ((1 - t) ^ 2 + 4 * t ^ 2) := by
      rw [hsq, hsum_split, hi₀_sq]
      linarith
    have hpoly : 2 * ((1 - t) ^ 2 + 4 * t ^ 2) < 4 := by nlinarith
    have hlt : dist x z ^ 2 < 4 := lt_of_le_of_lt hbound hpoly
    nlinarith [dist_nonneg (x := x) (y := z)]

private theorem target : OMA.R_wp_sphere_packing_R1_H2_R2.H1 := by
  dsimp only [OMA.R_wp_sphere_packing_R1_H2_R2.H1]
  rw [Lset_eq_target]
  exact ⟨b, span_b_eq_L, volume_fundamentalDomain_b, covering_L⟩

end OMA.P_wp_sphere_packing_R1_H2_R2_H1

theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H2_R2.H1 :=
  OMA.P_wp_sphere_packing_R1_H2_R2_H1.target
