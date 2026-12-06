import OMAStatements.S_mo_154838

open Filter Topology Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_154838.main := by
  intro G _ Θ hΘ hsep hinf hnorm
  let ent : Subgroup G → Set (G × G) := fun V => {p | p.2 * p.1⁻¹ ∈ V}
  let U : Filter (G × G) := ⨅ V ∈ Θ, 𝓟 (ent V)
  have hU : U.HasBasis (· ∈ Θ) ent := by
    refine Filter.hasBasis_biInf_principal ?_ hΘ
    intro V hV W hW
    refine ⟨V ⊓ W, hinf V hV W hW, ?_, ?_⟩
    · intro p hp
      exact hp.1
    · intro p hp
      exact hp.2
  let core : UniformSpace.Core G :=
    { uniformity := U
      refl := le_iInf₂ fun V _ => principal_mono.mpr fun p hp => by
        rcases p with ⟨x, y⟩
        cases hp
        simp [ent]
      symm := (hU.tendsto_iff hU).mpr fun V hV => ⟨V, hV, fun p hp => by
        have hinv : (p.2 * p.1⁻¹)⁻¹ ∈ V := V.inv_mem hp
        simpa [ent, mul_inv_rev] using hinv⟩
      comp := le_iInf₂ fun V hV => by
        rw [Filter.le_principal_iff]
        have hmem : ent V ∈ U := hU.mem_of_mem hV
        refine Filter.mem_of_superset (Filter.mem_lift' hmem) ?_
        rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
        have hmul : (z * y⁻¹) * (y * x⁻¹) ∈ V := V.mul_mem hyz hxy
        simpa [ent, mul_assoc] using hmul }
  let u : UniformSpace G := UniformSpace.ofCore core
  refine ⟨u, ?_⟩
  letI : UniformSpace G := u
  have hUnif : (𝓤 G).HasBasis (· ∈ Θ) ent := hU
  have hNhdsR : ∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | y * x⁻¹ ∈ V}) := by
    intro x
    rw [nhds_eq_comap_uniformity]
    exact hUnif.comap (Prod.mk x)
  have hNhdsL : ∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | x⁻¹ * y ∈ V}) := by
    intro x
    refine (hNhdsR x).to_hasBasis ?_ ?_
    · intro V hV
      rcases hnorm V hV with ⟨W, hW, hWn, hWV⟩
      refine ⟨W, hW, fun y hy => ?_⟩
      have hconj : x * (x⁻¹ * y) * x⁻¹ ∈ W := by
        simpa [mul_assoc] using hWn.conj_mem (x⁻¹ * y) hy x
      have hy' : y * x⁻¹ ∈ W := by
        simpa [mul_assoc] using hconj
      exact hWV hy'
    · intro V hV
      rcases hnorm V hV with ⟨W, hW, hWn, hWV⟩
      refine ⟨W, hW, fun y hy => ?_⟩
      have hconj : x⁻¹ * (y * x⁻¹) * x ∈ W := by
        simpa [mul_assoc] using hWn.conj_mem (y * x⁻¹) hy x⁻¹
      have hy' : x⁻¹ * y ∈ W := by
        simpa [mul_assoc] using hconj
      exact hWV hy'
  have hMul : ContinuousMul G := by
    refine ⟨continuous_iff_continuousAt.mpr fun ⟨x, y⟩ => ?_⟩
    rw [ContinuousAt, nhds_prod_eq]
    refine (((hNhdsR x).prod (hNhdsR y)).tendsto_iff (hNhdsR (x * y))).mpr ?_
    intro V hV
    rcases hnorm V hV with ⟨W, hW, hWn, hWV⟩
    refine ⟨(W, W), ⟨hW, hW⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hconj : x * (b * y⁻¹) * x⁻¹ ∈ W := hWn.conj_mem (b * y⁻¹) hb x
    have hmul : (a * x⁻¹) * (x * (b * y⁻¹) * x⁻¹) ∈ W := W.mul_mem ha hconj
    have heq : (a * x⁻¹) * (x * (b * y⁻¹) * x⁻¹) = (a * b) * (x * y)⁻¹ := by
      group
    rw [heq] at hmul
    exact hWV hmul
  have hInv : ContinuousInv G := by
    refine ⟨continuous_iff_continuousAt.mpr fun x => ?_⟩
    rw [ContinuousAt]
    refine ((hNhdsR x).tendsto_iff (hNhdsR x⁻¹)).mpr ?_
    intro V hV
    rcases hnorm V hV with ⟨W, hW, hWn, hWV⟩
    refine ⟨W, hW, fun y hy => ?_⟩
    have hinv : (y * x⁻¹)⁻¹ ∈ W := W.inv_mem hy
    have hconj : x⁻¹ * (y * x⁻¹)⁻¹ * x ∈ W := by
      simpa [inv_inv] using hWn.conj_mem (y * x⁻¹)⁻¹ hinv x⁻¹
    have heq : x⁻¹ * (y * x⁻¹)⁻¹ * x = y⁻¹ * (x⁻¹)⁻¹ := by
      group
    rw [heq] at hconj
    exact hWV hconj
  have hTopGrp : IsTopologicalGroup G := {}
  have hT2 : T2Space G := by
    rw [t2Space_iff_disjoint_nhds]
    intro x y hxy
    rw [((hNhdsR x).disjoint_iff (hNhdsR y))]
    have hne : y * x⁻¹ ≠ 1 := by
      intro h
      exact hxy (eq_of_mul_inv_eq_one h).symm
    have hex : ∃ V ∈ Θ, y * x⁻¹ ∉ V := by
      by_contra hall
      push_neg at hall
      exact hne (hsep (y * x⁻¹) hall)
    rcases hex with ⟨V, hV, hnot⟩
    refine ⟨V, hV, V, hV, ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hmem : (z * y⁻¹)⁻¹ * (z * x⁻¹) ∈ V := V.mul_mem (V.inv_mem hzy) hzx
    have heq : (z * y⁻¹)⁻¹ * (z * x⁻¹) = y * x⁻¹ := by
      group
    rw [heq] at hmem
    exact hnot hmem
  exact ⟨hTopGrp, hT2, hNhdsR, hNhdsL, hUnif⟩
