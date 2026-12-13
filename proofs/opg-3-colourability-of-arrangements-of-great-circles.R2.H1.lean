import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R2

namespace OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
open scoped Matrix

private lemma inner_toLp_eq_dotProduct (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 3 → ℝ) :
    inner ℝ x (WithLp.toLp 2 u) = (⇑x) ⬝ᵥ u := by
  simp [PiLp.inner_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma dotProduct_cross_left (a b : Fin 3 → ℝ) :
    a ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma dotProduct_cross_right (a b : Fin 3 → ℝ) :
    b ⬝ᵥ (a ⨯₃ b) = 0 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma cross_anticomm' (a b : Fin 3 → ℝ) :
    b ⨯₃ a = -(a ⨯₃ b) := by
  ext c
  fin_cases c <;> simp [crossProduct] <;> ring

private lemma cross_ne_zero_of_linearIndependent {a b c : EuclideanSpace ℝ (Fin 3)}
    (hlin : LinearIndependent ℝ ![a, b, c]) :
    (⇑a : Fin 3 → ℝ) ⨯₃ (⇑b : Fin 3 → ℝ) ≠ 0 := by
  intro h
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [crossProduct] using congr_fun h 0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [crossProduct] using congr_fun h 1
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [crossProduct] using congr_fun h 2
  have ha_ne : a ≠ 0 := hlin.ne_zero (0 : Fin 3)
  have hex : ∃ r : Fin 3, a r ≠ 0 := by
    by_contra! hall
    apply ha_ne
    ext s
    exact hall s
  obtain ⟨r, hr⟩ := hex
  have hsum : ∑ t : Fin 3, (![b r, -a r, 0] t) • (![a, b, c] t) = 0 := by
    rw [Fin.sum_univ_three]
    ext s
    fin_cases r <;> fin_cases s <;>
      simp <;>
      linarith [hc0, hc1, hc2]
  have hzero := Fintype.linearIndependent_iff.mp hlin ![b r, -a r, 0] hsum 1
  simp only [Matrix.cons_val_one] at hzero
  exact hr (neg_eq_zero.mp hzero)

end OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1

open scoped Matrix in
theorem OMA.solution :
    OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.H1 := by
  classical
  intro k n hk hlin
  dsimp only
  let v : Fin k → Fin 3 → ℝ := fun i => ⇑(n i)
  have htriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → v l ⬝ᵥ (v i ⨯₃ v j) ≠ 0 := by
    intro i j l hij hil hjl hd
    have h := hlin i j l hij hil hjl
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (v i ⨯₃ v j)
    have hiw : inner ℝ (n i) w = 0 := by
      rw [OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct]
      exact OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.dotProduct_cross_left _ _
    have hjw : inner ℝ (n j) w = 0 := by
      rw [OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct]
      exact OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.dotProduct_cross_right _ _
    have hlw : inner ℝ (n l) w = 0 := by
      rw [OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct]
      exact hd
    have hw0 : w = 0 := OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.eq_zero_of_inner_three_zero
      h hiw hjw hlw
    have hcross0 : v i ⨯₃ v j = 0 := by
      ext c
      exact congr_arg (fun z : EuclideanSpace ℝ (Fin 3) => z c) hw0
    exact OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.cross_ne_zero_of_linearIndependent
      h hcross0
  refine ⟨htriple, fun p hp => ?_⟩
  obtain ⟨i, j, hij, hpi, hpj⟩ := hp
  obtain ⟨l₀, hil₀, hjl₀⟩ := OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.exists_third_index hk i j
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (v i ⨯₃ v j)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hcross0 : v i ⨯₃ v j = 0 := by
      ext c
      exact congr_arg (fun z : EuclideanSpace ℝ (Fin 3) => z c) hw0
    exact OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.cross_ne_zero_of_linearIndependent
      (hlin i j l₀ hij hil₀ hjl₀) hcross0
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let q : EuclideanSpace ℝ (Fin 3) := (‖w‖⁻¹) • w
  have hqn : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  have hqi : OMA.S_opg_3_colourability_of_arrangements_of_great_circles.OnCircle (n i) q := by
    refine ⟨hqn, ?_⟩
    rw [real_inner_smul_right,
      OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct,
      OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.dotProduct_cross_left,
      mul_zero]
  have hqj : OMA.S_opg_3_colourability_of_arrangements_of_great_circles.OnCircle (n j) q := by
    refine ⟨hqn, ?_⟩
    rw [real_inner_smul_right,
      OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct,
      OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.dotProduct_cross_right,
      mul_zero]
  rcases OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.two_circles_antipodal
      hk hlin hij hqi hqj hpi hpj with rfl | rfl
  · refine ⟨i, j, hij, hpi, hpj, fun l hil hjl => ?_⟩
    rw [real_inner_smul_right,
      OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct]
    have hne := htriple i j l hij hil hjl
    have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr hwn
    rw [mul_assoc, ← sq]
    exact mul_pos hpos (sq_pos_of_ne_zero hne)
  · refine ⟨j, i, hij.symm, hpj, hpi, fun l hjl hil => ?_⟩
    have hrhs : (⇑(n l)) ⬝ᵥ ((⇑(n j)) ⨯₃ (⇑(n i))) = -(v l ⬝ᵥ (v i ⨯₃ v j)) := by
      change v l ⬝ᵥ (v j ⨯₃ v i) = -(v l ⬝ᵥ (v i ⨯₃ v j))
      rw [OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.cross_anticomm',
        dotProduct_neg]
    rw [inner_neg_right, real_inner_smul_right,
      OMA.P_opg_3_colourability_of_arrangements_of_great_circles_R2_H1.inner_toLp_eq_dotProduct,
      hrhs]
    have hne := htriple i j l hij hil hjl
    have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr hwn
    have heq : -(‖w‖⁻¹ * (v l ⬝ᵥ (v i ⨯₃ v j))) * -(v l ⬝ᵥ (v i ⨯₃ v j)) =
        ‖w‖⁻¹ * (v l ⬝ᵥ (v i ⨯₃ v j)) ^ 2 := by ring
    rw [heq]
    exact mul_pos hpos (sq_pos_of_ne_zero hne)
