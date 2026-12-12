import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @jwr404

open Complex Set

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro t ht
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  set u : ℝ := 1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2
  set v : ℝ := 2 * Real.sqrt u + 3 - t ^ 2
  set s : ℝ := Real.sqrt v
  have hu : 1 ≤ u := by
    dsimp [u]
    nlinarith [sq_nonneg (1 - t ^ 2), ht2_le]
  have hsu : 1 ≤ Real.sqrt u := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hv : 4 ≤ v := by
    dsimp [v]
    linarith
  have hs : 2 ≤ s := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [s, h4] using Real.sqrt_le_sqrt hv
  have hs_pos : 0 < s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · change ((t : ℂ) + (s : ℂ)) ≠ 0
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1, hs])
  · change ((t : ℂ) - (s : ℂ)) ≠ 0
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ht.2, hs])
  · change (-(t : ℂ) + Complex.I * ((Real.sqrt 3 * (1 - t ^ 2) / s : ℝ) : ℂ)) ≠ 0
    intro hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
    have ht0 : t = 0 := by linarith
    have him := congrArg Complex.im hz
    simp only [ht0, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.zero_im,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one] at him
    have hpos : 0 < Real.sqrt 3 / s := div_pos (Real.sqrt_pos.mpr (by norm_num)) hs_pos
    linarith
