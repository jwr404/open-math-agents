import OMAReductions.R_mo_441947_R2

namespace OMA.P_mo_441947_R2_H3

open Set

private lemma integral_affine (m k p q : ℝ) :
    (∫ y in p..q, m * y + k) = m * (q ^ 2 - p ^ 2) / 2 + k * (q - p) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

private lemma integral_left_ramp (L A h : ℝ) (hLA : L < A) :
    (∫ y in L..A, ((y - L) / (A - L)) * h) = (A - L) * h / 2 := by
  have hne : A - L ≠ 0 := by linarith
  have hrew : (fun y : ℝ => ((y - L) / (A - L)) * h) =
      fun y => (h / (A - L)) * y + (-L * h / (A - L)) := by
    funext y
    field_simp
    ring
  rw [hrew, integral_affine]
  field_simp
  ring

private lemma integral_right_ramp (A U h : ℝ) (hAU : A < U) :
    (∫ y in A..U, ((U - y) / (U - A)) * h) = (U - A) * h / 2 := by
  have hne : U - A ≠ 0 := by linarith
  have hrew : (fun y : ℝ => ((U - y) / (U - A)) * h) =
      fun y => (-h / (U - A)) * y + (U * h / (U - A)) := by
    funext y
    field_simp
    ring
  rw [hrew, integral_affine]
  field_simp
  ring

private lemma integral_subinterval_le {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : Continuous f) (hnn : ∀ x ∈ Icc a d, 0 ≤ f x)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ x in b..c, f x) ≤ ∫ x in a..d, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b d)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable b c) (hf.intervalIntegrable c d)
  have hn1 : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg hab fun x hx => hnn x ⟨hx.1, hx.2.trans (hbc.trans hcd)⟩
  have hn2 : 0 ≤ ∫ x in c..d, f x :=
    intervalIntegral.integral_nonneg hcd fun x hx => hnn x ⟨(hab.trans hbc).trans hx.1, hx.2⟩
  linarith

private lemma exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
  linarith

private lemma exp_neg_quarter_le : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
  have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem ratio_le_of_apex_nonpos {c l u a h : ℝ}
    (hc : 0 ≤ c) (hl : -1 ≤ l) (hlu : l < u) (hu : u ≤ 1)
    (ha : a ∈ Icc l u) (hh : 0 < h) (ha0 : a ≤ 0)
    (hleft : ∀ t ∈ Icc (0 : ℝ) 1, t * h ≤ (1 - ((1 - t) * l + t * a) ^ 2) *
      Real.exp (-c * ((1 - t) * l + t * a) ^ 2))
    (hright : ∀ t ∈ Icc (0 : ℝ) 1, t * h ≤ (1 - ((1 - t) * u + t * a) ^ 2) *
      Real.exp (-c * ((1 - t) * u + t * a) ^ 2)) :
    ((u - l) * h / 2) / (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.exp (-c * x ^ 2)) ≤
      359 / 360 := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2) * Real.exp (-c * x ^ 2)
  let s : ℝ := Real.sqrt (1 + c)
  have hs1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  have hsne : s ≠ 0 := hs0.ne'
  have hs2 : s ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  let F : ℝ → ℝ := fun y => f (y / s)
  have hF_cont : Continuous F := by dsimp [F, f]; fun_prop
  let L : ℝ := s * l
  let U : ℝ := s * u
  let A : ℝ := s * a
  have hsL : -s ≤ L := by nlinarith
  have hLU : L < U := mul_lt_mul_of_pos_left hlu hs0
  have hUs : U ≤ s := by nlinarith
  have hLA : L ≤ A := mul_le_mul_of_nonneg_left ha.1 hs0.le
  have hAU : A ≤ U := mul_le_mul_of_nonneg_left ha.2 hs0.le
  have hA0 : A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le ha0
  have hL_edge : ∀ t ∈ Icc (0 : ℝ) 1, t * h ≤ F ((1 - t) * L + t * A) := by
    intro t ht
    have harg : ((1 - t) * L + t * A) / s = (1 - t) * l + t * a := by
      dsimp only [L, A]
      field_simp
    simpa only [F, f, harg] using hleft t ht
  have hR_edge : ∀ t ∈ Icc (0 : ℝ) 1, t * h ≤ F ((1 - t) * U + t * A) := by
    intro t ht
    have harg : ((1 - t) * U + t * A) / s = (1 - t) * u + t * a := by
      dsimp only [U, A]
      field_simp
    simpa only [F, f, harg] using hright t ht
  have hF_nonneg : ∀ y ∈ Icc (-s) s, 0 ≤ F y := by
    intro y hy
    have hys : y / s ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hs0).mpr (by linarith [hy.1]), (div_le_iff₀ hs0).mpr (by linarith [hy.2])⟩
    have h1y : 0 ≤ 1 - (y / s) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - y / s by linarith [hys.2])
        (show 0 ≤ 1 + y / s by linarith [hys.1])]
    exact mul_nonneg h1y (Real.exp_pos _).le
  have hF_le_exp : ∀ y : ℝ, F y ≤ Real.exp (-(y ^ 2)) := by
    intro y
    have h1 := Real.add_one_le_exp (-((y / s) ^ 2))
    have h2 : 1 - (y / s) ^ 2 ≤ Real.exp (-((y / s) ^ 2)) := by linarith
    calc F y = (1 - (y / s) ^ 2) * Real.exp (-c * (y / s) ^ 2) := rfl
      _ ≤ Real.exp (-((y / s) ^ 2)) * Real.exp (-c * (y / s) ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-((1 + c) * (y / s) ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ = Real.exp (-(y ^ 2)) := by
          congr 2
          rw [← hs2]
          field_simp
  have hF_ge_parab : ∀ y ∈ Icc (0 : ℝ) (1 / 2 : ℝ), 1 - y ^ 2 ≤ F y := by
    intro y hy
    have hys0 : 0 ≤ y / s := div_nonneg hy.1 hs0.le
    have hys1 : y / s ≤ 1 := (div_le_iff₀ hs0).mpr (by linarith [hy.2, hs1])
    have h1z : 0 ≤ 1 - (y / s) ^ 2 := by nlinarith
    have h2 : 1 - c * (y / s) ^ 2 ≤ Real.exp (-c * (y / s) ^ 2) := by
      linarith [Real.add_one_le_exp (-c * (y / s) ^ 2)]
    have hy2 : y ^ 2 = (1 + c) * (y / s) ^ 2 := by
      rw [← hs2]
      field_simp
    calc 1 - y ^ 2 = 1 - (1 + c) * (y / s) ^ 2 := by rw [hy2]
      _ ≤ (1 - (y / s) ^ 2) * (1 - c * (y / s) ^ 2) := by
          nlinarith [mul_nonneg hc (sq_nonneg ((y / s) ^ 2))]
      _ ≤ (1 - (y / s) ^ 2) * Real.exp (-c * (y / s) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 h1z
      _ = F y := rfl
  have hI_eq : (∫ y in (-s)..s, F y) = s * ∫ x in (-1 : ℝ)..1, f x := by
    have hrew : F = fun y => f (s⁻¹ * y + 0) := by
      funext y
      simp [F, div_eq_inv_mul]
    rw [hrew, intervalIntegral.integral_comp_mul_add f (inv_ne_zero hsne) 0]
    have hlo : s⁻¹ * (-s) + 0 = -1 := by field_simp; ring
    have hhi : s⁻¹ * s + 0 = 1 := by field_simp; ring
    rw [hlo, hhi, smul_eq_mul, inv_inv]
  have hI_le_three : (∫ y in (-s)..s, F y) ≤ 3 := by
    have h1 : (∫ y in (-s)..(-1 : ℝ), F y) ≤ 1 / 2 := by
      have hmono : (∫ y in (-s)..(-1 : ℝ), F y) ≤ ∫ y in (-s)..(-1 : ℝ), Real.exp y := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hF_cont.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro y hy
        refine (hF_le_exp y).trans (Real.exp_le_exp.mpr ?_)
        nlinarith [hy.2]
      rw [integral_exp] at hmono
      linarith [exp_neg_one_le, Real.exp_pos (-s)]
    have h2 : (∫ y in (-1 : ℝ)..1, F y) ≤ 2 := by
      have hmono : (∫ y in (-1 : ℝ)..1, F y) ≤ ∫ _y in (-1 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (hF_cont.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro y _
        exact (hF_le_exp y).trans (by simpa using Real.exp_le_exp.mpr (by nlinarith : -(y ^ 2) ≤ 0))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have h3 : (∫ y in (1 : ℝ)..s, F y) ≤ 1 / 2 := by
      have hmono : (∫ y in (1 : ℝ)..s, F y) ≤ ∫ y in (1 : ℝ)..s, Real.exp (-y) := by
        apply intervalIntegral.integral_mono_on hs1
          (hF_cont.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro y hy
        refine (hF_le_exp y).trans (Real.exp_le_exp.mpr ?_)
        nlinarith [hy.1]
      have heval : (∫ y in (1 : ℝ)..s, Real.exp (-y)) = Real.exp (-1) - Real.exp (-s) := by
        have hrew : (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp ((-1) * y + 0) := by
          funext y
          ring_nf
        rw [hrew, intervalIntegral.integral_comp_mul_add Real.exp (by norm_num : (-1 : ℝ) ≠ 0) 0,
          show (-1 : ℝ) * 1 + 0 = -1 by norm_num,
          show (-1 : ℝ) * s + 0 = -s by ring,
          integral_exp, smul_eq_mul]
        norm_num
      rw [heval] at hmono
      linarith [exp_neg_one_le, Real.exp_pos (-s)]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-s) (-1)) (hF_cont.intervalIntegrable (-1) s)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-1) 1) (hF_cont.intervalIntegrable 1 s)
    linarith
  have hF_half_int : 11 / 24 ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ), F y := by
    have hmono : (∫ y in (0 : ℝ)..(1 / 2 : ℝ), 1 - y ^ 2) ≤
        ∫ y in (0 : ℝ)..(1 / 2 : ℝ), F y :=
      intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hF_cont.intervalIntegrable _ _)
        hF_ge_parab
    have heval : (∫ y in (0 : ℝ)..(1 / 2 : ℝ), 1 - y ^ 2) = 11 / 24 := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, integral_pow, smul_eq_mul]
      norm_num
    linarith
  have hleft_int : (A - L) * h / 2 ≤ ∫ y in L..A, F y := by
    rcases hLA.eq_or_lt with hEq | hLt
    · simp [hEq]
    · have hmono : (∫ y in L..A, ((y - L) / (A - L)) * h) ≤ ∫ y in L..A, F y := by
        apply intervalIntegral.integral_mono_on hLt.le
          (Continuous.intervalIntegrable (by fun_prop) _ _) (hF_cont.intervalIntegrable _ _)
        intro y hy
        have ht : (y - L) / (A - L) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hy.1]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith [hy.2])⟩
        have harg : (1 - (y - L) / (A - L)) * L + ((y - L) / (A - L)) * A = y := by
          have : A - L ≠ 0 := by linarith
          field_simp
          ring
        simpa only [harg] using hL_edge ((y - L) / (A - L)) ht
      rwa [integral_left_ramp L A h hLt] at hmono
  have hsplit_F : (∫ y in (-s)..s, F y) =
      (∫ y in (-s)..0, F y) + (∫ y in (0 : ℝ)..(1 / 2 : ℝ), F y) +
        (∫ y in (1 / 2 : ℝ)..s, F y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-s) 0) (hF_cont.intervalIntegrable 0 s)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable 0 (1 / 2)) (hF_cont.intervalIntegrable (1 / 2) s)
    linarith
  have hhalf_s_nn : 0 ≤ ∫ y in (1 / 2 : ℝ)..s, F y :=
    intervalIntegral.integral_nonneg (by linarith) fun y hy =>
      hF_nonneg y ⟨by linarith [hy.1, hs1], hy.2⟩
  have hgap : (U - L) * h / 2 + 1 / 120 ≤ ∫ y in (-s)..s, F y := by
    by_cases hU0 : U ≤ 0
    · have hright_int : (U - A) * h / 2 ≤ ∫ y in A..U, F y := by
        rcases hAU.eq_or_lt with hEq | hLt
        · simp [hEq]
        · have hmono : (∫ y in A..U, ((U - y) / (U - A)) * h) ≤ ∫ y in A..U, F y := by
            apply intervalIntegral.integral_mono_on hLt.le
              (Continuous.intervalIntegrable (by fun_prop) _ _) (hF_cont.intervalIntegrable _ _)
            intro y hy
            have ht : (U - y) / (U - A) ∈ Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith [hy.2]) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith [hy.1])⟩
            have harg : (1 - (U - y) / (U - A)) * U + ((U - y) / (U - A)) * A = y := by
              have : U - A ≠ 0 := by linarith
              field_simp
              ring
            simpa only [harg] using hR_edge ((U - y) / (U - A)) ht
          rwa [integral_right_ramp A U h hLt] at hmono
      have hLU_int : (∫ y in L..U, F y) = (∫ y in L..A, F y) + ∫ y in A..U, F y :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable L A) (hF_cont.intervalIntegrable A U)).symm
      have hLU_sub : (∫ y in L..U, F y) ≤ ∫ y in (-s)..0, F y :=
        integral_subinterval_le hF_cont (fun y hy => hF_nonneg y ⟨hy.1, hy.2.trans hs0.le⟩)
          hsL hLU.le hU0
      have htri : (U - L) * h / 2 = (A - L) * h / 2 + (U - A) * h / 2 := by ring
      linarith
    · push Not at hU0
      have hAU_lt : A < U := by linarith
      let M : ℝ := min U (1 / 2)
      have h0M : 0 ≤ M := le_min hU0.le (by norm_num)
      have hMU : M ≤ U := min_le_left U (1 / 2)
      have hMhalf : M ≤ 1 / 2 := min_le_right U (1 / 2)
      let φR : ℝ → ℝ := fun y => ((U - y) / (U - A)) * h
      have hφR_cont : Continuous φR := by dsimp [φR]; fun_prop
      have hφR_le : ∀ y ∈ Icc A U, φR y ≤ F y := by
        intro y hy
        have ht : (U - y) / (U - A) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hy.2]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith [hy.1])⟩
        have harg : (1 - (U - y) / (U - A)) * U + ((U - y) / (U - A)) * A = y := by
          have : U - A ≠ 0 := by linarith
          field_simp
          ring
        simpa only [φR, harg] using hR_edge ((U - y) / (U - A)) ht
      have hφR_split : (U - A) * h / 2 =
          (∫ y in A..0, φR y) + (∫ y in (0 : ℝ)..M, φR y) + (∫ y in M..U, φR y) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hφR_cont.intervalIntegrable A 0) (hφR_cont.intervalIntegrable 0 U)
        have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hφR_cont.intervalIntegrable 0 M) (hφR_cont.intervalIntegrable M U)
        have hfull : (∫ y in A..U, φR y) = (U - A) * h / 2 := integral_right_ramp A U h hAU_lt
        linarith
      have hpart1 : (A - L) * h / 2 + (∫ y in A..0, φR y) ≤ ∫ y in (-s)..0, F y := by
        have hA0_mono : (∫ y in A..0, φR y) ≤ ∫ y in A..0, F y :=
          intervalIntegral.integral_mono_on hA0 (hφR_cont.intervalIntegrable _ _)
            (hF_cont.intervalIntegrable _ _) fun y hy => hφR_le y ⟨hy.1, hy.2.trans hU0.le⟩
        have hL0_eq : (∫ y in L..0, F y) = (∫ y in L..A, F y) + ∫ y in A..0, F y :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hF_cont.intervalIntegrable L A) (hF_cont.intervalIntegrable A 0)).symm
        have hL0_sub : (∫ y in L..0, F y) ≤ ∫ y in (-s)..0, F y :=
          integral_subinterval_le hF_cont (fun y hy => hF_nonneg y ⟨hy.1, hy.2.trans hs0.le⟩)
            hsL (hLA.trans hA0) le_rfl
        linarith
      have hpart2 : (∫ y in (0 : ℝ)..M, φR y) + 1 / 120 ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ), F y := by
        have hφR0 : φR 0 ≤ 1 := by
          have h0_mem : (0 : ℝ) ∈ Icc A U := ⟨hA0, hU0.le⟩
          have hF0 : F 0 ≤ 1 := by simpa using hF_le_exp 0
          exact (hφR_le 0 h0_mem).trans hF0
        have hφR_half : φR (1 / 2) ≤ 4 / 5 := by
          by_cases hUhalf : 1 / 2 ≤ U
          · have hF_half : F (1 / 2) ≤ 4 / 5 := by
              calc F (1 / 2) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2)) := hF_le_exp (1 / 2)
                _ = Real.exp (-(1 / 4 : ℝ)) := by norm_num
                _ ≤ 4 / 5 := exp_neg_quarter_le
            exact (hφR_le (1 / 2) ⟨by linarith, hUhalf⟩).trans hF_half
          · have hneg : φR (1 / 2) ≤ 0 := by
              dsimp only [φR]
              exact mul_nonpos_of_nonpos_of_nonneg
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hh.le
            linarith
        have hmono1 : (∫ y in (0 : ℝ)..M, φR y) ≤ ∫ y in (0 : ℝ)..M, (1 - (2 / 5 : ℝ) * y) := by
          apply intervalIntegral.integral_mono_on h0M (hφR_cont.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          intro y hy
          have haff : φR y = (1 - 2 * y) * φR 0 + (2 * y) * φR (1 / 2) := by
            dsimp only [φR]
            ring
          have hyhalf : y ≤ 1 / 2 := hy.2.trans hMhalf
          calc φR y = (1 - 2 * y) * φR 0 + (2 * y) * φR (1 / 2) := haff
            _ ≤ (1 - 2 * y) * 1 + (2 * y) * (4 / 5) :=
                add_le_add (mul_le_mul_of_nonneg_left hφR0 (by linarith))
                  (mul_le_mul_of_nonneg_left hφR_half (by linarith [hy.1]))
            _ = 1 - (2 / 5 : ℝ) * y := by ring
        have hmono2 : (∫ y in (0 : ℝ)..M, (1 - (2 / 5 : ℝ) * y)) ≤
            ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - (2 / 5 : ℝ) * y) :=
          integral_subinterval_le (by fun_prop) (fun y hy => by linarith [hy.1, hy.2])
            le_rfl h0M hMhalf
        have heval : (∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - (2 / 5 : ℝ) * y)) = 9 / 20 := by
          have hrew : (fun y : ℝ => 1 - (2 / 5 : ℝ) * y) = fun y => -(2 / 5 : ℝ) * y + 1 := by
            funext y
            ring
          rw [hrew, integral_affine]
          norm_num
        linarith
      have hpart3 : (∫ y in M..U, φR y) ≤ ∫ y in (1 / 2 : ℝ)..s, F y := by
        by_cases hUhalf : U ≤ 1 / 2
        · have hMU_eq : M = U := min_eq_left hUhalf
          rw [hMU_eq, intervalIntegral.integral_same]
          exact hhalf_s_nn
        · push Not at hUhalf
          have hM_eq : M = 1 / 2 := min_eq_right hUhalf.le
          rw [hM_eq]
          have hmono : (∫ y in (1 / 2 : ℝ)..U, φR y) ≤ ∫ y in (1 / 2 : ℝ)..U, F y :=
            intervalIntegral.integral_mono_on hUhalf.le (hφR_cont.intervalIntegrable _ _)
              (hF_cont.intervalIntegrable _ _) fun y hy => hφR_le y ⟨by linarith [hy.1], hy.2⟩
          have hsub : (∫ y in (1 / 2 : ℝ)..U, F y) ≤ ∫ y in (1 / 2 : ℝ)..s, F y :=
            integral_subinterval_le hF_cont (fun y hy => hF_nonneg y ⟨by linarith [hy.1, hs1], hy.2⟩)
              (by linarith [hs1]) hUhalf.le hUs
          exact hmono.trans hsub
      have htri : (U - L) * h / 2 = (A - L) * h / 2 + (U - A) * h / 2 := by ring
      linarith
  have hUL_pos : 0 < (U - L) * h / 2 := by positivity
  have hIF_pos : 0 < ∫ y in (-s)..s, F y := by linarith
  have hIf_pos : 0 < ∫ x in (-1 : ℝ)..1, f x := by
    by_contra hcon
    push Not at hcon
    have : ∫ y in (-s)..s, F y ≤ 0 := by rw [hI_eq]; exact mul_nonpos_of_nonneg_of_nonpos hs0.le hcon
    linarith
  have hbound : 360 * ((U - L) * h / 2) ≤ 359 * ∫ y in (-s)..s, F y := by linarith
  have hdiv : ((U - L) * h / 2) / (∫ y in (-s)..s, F y) ≤ 359 / 360 := by
    rw [div_le_div_iff₀ hIF_pos (by norm_num)]
    linarith
  have hcancel : ((u - l) * h / 2) / (∫ x in (-1 : ℝ)..1, f x) =
      ((U - L) * h / 2) / (∫ y in (-s)..s, F y) := by
    rw [hI_eq]
    dsimp only [U, L]
    field_simp
  rw [hcancel]
  exact hdiv

end OMA.P_mo_441947_R2_H3

theorem OMA.solution : OMA.R_mo_441947_R2.H3 := by
  refine ⟨359 / 360, by norm_num, ?_⟩
  rintro r ⟨c, l, u, a, h, hc, hl, hlu, hu, ha, hh, hleft, hright, rfl⟩
  by_cases ha0 : a ≤ 0
  · exact OMA.P_mo_441947_R2_H3.ratio_le_of_apex_nonpos hc hl hlu hu ha hh ha0 hleft hright
  · have hsym := OMA.P_mo_441947_R2_H3.ratio_le_of_apex_nonpos hc
      (by linarith : -1 ≤ -u) (by linarith : -u < -l) (by linarith : -l ≤ 1)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ hh (by linarith : -a ≤ 0)
      (fun t ht => by
        have harg : (1 - t) * (-u) + t * (-a) = -((1 - t) * u + t * a) := by ring
        simpa only [harg, neg_sq] using hright t ht)
      (fun t ht => by
        have harg : (1 - t) * (-l) + t * (-a) = -((1 - t) * l + t * a) := by ring
        simpa only [harg, neg_sq] using hleft t ht)
    simpa only [sub_neg_eq_add, neg_add_eq_sub] using hsym
