import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `itp-gaussian-interference-channel.R1.H2.R1.H1.R1.H3.R1.H1`

Single-user and strong-interference finite-blocklength converses for the two-user
Gaussian interference channel via Donsker–Varadhan change of measure and Gaussian
convolution smoothing.
-/

namespace ItpGaussianICConverse

open Real MeasureTheory
open scoped BigOperators ENNReal NNReal

open OMA.S_itp_gaussian_interference_channel

private noncomputable def gN (v : ℝ) {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPdf1D v (z i)

/-! ## 1D Gaussian density and moment identities -/

private lemma gaussianPdf1D_pos {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < gaussianPdf1D v x := by
  unfold gaussianPdf1D
  positivity

private lemma gaussianPdf1D_nonneg {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 ≤ gaussianPdf1D v x :=
  (gaussianPdf1D_pos hv x).le

private lemma measurable_gaussianPdf1D (v : ℝ) : Measurable (gaussianPdf1D v) := by
  unfold gaussianPdf1D
  fun_prop

private lemma gaussianPdf1D_eq_gaussianPDFReal {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPdf1D v x = ProbabilityTheory.gaussianPDFReal 0 ⟨v, hv.le⟩ x := by
  simp [gaussianPdf1D, ProbabilityTheory.gaussianPDFReal, one_div]; rfl

private lemma integrable_gaussianPdf1D {v : ℝ} (hv : 0 < v) : Integrable (gaussianPdf1D v) := by
  have h : gaussianPdf1D v = ProbabilityTheory.gaussianPDFReal 0 ⟨v, hv.le⟩ :=
    funext (gaussianPdf1D_eq_gaussianPDFReal hv)
  rw [h]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨v, hv.le⟩

private lemma integral_gaussianPdf1D {v : ℝ} (hv : 0 < v) : ∫ x : ℝ, gaussianPdf1D v x = 1 := by
  have h : gaussianPdf1D v = ProbabilityTheory.gaussianPDFReal 0 ⟨v, hv.le⟩ :=
    funext (gaussianPdf1D_eq_gaussianPDFReal hv)
  have hvne : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := fun h0 => hv.ne' (congrArg NNReal.toReal h0)
  rw [h]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hvne

private lemma lintegral_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPdf1D v x) = 1 := by
  have h : (fun x : ℝ => ENNReal.ofReal (gaussianPdf1D v x)) =
      fun x => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 ⟨v, hv.le⟩ x) := by
    ext x
    rw [gaussianPdf1D_eq_gaussianPDFReal hv]
  have hvne : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := fun h0 => hv.ne' (congrArg NNReal.toReal h0)
  rw [h]
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 hvne

private lemma integrable_mul_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ => x * gaussianPdf1D v x) := by
  have h : (fun x : ℝ => x * gaussianPdf1D v x) =
      fun x => (1 / Real.sqrt (2 * Real.pi * v)) * (x ^ (1 : ℝ) * Real.exp (-(1 / (2 * v)) * x ^ 2)) := by
    ext x
    unfold gaussianPdf1D
    rw [Real.rpow_one]
    ring
  rw [h]
  have hb : 0 < 1 / (2 * v) := by positivity
  exact (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 1)).const_mul _

private lemma integrable_sq_mul_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ => x ^ 2 * gaussianPdf1D v x) := by
  have h : (fun x : ℝ => x ^ 2 * gaussianPdf1D v x) =
      fun x => (1 / Real.sqrt (2 * Real.pi * v)) * (x ^ (2 : ℝ) * Real.exp (-(1 / (2 * v)) * x ^ 2)) := by
    ext x
    unfold gaussianPdf1D
    rw [Real.rpow_two]
    ring
  rw [h]
  have hb : 0 < 1 / (2 * v) := by positivity
  exact (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)).const_mul _

private lemma integral_mul_gaussianPdf1D {v : ℝ} (_hv : 0 < v) :
    ∫ x : ℝ, x * gaussianPdf1D v x = 0 := by
  have hneg : ∫ x : ℝ, (-x) * gaussianPdf1D v (-x) = ∫ x : ℝ, x * gaussianPdf1D v x :=
    integral_neg_eq_self (fun x => x * gaussianPdf1D v x) volume
  have heq : (fun x : ℝ => (-x) * gaussianPdf1D v (-x)) = fun x => -(x * gaussianPdf1D v x) := by
    ext x
    unfold gaussianPdf1D
    ring
  rw [heq, integral_neg] at hneg
  linarith

private lemma integral_sq_mul_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, x ^ 2 * gaussianPdf1D v x = v := by
  let vnn : ℝ≥0 := ⟨v, hv.le⟩
  have hvne : vnn ≠ 0 := fun h => hv.ne' (congrArg NNReal.toReal h)
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := vnn)
  have hmean := ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := vnn)
  have hmem : MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 0 vnn) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hvar
  simp only [hmean, sub_zero] at hvar
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hvne] at hvar
  have hcongr : (fun x : ℝ => gaussianPdf1D v x * x ^ 2) =
      fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 vnn x • x ^ 2 := by
    ext x
    rw [gaussianPdf1D_eq_gaussianPDFReal hv, smul_eq_mul]
  calc
    ∫ x : ℝ, x ^ 2 * gaussianPdf1D v x = ∫ x : ℝ, gaussianPdf1D v x * x ^ 2 := by
      congr 1; ext x; ring
    _ = ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 vnn x • x ^ 2 := by rw [hcongr]
    _ = (vnn : ℝ) := hvar
    _ = v := rfl

private lemma integrable_add_sq_mul_gaussianPdf1D (c : ℝ) :
    Integrable (fun x : ℝ => (x + c) ^ 2 * gaussianPdf1D 1 x) := by
  have hexp : (fun x : ℝ => (x + c) ^ 2 * gaussianPdf1D 1 x) =
      fun x => (x ^ 2 * gaussianPdf1D 1 x + (2 * c) * (x * gaussianPdf1D 1 x)) +
        c ^ 2 * gaussianPdf1D 1 x := by
    ext x; ring
  rw [hexp]
  exact ((integrable_sq_mul_gaussianPdf1D one_pos).add
    ((integrable_mul_gaussianPdf1D one_pos).const_mul _)).add
    ((integrable_gaussianPdf1D one_pos).const_mul _)

private lemma integral_add_sq_mul_gaussianPdf1D (c : ℝ) :
    ∫ x : ℝ, (x + c) ^ 2 * gaussianPdf1D 1 x = 1 + c ^ 2 := by
  have hexp : (fun x : ℝ => (x + c) ^ 2 * gaussianPdf1D 1 x) =
      fun x => (x ^ 2 * gaussianPdf1D 1 x + 2 * c * (x * gaussianPdf1D 1 x)) +
        c ^ 2 * gaussianPdf1D 1 x := by
    ext x; ring
  have h1 : Integrable (fun x : ℝ => x ^ 2 * gaussianPdf1D 1 x + 2 * c * (x * gaussianPdf1D 1 x)) :=
    (integrable_sq_mul_gaussianPdf1D one_pos).add ((integrable_mul_gaussianPdf1D one_pos).const_mul (2 * c))
  rw [hexp, integral_add h1 ((integrable_gaussianPdf1D one_pos).const_mul (c ^ 2)),
    integral_add (integrable_sq_mul_gaussianPdf1D one_pos)
      ((integrable_mul_gaussianPdf1D one_pos).const_mul (2 * c)),
    integral_const_mul, integral_const_mul,
    integral_sq_mul_gaussianPdf1D one_pos, integral_mul_gaussianPdf1D one_pos,
    integral_gaussianPdf1D one_pos]
  ring

/-! ## 1D Gaussian convolution for `a > 1` -/

private lemma integral_conv_1d {a : ℝ} (ha : 1 < a) (z₂ : ℝ) :
    ∫ w : ℝ, a * gaussianPdf1D 1 (a * (z₂ - w)) * gaussianPdf1D (1 - 1 / a ^ 2) w =
      gaussianPdf1D 1 z₂ := by
  have ha0 : a ≠ 0 := by linarith
  have ha2 : 1 < a ^ 2 := by nlinarith
  set v₂ : ℝ := 1 - 1 / a ^ 2
  have hv₂ : 0 < v₂ := by
    dsimp [v₂]
    rw [sub_pos, div_lt_one (by positivity)]
    exact ha2
  let k : ℝ := a ^ 2 / (2 * v₂)
  have hk : 0 < k := by positivity
  have hexp : ∀ w : ℝ,
      -((a * (z₂ - w)) ^ 2) / (2 * 1) + -(w ^ 2) / (2 * v₂) =
        -(z₂ ^ 2) / 2 - k * (w - v₂ * z₂) ^ 2 := by
    intro w
    have hv2_eq : v₂ = (a ^ 2 - 1) / a ^ 2 := by dsimp [v₂]; field_simp
    have ha2_sub : a ^ 2 - 1 ≠ 0 := by linarith
    dsimp [k]
    rw [hv2_eq]
    field_simp
    ring
  have hfun : (fun w : ℝ => a * gaussianPdf1D 1 (a * (z₂ - w)) * gaussianPdf1D v₂ w) =
      fun w => (a * gaussianPdf1D 1 z₂ / Real.sqrt (2 * Real.pi * v₂)) *
        Real.exp (-k * (w - v₂ * z₂) ^ 2) := by
    ext w
    unfold gaussianPdf1D
    have he := hexp w
    calc
      a * (1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-((a * (z₂ - w)) ^ 2) / (2 * 1))) *
          (1 / Real.sqrt (2 * Real.pi * v₂) * Real.exp (-(w ^ 2) / (2 * v₂)))
          = (a / Real.sqrt (2 * Real.pi * v₂)) * (1 / Real.sqrt (2 * Real.pi * 1)) *
              (Real.exp (-((a * (z₂ - w)) ^ 2) / (2 * 1)) * Real.exp (-(w ^ 2) / (2 * v₂))) := by
            ring
      _ = (a / Real.sqrt (2 * Real.pi * v₂)) * (1 / Real.sqrt (2 * Real.pi * 1)) *
              Real.exp (-((a * (z₂ - w)) ^ 2) / (2 * 1) + -(w ^ 2) / (2 * v₂)) := by
            rw [Real.exp_add]
      _ = (a / Real.sqrt (2 * Real.pi * v₂)) * (1 / Real.sqrt (2 * Real.pi * 1)) *
              Real.exp (-(z₂ ^ 2) / 2 - k * (w - v₂ * z₂) ^ 2) := by rw [he]
      _ = (a * (1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(z₂ ^ 2) / (2 * 1))) /
              Real.sqrt (2 * Real.pi * v₂)) * Real.exp (-k * (w - v₂ * z₂) ^ 2) := by
            rw [sub_eq_add_neg, Real.exp_add]
            simp only [mul_one]
            ring
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-k * u ^ 2)) (v₂ * z₂),
    integral_gaussian]
  have hpi : Real.pi / k = (2 * Real.pi * v₂) / a ^ 2 := by
    dsimp [k]
    field_simp
  rw [hpi, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  have hden : Real.sqrt (2 * Real.pi * v₂) ≠ 0 := by positivity
  field_simp

private lemma lintegral_conv_1d {a : ℝ} (ha : 1 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : ℝ, ENNReal.ofReal (gaussianPdf1D (1 - 1 / a ^ 2) w) *
      (∫⁻ z₁ : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z₁) * f (z₁ / a + w)) =
      ∫⁻ z₂ : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z₂) * f z₂ := by
  have ha0 : 0 < a := by linarith
  have ha2 : 1 < a ^ 2 := by nlinarith
  set v₂ : ℝ := 1 - 1 / a ^ 2
  have hv₂ : 0 < v₂ := by
    dsimp [v₂]
    rw [sub_pos, div_lt_one (by positivity)]
    exact ha2
  have inner_eq : ∀ w : ℝ,
      (∫⁻ z₁ : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z₁) * f (z₁ / a + w)) =
        ∫⁻ z₂ : ℝ, ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w))) * f z₂ := by
    intro w
    let hfun : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (a * gaussianPdf1D 1 (a * u)) * f (u + w)
    have hhfun_meas : Measurable hfun :=
      ((Measurable.const_mul ((measurable_gaussianPdf1D 1).comp
        (measurable_const.mul measurable_id)) a).ennreal_ofReal).mul
        (hf.comp (measurable_id.add measurable_const))
    have hcomp : (fun z₁ : ℝ => ENNReal.ofReal (gaussianPdf1D 1 z₁) * f (z₁ / a + w)) =
        fun z₁ => ENNReal.ofReal a⁻¹ * hfun (a⁻¹ • z₁) := by
      ext z₁
      dsimp [hfun]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      · have h_eq : a⁻¹ * (a * gaussianPdf1D 1 (a * (a⁻¹ * z₁))) = gaussianPdf1D 1 z₁ := by
          field_simp
        exact h_eq.symm
      · rw [div_eq_inv_mul]
    rw [hcomp, lintegral_const_mul (ENNReal.ofReal a⁻¹) (f := fun z₁ : ℝ => hfun (a⁻¹ • z₁))
      (hhfun_meas.comp (measurable_const_smul a⁻¹))]
    have hmap : ∫⁻ z₁ : ℝ, hfun (a⁻¹ • z₁) =
        ∫⁻ u : ℝ, hfun u ∂Measure.map (a⁻¹ • ·) volume :=
      (lintegral_map hhfun_meas (measurable_const_smul a⁻¹)).symm
    rw [hmap, Measure.map_addHaar_smul volume (inv_ne_zero ha0.ne'),
      lintegral_smul_measure, Module.finrank_self, pow_one, inv_inv, abs_of_pos ha0,
      smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha0.ne',
      ENNReal.ofReal_one, one_mul]
    exact (lintegral_add_right_eq_self hfun (-w)).symm.trans (by
      congr 1; ext z₂; simp [hfun, sub_eq_add_neg])
  simp_rw [inner_eq]
  have hm : Measurable (Function.uncurry fun w z₂ : ℝ =>
      ENNReal.ofReal (gaussianPdf1D v₂ w) *
        (ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w))) * f z₂)) := by
    refine Measurable.mul ((measurable_gaussianPdf1D v₂).comp measurable_fst).ennreal_ofReal ?_
    refine Measurable.mul ?_ (hf.comp measurable_snd)
    exact (Measurable.const_mul
      ((measurable_gaussianPdf1D 1).comp
        (Measurable.const_mul (measurable_snd.sub measurable_fst) a)) a).ennreal_ofReal
  have hpull : (fun w : ℝ => ENNReal.ofReal (gaussianPdf1D v₂ w) *
      ∫⁻ z₂ : ℝ, ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w))) * f z₂) =
      fun w => ∫⁻ z₂ : ℝ, ENNReal.ofReal (gaussianPdf1D v₂ w) *
        (ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w))) * f z₂) := by
    ext w
    exact (lintegral_const_mul _ ((Measurable.const_mul ((measurable_gaussianPdf1D 1).comp
      (Measurable.const_mul (measurable_id.sub measurable_const) a)) a).ennreal_ofReal.mul hf)).symm
  rw [hpull]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  congr 1
  ext z₂
  have hl : (fun w : ℝ => ENNReal.ofReal (gaussianPdf1D v₂ w) *
      (ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w))) * f z₂)) =
      fun w => f z₂ * ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w)) * gaussianPdf1D v₂ w) := by
    ext w
    rw [ENNReal.ofReal_mul (mul_nonneg ha0.le (gaussianPdf1D_nonneg one_pos _))]
    ring
  rw [hl, lintegral_const_mul _ (by
    exact (Measurable.mul
      (Measurable.const_mul ((measurable_gaussianPdf1D 1).comp
        (Measurable.const_mul (measurable_const.sub measurable_id) a)) a)
      (measurable_gaussianPdf1D v₂)).ennreal_ofReal)]
  have hint : Integrable (fun w : ℝ => a * gaussianPdf1D 1 (a * (z₂ - w)) * gaussianPdf1D v₂ w) := by
    refine (integrable_gaussianPdf1D hv₂).bdd_mul (c := a / Real.sqrt (2 * Real.pi * 1)) ?_
      (ae_of_all _ fun w => ?_)
    · exact (Measurable.const_mul ((measurable_gaussianPdf1D 1).comp
        (Measurable.const_mul (measurable_const.sub measurable_id) a)) a).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg ha0.le (gaussianPdf1D_nonneg one_pos _))]
      unfold gaussianPdf1D
      calc
        a * (1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-((a * (z₂ - w)) ^ 2) / (2 * 1)))
            ≤ a * (1 / Real.sqrt (2 * Real.pi * 1) * 1) := by
              gcongr
              exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        _ = a / Real.sqrt (2 * Real.pi * 1) := by ring
  have hnonneg : ∀ w : ℝ, 0 ≤ a * gaussianPdf1D 1 (a * (z₂ - w)) * gaussianPdf1D v₂ w := fun w =>
    mul_nonneg (mul_nonneg ha0.le (gaussianPdf1D_nonneg one_pos _)) (gaussianPdf1D_nonneg hv₂ w)
  have hcoe : ∫⁻ w : ℝ, ENNReal.ofReal (a * gaussianPdf1D 1 (a * (z₂ - w)) * gaussianPdf1D v₂ w) =
      ENNReal.ofReal (gaussianPdf1D 1 z₂) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), integral_conv_1d ha z₂]
  rw [hcoe, mul_comm]

/-! ## Multivariate product Gaussian lemmas on `Fin n → ℝ` -/

private lemma gN_pos {v : ℝ} (hv : 0 < v) {n : ℕ} (z : Fin n → ℝ) : 0 < gN v z :=
  Finset.prod_pos fun _ _ => gaussianPdf1D_pos hv _

private lemma gN_nonneg {v : ℝ} (hv : 0 < v) {n : ℕ} (z : Fin n → ℝ) : 0 ≤ gN v z :=
  (gN_pos hv z).le

private lemma measurable_gN (v : ℝ) (n : ℕ) : Measurable (gN v (n := n)) := by
  unfold gN
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  exact (measurable_gaussianPdf1D v).comp (measurable_pi_apply i)

private lemma integrable_gN {v : ℝ} (hv : 0 < v) (n : ℕ) :
    Integrable (gN v (n := n)) := by
  unfold gN
  exact Integrable.fintype_prod fun _ => integrable_gaussianPdf1D hv

private lemma integral_gN {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∫ z : Fin n → ℝ, gN v z = 1 := by
  unfold gN
  rw [integral_fintype_prod_volume_eq_pow, integral_gaussianPdf1D hv, one_pow]

private lemma lintegral_gN {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (gN v z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gN hv n) (ae_of_all _ (gN_nonneg hv)),
    integral_gN hv n, ENNReal.ofReal_one]

private lemma gN_coord_prod {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (z : Fin n → ℝ) :
    (z i + c i) ^ 2 * gN 1 z =
      ∏ j : Fin n, if j = i then (z j + c j) ^ 2 * gaussianPdf1D 1 (z j)
        else gaussianPdf1D 1 (z j) := by
  unfold gN
  have hL := (Finset.mul_prod_erase Finset.univ (fun j : Fin n => gaussianPdf1D 1 (z j))
    (Finset.mem_univ i)).symm
  have hR := (Finset.mul_prod_erase Finset.univ (fun j : Fin n =>
    if j = i then (z j + c j) ^ 2 * gaussianPdf1D 1 (z j) else gaussianPdf1D 1 (z j))
    (Finset.mem_univ i)).symm
  rw [hL, hR, if_pos rfl, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
  exact (if_neg hjne).symm

private lemma integrable_coord_add_sq_mul_gN {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i + c i) ^ 2 * gN 1 z) := by
  let f : Fin n → ℝ → ℝ := fun j x =>
    if j = i then (x + c j) ^ 2 * gaussianPdf1D 1 x else gaussianPdf1D 1 x
  have hfun : (fun z : Fin n → ℝ => (z i + c i) ^ 2 * gN 1 z) =
      fun z => ∏ j : Fin n, f j (z j) :=
    funext (gN_coord_prod c i)
  rw [hfun]
  refine Integrable.fintype_prod_dep (μ := fun _ => (volume : Measure ℝ)) fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa [f] using integrable_add_sq_mul_gaussianPdf1D (c j)
  · simpa [f, hj] using integrable_gaussianPdf1D one_pos

private lemma integral_coord_add_sq_mul_gN {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    ∫ z : Fin n → ℝ, (z i + c i) ^ 2 * gN 1 z = 1 + (c i) ^ 2 := by
  let f : Fin n → ℝ → ℝ := fun j x =>
    if j = i then (x + c j) ^ 2 * gaussianPdf1D 1 x else gaussianPdf1D 1 x
  have hfun : (fun z : Fin n → ℝ => (z i + c i) ^ 2 * gN 1 z) =
      fun z => ∏ j : Fin n, f j (z j) :=
    funext (gN_coord_prod c i)
  rw [hfun, integral_fintype_prod_volume_eq_prod f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∫ x : ℝ, f i x) = 1 + (c i) ^ 2 := by
    simpa [f] using integral_add_sq_mul_gaussianPdf1D (c i)
  have hother : ∏ j ∈ Finset.univ.erase i, (∫ x : ℝ, f j x) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [f, hjne, ↓reduceIte]
    exact integral_gaussianPdf1D one_pos
  rw [hi, hother, mul_one]

private lemma lintegral_gN_conv :
    ∀ (n : ℕ) {a : ℝ} (_ : 1 < a) (f : (Fin n → ℝ) → ℝ≥0∞) (_ : Measurable f),
      ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN (1 - 1 / a ^ 2) w) *
        (∫⁻ z : Fin n → ℝ, ENNReal.ofReal (gN 1 z) * f (fun i => z i / a + w i)) =
        ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (gN 1 z) * f z
  | 0, a, _, f, _ => by
      have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        simpa [gN] using lintegral_gN one_pos 0
      simp only [gN, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul,
        lintegral_unique, hvol, mul_one]
      congr 1
      exact Subsingleton.elim _ _
  | n + 1, a, ha, f, hf => by
      have ha2 : 1 < a ^ 2 := by nlinarith
      set v₂ : ℝ := 1 - 1 / a ^ 2
      have hv₂ : 0 < v₂ := by
        dsimp [v₂]
        rw [sub_pos, div_lt_one (by positivity)]
        exact ha2
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      have hmp : MeasurePreserving e (volume.prod volume) volume :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
      have g_split : ∀ (v : ℝ) (hv : 0 < v) (p : ℝ × (Fin n → ℝ)),
          ENNReal.ofReal (gN v (e p)) =
            ENNReal.ofReal (gaussianPdf1D v p.1) * ENNReal.ofReal (gN v p.2) := by
        intro v hv p
        have h1 : gN v (e p) = gaussianPdf1D v p.1 * gN v p.2 := by
          unfold gN
          rw [Fin.prod_univ_succ]
          rfl
        rw [h1, ENNReal.ofReal_mul (gaussianPdf1D_nonneg hv _)]
      have e_add : ∀ (p q : ℝ × (Fin n → ℝ)),
          (fun i => e p i / a + e q i) = e (p.1 / a + q.1, fun j => p.2 j / a + q.2 j) := by
        intro p q
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have outer_eq :
          (∫⁻ w : Fin (n + 1) → ℝ, ENNReal.ofReal (gN v₂ w) *
            (∫⁻ z : Fin (n + 1) → ℝ, ENNReal.ofReal (gN 1 z) * f (fun i => z i / a + w i))) =
          ∫⁻ w0 : ℝ, ENNReal.ofReal (gaussianPdf1D v₂ w0) *
            (∫⁻ wt : Fin n → ℝ, ENNReal.ofReal (gN v₂ wt) *
              (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
                (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                  f (e (z0 / a + w0, fun j => zt j / a + wt j))))) := by
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
        rw [lintegral_prod]
        · congr 1; ext w0
          have hm_wt : Measurable (fun wt : Fin n → ℝ => ENNReal.ofReal (gN v₂ wt) *
              ∫⁻ z : Fin (n + 1) → ℝ, ENNReal.ofReal (gN 1 z) * f (fun i => z i / a + e (w0, wt) i)) := by
            refine Measurable.mul (measurable_gN v₂ n).ennreal_ofReal ?_
            let Gw : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun p =>
              ENNReal.ofReal (gN 1 p.2) * f (fun i => p.2 i / a + e (w0, p.1) i)
            have hGw : Measurable Gw := by
              refine Measurable.mul ((measurable_gN 1 (n + 1)).comp measurable_snd).ennreal_ofReal ?_
              refine hf.comp (measurable_pi_lambda _ fun i => Measurable.add
                (f := fun p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => p.2 i / a)
                (g := fun p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => e (w0, p.1) i)
                (by fun_prop)
                ((measurable_pi_apply i).comp (e.measurable.comp (Measurable.prodMk measurable_const measurable_fst))))
            exact hGw.lintegral_prod_right'
          have hrw_w0 : (fun wt : Fin n → ℝ => ENNReal.ofReal (gN v₂ (e (w0, wt))) *
              ∫⁻ z : Fin (n + 1) → ℝ, ENNReal.ofReal (gN 1 z) * f (fun i => z i / a + e (w0, wt) i)) =
              fun wt => ENNReal.ofReal (gaussianPdf1D v₂ w0) * (ENNReal.ofReal (gN v₂ wt) *
                ∫⁻ z : Fin (n + 1) → ℝ, ENNReal.ofReal (gN 1 z) * f (fun i => z i / a + e (w0, wt) i)) := by
            ext wt; rw [g_split v₂ hv₂ (w0, wt), mul_assoc]
          simp_rw [hrw_w0]
          rw [lintegral_const_mul (ENNReal.ofReal (gaussianPdf1D v₂ w0)) hm_wt]
          congr 1; congr 1; ext wt; congr 1
          rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
          rw [lintegral_prod]
          · congr 1; ext z0
            have hm_zt : Measurable (fun zt : Fin n → ℝ => ENNReal.ofReal (gN 1 zt) *
                f (fun i => e (z0, zt) i / a + e (w0, wt) i)) := by
              refine Measurable.mul (measurable_gN 1 n).ennreal_ofReal ?_
              refine hf.comp (measurable_pi_lambda _ fun i => Measurable.add
                (f := fun zt : Fin n → ℝ => e (z0, zt) i / a)
                (g := fun _ : Fin n → ℝ => e (w0, wt) i)
                (((measurable_pi_apply i).comp (e.measurable.comp
                  (Measurable.prodMk measurable_const measurable_id))).div_const a)
                measurable_const)
            have hrw_z0 : (fun zt : Fin n → ℝ => ENNReal.ofReal (gN 1 (e (z0, zt))) *
                f (fun i => e (z0, zt) i / a + e (w0, wt) i)) =
                fun zt => ENNReal.ofReal (gaussianPdf1D 1 z0) * (ENNReal.ofReal (gN 1 zt) *
                  f (fun i => e (z0, zt) i / a + e (w0, wt) i)) := by
              ext zt; rw [g_split 1 one_pos (z0, zt), mul_assoc]
            simp_rw [hrw_z0]
            rw [lintegral_const_mul (ENNReal.ofReal (gaussianPdf1D 1 z0)) hm_zt]
            congr 1; congr 1; ext zt; congr 1; congr 1; exact e_add (z0, zt) (w0, wt)
          · refine Measurable.aemeasurable ?_
            refine Measurable.mul ((measurable_gN 1 (n + 1)).comp e.measurable).ennreal_ofReal ?_
            have hm_arg : Measurable (fun p : ℝ × (Fin n → ℝ) =>
                e (p.1 / a + w0, fun j => p.2 j / a + wt j)) := by
              refine e.measurable.comp (Measurable.prodMk ?_ ?_)
              · exact (measurable_fst.div_const a).add_const w0
              · exact measurable_pi_lambda _ fun j => by fun_prop
            rw [show (fun p : ℝ × (Fin n → ℝ) => f (fun i => e p i / a + e (w0, wt) i)) =
                fun p => f (e (p.1 / a + w0, fun j => p.2 j / a + wt j)) by
                  ext p; rw [e_add p (w0, wt)]]
            exact hf.comp hm_arg
        · refine Measurable.aemeasurable ?_
          refine Measurable.mul ((measurable_gN v₂ (n + 1)).comp e.measurable).ennreal_ofReal ?_
          let G₀ : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun p =>
            ENNReal.ofReal (gN 1 p.2) * f (fun i => p.2 i / a + e p.1 i)
          have hG₀ : Measurable G₀ := by
            refine Measurable.mul ((measurable_gN 1 (n + 1)).comp measurable_snd).ennreal_ofReal ?_
            refine hf.comp (measurable_pi_lambda _ fun i => Measurable.add
              (f := fun p : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → ℝ) => p.2 i / a)
              (g := fun p : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → ℝ) => e p.1 i)
              (by fun_prop)
              ((measurable_pi_apply i).comp (e.measurable.comp measurable_fst)))
          exact hG₀.lintegral_prod_right'
      rw [outer_eq]
      -- Swap `wt` and `z0` inside the `w0` integral
      have swap_wt_z0 : ∀ w0 : ℝ,
          (∫⁻ wt : Fin n → ℝ, ENNReal.ofReal (gN v₂ wt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
              (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j))))) =
          ∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
            (∫⁻ wt : Fin n → ℝ, ENNReal.ofReal (gN v₂ wt) *
              (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j)))) := by
        intro w0
        let F : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun wt z0 =>
          ENNReal.ofReal (gN v₂ wt) *
            (ENNReal.ofReal (gaussianPdf1D 1 z0) *
              (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j))))
        have hF : Measurable (Function.uncurry F) := by
          refine Measurable.mul ((measurable_gN v₂ n).comp measurable_fst).ennreal_ofReal ?_
          refine Measurable.mul ((measurable_gaussianPdf1D 1).comp measurable_snd).ennreal_ofReal ?_
          let G₁ : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
            ENNReal.ofReal (gN 1 p.2) * f (e (p.1.2 / a + w0, fun j => p.2 j / a + p.1.1 j))
          have hG₁ : Measurable G₁ := by
            refine Measurable.mul ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal ?_
            refine hf.comp (e.measurable.comp (Measurable.prodMk ?_ ?_))
            · exact (measurable_snd.comp measurable_fst |>.div_const a).add_const w0
            · exact measurable_pi_lambda _ fun j => by fun_prop
          exact hG₁.lintegral_prod_right'
        have hL : (∫⁻ wt : Fin n → ℝ, ENNReal.ofReal (gN v₂ wt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
              (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j))))) =
            ∫⁻ wt, ∫⁻ z0, F wt z0 := by
          congr 1; ext wt
          have hm1 : Measurable (fun z0 : ℝ => ENNReal.ofReal (gaussianPdf1D 1 z0) *
              ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j))) := by
            refine Measurable.mul (measurable_gaussianPdf1D 1).ennreal_ofReal ?_
            let G₂ : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
              ENNReal.ofReal (gN 1 p.2) * f (e (p.1 / a + w0, fun j => p.2 j / a + wt j))
            have hG₂ : Measurable G₂ := by
              refine Measurable.mul ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal ?_
              refine hf.comp (e.measurable.comp (Measurable.prodMk ?_ ?_))
              · exact (measurable_fst.div_const a).add_const w0
              · exact measurable_pi_lambda _ fun j => by fun_prop
            exact hG₂.lintegral_prod_right'
          exact (lintegral_const_mul (ENNReal.ofReal (gN v₂ wt)) hm1).symm
        have hR : (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
            (∫⁻ wt : Fin n → ℝ, ENNReal.ofReal (gN v₂ wt) *
              (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j))))) =
            ∫⁻ z0, ∫⁻ wt, F wt z0 := by
          congr 1; ext z0
          have hm2 : Measurable (fun wt : Fin n → ℝ => ENNReal.ofReal (gN v₂ wt) *
              ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                f (e (z0 / a + w0, fun j => zt j / a + wt j))) := by
            refine Measurable.mul (measurable_gN v₂ n).ennreal_ofReal ?_
            let G₃ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
              ENNReal.ofReal (gN 1 p.2) * f (e (z0 / a + w0, fun j => p.2 j / a + p.1 j))
            have hG₃ : Measurable G₃ := by
              refine Measurable.mul ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal ?_
              refine hf.comp (e.measurable.comp (Measurable.prodMk measurable_const ?_))
              exact measurable_pi_lambda _ fun j => by fun_prop
            exact hG₃.lintegral_prod_right'
          rw [← lintegral_const_mul (ENNReal.ofReal (gaussianPdf1D 1 z0)) hm2]
          congr 1; ext wt; dsimp [F]; ring
        rw [hL, hR, lintegral_lintegral_swap hF.aemeasurable]
      simp_rw [swap_wt_z0]
      -- Apply IH to each fixed `(w0, z0)`
      have ih_pt : ∀ (w0 z0 : ℝ),
          (∫⁻ wt : Fin n → ℝ, ENNReal.ofReal (gN v₂ wt) *
            (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
              f (e (z0 / a + w0, fun j => zt j / a + wt j)))) =
          ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) * f (e (z0 / a + w0, zt)) := by
        intro w0 z0
        exact lintegral_gN_conv n ha (fun zt => f (e (z0 / a + w0, zt)))
          (hf.comp (e.measurable.comp (Measurable.prodMk measurable_const measurable_id)))
      simp_rw [ih_pt]
      -- Pull `zt` out past `z0`, then swap `w0` and `zt`
      have inner_swap : ∀ w0 : ℝ,
          (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
            (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) * f (e (z0 / a + w0, zt)))) =
          ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt))) := by
        intro w0
        let H : ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun z0 zt =>
          ENNReal.ofReal (gaussianPdf1D 1 z0) *
            (ENNReal.ofReal (gN 1 zt) * f (e (z0 / a + w0, zt)))
        have hH : Measurable (Function.uncurry H) := by
          refine Measurable.mul ((measurable_gaussianPdf1D 1).comp measurable_fst).ennreal_ofReal ?_
          refine Measurable.mul ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal ?_
          exact hf.comp (e.measurable.comp (Measurable.prodMk
            ((measurable_fst.div_const a).add_const w0) measurable_snd))
        have h1 : (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) *
            (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) * f (e (z0 / a + w0, zt)))) =
            ∫⁻ z0, ∫⁻ zt, H z0 zt := by
          congr 1; ext z0
          exact (lintegral_const_mul (ENNReal.ofReal (gaussianPdf1D 1 z0))
            (f := fun zt : Fin n → ℝ => ENNReal.ofReal (gN 1 zt) * f (e (z0 / a + w0, zt)))
            (Measurable.mul (measurable_gN 1 n).ennreal_ofReal
              (hf.comp (e.measurable.comp (Measurable.prodMk measurable_const measurable_id))))).symm
        have h2 : (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt)))) =
            ∫⁻ zt, ∫⁻ z0, H z0 zt := by
          congr 1; ext zt
          rw [← lintegral_const_mul (ENNReal.ofReal (gN 1 zt))
            (f := fun z0 : ℝ => ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt)))
            (Measurable.mul (measurable_gaussianPdf1D 1).ennreal_ofReal
              (hf.comp (e.measurable.comp (Measurable.prodMk
                ((measurable_id.div_const a).add_const w0) measurable_const))))]
          congr 1; ext z0; dsimp [H]; ring
        rw [h1, h2, lintegral_lintegral_swap hH.aemeasurable]
      simp_rw [inner_swap]
      -- Swap `w0` and `zt`
      let K : ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun w0 zt =>
        ENNReal.ofReal (gaussianPdf1D v₂ w0) *
          (ENNReal.ofReal (gN 1 zt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt))))
      have hK : Measurable (Function.uncurry K) := by
        refine Measurable.mul ((measurable_gaussianPdf1D v₂).comp measurable_fst).ennreal_ofReal ?_
        refine Measurable.mul ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal ?_
        let G₄ : (ℝ × (Fin n → ℝ)) × ℝ → ℝ≥0∞ := fun p =>
          ENNReal.ofReal (gaussianPdf1D 1 p.2) * f (e (p.2 / a + p.1.1, p.1.2))
        have hG₄ : Measurable G₄ := by
          refine Measurable.mul ((measurable_gaussianPdf1D 1).comp measurable_snd).ennreal_ofReal ?_
          exact hf.comp (e.measurable.comp (Measurable.prodMk
            ((measurable_snd.div_const a).add (measurable_fst.comp measurable_fst))
            (measurable_snd.comp measurable_fst)))
        exact hG₄.lintegral_prod_right'
      have hL2 : (∫⁻ w0 : ℝ, ENNReal.ofReal (gaussianPdf1D v₂ w0) *
          (∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt))))) =
          ∫⁻ w0, ∫⁻ zt, K w0 zt := by
        congr 1; ext w0
        have hm3 : Measurable (fun zt : Fin n → ℝ => ENNReal.ofReal (gN 1 zt) *
            ∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt))) := by
          refine Measurable.mul (measurable_gN 1 n).ennreal_ofReal ?_
          let G₅ : (Fin n → ℝ) × ℝ → ℝ≥0∞ := fun p =>
            ENNReal.ofReal (gaussianPdf1D 1 p.2) * f (e (p.2 / a + w0, p.1))
          have hG₅ : Measurable G₅ := by
            refine Measurable.mul ((measurable_gaussianPdf1D 1).comp measurable_snd).ennreal_ofReal ?_
            exact hf.comp (e.measurable.comp (Measurable.prodMk
              ((measurable_snd.div_const a).add_const w0) measurable_fst))
          exact hG₅.lintegral_prod_right'
        exact (lintegral_const_mul (ENNReal.ofReal (gaussianPdf1D v₂ w0)) hm3).symm
      rw [hL2, lintegral_lintegral_swap hK.aemeasurable]
      have hmid : (∫⁻ zt : Fin n → ℝ, ∫⁻ w0 : ℝ, K w0 zt) =
          ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0, zt))) := by
        congr 1; ext zt
        have hrhs : (∫⁻ w0 : ℝ, K w0 zt) =
            ENNReal.ofReal (gN 1 zt) *
              (∫⁻ w0 : ℝ, ENNReal.ofReal (gaussianPdf1D v₂ w0) *
                (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt)))) := by
          have hm4 : Measurable (fun w0 : ℝ => ENNReal.ofReal (gaussianPdf1D v₂ w0) *
              ∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0 / a + w0, zt))) := by
            refine Measurable.mul (measurable_gaussianPdf1D v₂).ennreal_ofReal ?_
            let G₆ : ℝ × ℝ → ℝ≥0∞ := fun p =>
              ENNReal.ofReal (gaussianPdf1D 1 p.2) * f (e (p.2 / a + p.1, zt))
            have hG₆ : Measurable G₆ := by
              refine Measurable.mul ((measurable_gaussianPdf1D 1).comp measurable_snd).ennreal_ofReal ?_
              exact hf.comp (e.measurable.comp (Measurable.prodMk
                ((measurable_snd.div_const a).add measurable_fst) measurable_const))
            exact hG₆.lintegral_prod_right'
          rw [← lintegral_const_mul (ENNReal.ofReal (gN 1 zt)) hm4]
          congr 1; ext w0; dsimp [K]; ring
        rw [hrhs, lintegral_conv_1d ha (f := fun z0 => f (e (z0, zt)))
          (hf.comp (e.measurable.comp (Measurable.prodMk measurable_id measurable_const)))]
      rw [hmid]
      have hrhs_fin : (∫⁻ z : Fin (n + 1) → ℝ, ENNReal.ofReal (gN 1 z) * f z) =
          ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
            (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0, zt))) := by
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding, lintegral_prod]
        · let M : ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun z0 zt =>
            ENNReal.ofReal (gaussianPdf1D 1 z0) * (ENNReal.ofReal (gN 1 zt) * f (e (z0, zt)))
          have hM : Measurable (Function.uncurry M) :=
            Measurable.mul ((measurable_gaussianPdf1D 1).comp measurable_fst).ennreal_ofReal
              (Measurable.mul ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal
                (hf.comp e.measurable))
          calc
            (∫⁻ z0 : ℝ, ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 (e (z0, zt))) * f (e (z0, zt)))
                = ∫⁻ z0 : ℝ, ∫⁻ zt : Fin n → ℝ, M z0 zt := by
                  congr 1; ext z0; congr 1; ext zt
                  rw [g_split 1 one_pos (z0, zt), mul_assoc]
            _ = ∫⁻ zt : Fin n → ℝ, ∫⁻ z0 : ℝ, M z0 zt :=
                  lintegral_lintegral_swap hM.aemeasurable
            _ = ∫⁻ zt : Fin n → ℝ, ENNReal.ofReal (gN 1 zt) *
                  (∫⁻ z0 : ℝ, ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0, zt))) := by
                  congr 1; ext zt
                  rw [← lintegral_const_mul (ENNReal.ofReal (gN 1 zt))
                    (f := fun z0 : ℝ => ENNReal.ofReal (gaussianPdf1D 1 z0) * f (e (z0, zt)))
                    (Measurable.mul (measurable_gaussianPdf1D 1).ennreal_ofReal
                      (hf.comp (e.measurable.comp (Measurable.prodMk measurable_id measurable_const))))]
                  congr 1; ext z0; dsimp [M]; ring
        · exact (Measurable.mul ((measurable_gN 1 (n + 1)).comp e.measurable).ennreal_ofReal
            (hf.comp e.measurable)).aemeasurable
      exact hrhs_fin.symm

/-! ## Core single-user AWGN converse via Donsker–Varadhan -/

private lemma donsker_varadhan_pt {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    a - t * b + a * Real.log t ≤ a * Real.log (a / b) := by
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < t * b / a)
  rw [show t * b / a = t / (a / b) by field_simp, Real.log_div ht.ne' (by positivity)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hba : a * (t * b / a - 1) = t * b - a := by field_simp
  linarith

private lemma log_div_gaussianPdf1D {P : ℝ} (hP : 0 < P) (u d : ℝ) :
    Real.log (gaussianPdf1D 1 (u - d) / gaussianPdf1D (1 + P) u) =
      Real.log (1 + P) / 2 + u ^ 2 / (2 * (1 + P)) - (u - d) ^ 2 / 2 := by
  have h1 : (0 : ℝ) < 1 + P := by linarith
  have hpos1 : 0 < gaussianPdf1D 1 (u - d) := gaussianPdf1D_pos one_pos _
  have hpos2 : 0 < gaussianPdf1D (1 + P) u := gaussianPdf1D_pos h1 _
  have hratio : gaussianPdf1D 1 (u - d) / gaussianPdf1D (1 + P) u =
      Real.sqrt (1 + P) * Real.exp (u ^ 2 / (2 * (1 + P)) - (u - d) ^ 2 / 2) := by
    unfold gaussianPdf1D
    have hsq : Real.sqrt (2 * Real.pi * (1 + P)) = Real.sqrt (2 * Real.pi * 1) * Real.sqrt (1 + P) := by
      rw [mul_one, Real.sqrt_mul (by positivity)]
    have hs1 : Real.sqrt (2 * Real.pi * 1) ≠ 0 := by positivity
    have hsp : Real.sqrt (1 + P) ≠ 0 := by positivity
    rw [hsq, Real.exp_sub]
    field_simp
    simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hratio, Real.log_mul (by positivity) (by positivity), Real.log_sqrt h1.le, Real.log_exp]
  ring

private lemma log_div_gN {n : ℕ} {P : ℝ} (hP : 0 < P) (c y : Fin n → ℝ) :
    Real.log (gN 1 (fun i => y i - c i) / gN (1 + P) y) =
      (n : ℝ) * (Real.log (1 + P) / 2) +
        (1 / (2 * (1 + P))) * (∑ i : Fin n, (y i) ^ 2) -
        (1 / 2) * (∑ i : Fin n, (y i - c i) ^ 2) := by
  have h1 : (0 : ℝ) < 1 + P := by linarith
  unfold gN
  rw [← Finset.prod_div_distrib, Real.log_prod fun i _ =>
    (div_pos (gaussianPdf1D_pos one_pos _) (gaussianPdf1D_pos h1 _)).ne']
  simp_rw [log_div_gaussianPdf1D hP]
  simp only [div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  ring

private lemma integrable_gN_sub {v : ℝ} (hv : 0 < v) {n : ℕ} (c : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => gN v (fun i => y i - c i)) := by
  have hcomp : (fun y : Fin n → ℝ => gN v (fun i => y i - c i)) =
      fun y => gN v (y + (-c)) := by
    ext y; congr 1
  rw [hcomp]
  exact (integrable_gN hv n).comp_add_right (-c)

private lemma integral_gN_sub {v : ℝ} (hv : 0 < v) {n : ℕ} (c : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, gN v (fun i => y i - c i) = 1 := by
  have hcomp : (fun y : Fin n → ℝ => gN v (fun i => y i - c i)) =
      fun y => gN v (y + (-c)) := by
    ext y; congr 1
  rw [hcomp, integral_add_right_eq_self (gN v) (-c), integral_gN hv n]

private lemma integrable_y_sq_mul_gN_sub {n : ℕ} {P : ℝ} (_hP : 0 < P) (c : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ =>
      gN 1 (fun i => y i - c i) * ((n : ℝ) * (Real.log (1 + P) / 2) +
        (1 / (2 * (1 + P))) * (∑ i : Fin n, (y i) ^ 2) -
        (1 / 2) * (∑ i : Fin n, (y i - c i) ^ 2))) := by
  let f : (Fin n → ℝ) → ℝ := fun z =>
    gN 1 z * ((n : ℝ) * (Real.log (1 + P) / 2) +
      (1 / (2 * (1 + P))) * (∑ i : Fin n, (z i + c i) ^ 2) -
      (1 / 2) * (∑ i : Fin n, (z i) ^ 2))
  have hf : Integrable f := by
    have hexp : f = fun z =>
        ((n : ℝ) * (Real.log (1 + P) / 2)) * gN 1 z +
        (1 / (2 * (1 + P))) * (∑ i : Fin n, (z i + c i) ^ 2 * gN 1 z) -
        (1 / 2) * (∑ i : Fin n, (z i) ^ 2 * gN 1 z) := by
      ext z; dsimp [f]
      rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hi3_0 : Integrable (fun z : Fin n → ℝ => ∑ i : Fin n, (z i) ^ 2 * gN 1 z) := by
      simpa using integrable_finsetSum Finset.univ fun i _ =>
        integrable_coord_add_sq_mul_gN (0 : Fin n → ℝ) i
    rw [hexp]
    refine (((integrable_gN one_pos n).const_mul _).add
      ((integrable_finsetSum Finset.univ fun i _ =>
        integrable_coord_add_sq_mul_gN c i).const_mul _)).sub (hi3_0.const_mul _)
  have hcomp : (fun y : Fin n → ℝ =>
      gN 1 (fun i => y i - c i) * ((n : ℝ) * (Real.log (1 + P) / 2) +
        (1 / (2 * (1 + P))) * (∑ i : Fin n, (y i) ^ 2) -
        (1 / 2) * (∑ i : Fin n, (y i - c i) ^ 2))) = fun y => f (y + (-c)) := by
    ext y; dsimp [f]
    have hyc : (fun i => y i - c i) = y + -c := rfl
    rw [hyc]
    congr 1; congr 1; congr 1
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcomp]
  exact hf.comp_add_right (-c)

private lemma integral_kl_gN {n : ℕ} {P : ℝ} (hP : 0 < P) (c : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, gN 1 (fun i => y i - c i) *
      Real.log (gN 1 (fun i => y i - c i) / gN (1 + P) y) =
      (n : ℝ) * (Real.log (1 + P) / 2) +
        ((n : ℝ) + ∑ i : Fin n, (c i) ^ 2) / (2 * (1 + P)) - (n : ℝ) / 2 := by
  simp_rw [log_div_gN hP c]
  let f : (Fin n → ℝ) → ℝ := fun z =>
    ((n : ℝ) * (Real.log (1 + P) / 2)) * gN 1 z +
    (1 / (2 * (1 + P))) * (∑ i : Fin n, (z i + c i) ^ 2 * gN 1 z) -
    (1 / 2) * (∑ i : Fin n, (z i) ^ 2 * gN 1 z)
  have hcomp : (fun y : Fin n → ℝ =>
      gN 1 (fun i => y i - c i) * ((n : ℝ) * (Real.log (1 + P) / 2) +
        (1 / (2 * (1 + P))) * (∑ i : Fin n, (y i) ^ 2) -
        (1 / 2) * (∑ i : Fin n, (y i - c i) ^ 2))) = fun y => f (y + (-c)) := by
    ext y; dsimp [f]
    have hyc : (fun i => y i - c i) = y + -c := rfl
    rw [hyc, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    · simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg]; ring
  rw [hcomp, integral_add_right_eq_self f (-c)]
  dsimp [f]
  have hi1 : Integrable (fun z : Fin n → ℝ => ((n : ℝ) * (Real.log (1 + P) / 2)) * gN 1 z) :=
    (integrable_gN one_pos n).const_mul _
  have hi2 : Integrable (fun z : Fin n → ℝ =>
      (1 / (2 * (1 + P))) * ∑ i : Fin n, (z i + c i) ^ 2 * gN 1 z) :=
    (integrable_finsetSum Finset.univ fun i _ => integrable_coord_add_sq_mul_gN c i).const_mul _
  have hi3_base : Integrable (fun z : Fin n → ℝ => ∑ i : Fin n, (z i) ^ 2 * gN 1 z) := by
    simpa using integrable_finsetSum Finset.univ fun i _ =>
      integrable_coord_add_sq_mul_gN (0 : Fin n → ℝ) i
  have hi3 : Integrable (fun z : Fin n → ℝ => (1 / 2 : ℝ) * ∑ i : Fin n, (z i) ^ 2 * gN 1 z) :=
    hi3_base.const_mul _
  have hi12 : Integrable (fun z : Fin n → ℝ =>
      ((n : ℝ) * (Real.log (1 + P) / 2)) * gN 1 z +
      (1 / (2 * (1 + P))) * ∑ i : Fin n, (z i + c i) ^ 2 * gN 1 z) := hi1.add hi2
  have hsum0 : (∫ z : Fin n → ℝ, ∑ i : Fin n, (z i) ^ 2 * gN 1 z) = (n : ℝ) := by
    have h0 := integral_finsetSum Finset.univ fun i _ =>
      integrable_coord_add_sq_mul_gN (0 : Fin n → ℝ) i
    simp_rw [integral_coord_add_sq_mul_gN] at h0
    simpa using h0
  rw [integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_gN one_pos n,
    integral_finsetSum Finset.univ fun i _ => integrable_coord_add_sq_mul_gN c i,
    hsum0]
  simp_rw [integral_coord_add_sq_mul_gN]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

private lemma awgn_converse {n M : ℕ} (_hn : 0 < n) (hM : 0 < M)
    {P ε : ℝ} (hP : 0 < P) (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (c : Fin M → Fin n → ℝ)
    (hpow : (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin n, (c m i) ^ 2 ≤ (n : ℝ) * P)
    (dec : (Fin n → ℝ) → Fin M) (hdec : Measurable dec)
    (herr : (1 / (M : ℝ)) * ∑ m : Fin M,
      (∫⁻ z : Fin n → ℝ, if dec (fun i => c m i + z i) ≠ m then ENNReal.ofReal (gN 1 z) else 0).toReal ≤ ε) :
    (1 - ε) * Real.log M ≤ (n : ℝ) * (Real.log (1 + P) / 2) + 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h1P : (0 : ℝ) < 1 + P := by linarith
  let q : (Fin n → ℝ) → ℝ := gN (1 + P)
  let p : Fin M → (Fin n → ℝ) → ℝ := fun m y => gN 1 (fun i => y i - c m i)
  let α : Fin M → ℝ := fun m => ∫ y : Fin n → ℝ, if dec y = m then p m y else 0
  let β : Fin M → ℝ := fun m => ∫ y : Fin n → ℝ, if dec y = m then q y else 0
  let err : Fin M → ℝ := fun m =>
    (∫⁻ z : Fin n → ℝ, if dec (fun i => c m i + z i) ≠ m then ENNReal.ofReal (gN 1 z) else 0).toReal
  have hp_meas : ∀ m, Measurable (p m) := fun m =>
    (measurable_gN 1 n).comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub_const _)
  have hq_meas : Measurable q := measurable_gN (1 + P) n
  have hdec_eq : ∀ m, MeasurableSet {y : Fin n → ℝ | dec y = m} := fun m =>
    hdec (MeasurableSet.singleton m)
  have hβ_int : ∀ m, Integrable (fun y : Fin n → ℝ => if dec y = m then q y else 0) := fun m =>
    ((integrable_gN h1P n).indicator (hdec_eq m)).congr
      (ae_of_all _ fun y => by dsimp [q]; by_cases h : dec y = m <;> simp [h])
  have hα_int : ∀ m, Integrable (fun y : Fin n → ℝ => if dec y = m then p m y else 0) := fun m =>
    ((integrable_gN_sub one_pos (c m)).indicator (hdec_eq m)).congr
      (ae_of_all _ fun y => by dsimp [p]; by_cases h : dec y = m <;> simp [h])
  have hα_nonneg : ∀ m, 0 ≤ α m := fun m =>
    integral_nonneg fun y => by split_ifs <;> [exact gN_nonneg one_pos _; exact le_rfl]
  have hβ_nonneg : ∀ m, 0 ≤ β m := fun m =>
    integral_nonneg fun y => by split_ifs <;> [exact gN_nonneg h1P _; exact le_rfl]
  have hdv_int : ∀ m,
      α m * Real.log M - (M : ℝ) * β m ≤
        (n : ℝ) * (Real.log (1 + P) / 2) +
          ((n : ℝ) + ∑ i : Fin n, (c m i) ^ 2) / (2 * (1 + P)) - (n : ℝ) / 2 := by
    intro m
    let lhs : (Fin n → ℝ) → ℝ := fun y =>
      (p m y - q y) + if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0
    have hlhs_le : ∀ y, lhs y ≤ p m y * Real.log (p m y / q y) := by
      intro y
      have hp_pos : 0 < p m y := gN_pos one_pos _
      have hq_pos : 0 < q y := gN_pos h1P _
      dsimp [lhs]
      by_cases hy : dec y = m
      · rw [if_pos hy]
        have hdv := donsker_varadhan_pt hp_pos hq_pos hMpos
        linarith
      · rw [if_neg hy, add_zero]
        have hdv := donsker_varadhan_pt hp_pos hq_pos one_pos
        rw [Real.log_one, mul_zero, add_zero, one_mul] at hdv
        exact hdv
    have hlhs_int : Integrable lhs := by
      have h1 : Integrable (fun y => p m y - q y) :=
        (integrable_gN_sub one_pos (c m)).sub (integrable_gN h1P n)
      have h2 : Integrable (fun y =>
          if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0) := by
        have heq : (fun y => if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0) =
            fun y => (Real.log M) * (if dec y = m then p m y else 0) -
              ((M : ℝ) - 1) * (if dec y = m then q y else 0) := by
          ext y; split_ifs <;> ring
        rw [heq]
        exact ((hα_int m).const_mul _).sub ((hβ_int m).const_mul _)
      exact h1.add h2
    have hrhs_int : Integrable (fun y => p m y * Real.log (p m y / q y)) := by
      dsimp only [p, q]
      simp_rw [log_div_gN hP (c m)]
      exact integrable_y_sq_mul_gN_sub hP (c m)
    have hmono := integral_mono hlhs_int hrhs_int hlhs_le
    have hlhs_val : ∫ y, lhs y = α m * Real.log M - ((M : ℝ) - 1) * β m := by
      have h1 : ∫ y, p m y - q y = 0 := by
        rw [integral_sub (integrable_gN_sub one_pos (c m)) (integrable_gN h1P n),
          integral_gN_sub one_pos (c m), integral_gN h1P n, sub_self]
      have h2_int : Integrable (fun y =>
          if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0) := by
        have heq : (fun y => if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0) =
            fun y => (Real.log M) * (if dec y = m then p m y else 0) -
              ((M : ℝ) - 1) * (if dec y = m then q y else 0) := by
          ext y; split_ifs <;> ring
        rw [heq]
        exact ((hα_int m).const_mul _).sub ((hβ_int m).const_mul _)
      have h2 : (∫ y, if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0) =
          α m * Real.log M - ((M : ℝ) - 1) * β m := by
        have heq : (fun y => if dec y = m then p m y * Real.log M - ((M : ℝ) - 1) * q y else 0) =
            fun y => (Real.log M) * (if dec y = m then p m y else 0) -
              ((M : ℝ) - 1) * (if dec y = m then q y else 0) := by
          ext y; split_ifs <;> ring
        rw [heq, integral_sub ((hα_int m).const_mul _) ((hβ_int m).const_mul _),
          integral_const_mul, integral_const_mul]
        dsimp [α, β]
        ring
      have h1_int : Integrable (fun y => p m y - q y) :=
        (integrable_gN_sub one_pos (c m)).sub (integrable_gN h1P n)
      dsimp [lhs]
      rw [integral_add h1_int h2_int, h1, zero_add, h2]
    rw [hlhs_val, integral_kl_gN hP (c m)] at hmono
    have hβ_le : α m * Real.log M - (M : ℝ) * β m ≤ α m * Real.log M - ((M : ℝ) - 1) * β m := by
      linarith [hβ_nonneg m]
    exact hβ_le.trans hmono
  have hsum_β : ∑ m : Fin M, β m = 1 := by
    dsimp [β]
    rw [← integral_finsetSum Finset.univ fun m _ => hβ_int m]
    have hsum_fn : (fun y : Fin n → ℝ => ∑ m : Fin M, if dec y = m then q y else 0) = q := by
      ext y
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum_fn]
    exact integral_gN h1P n
  have hα_add_err : ∀ m, α m + err m = 1 := by
    intro m
    have herr_eq : err m = ∫ z : Fin n → ℝ, if dec (fun i => c m i + z i) ≠ m then gN 1 z else 0 := by
      dsimp [err]
      let g : (Fin n → ℝ) → ℝ := fun z => if dec (fun i => c m i + z i) ≠ m then gN 1 z else 0
      have hg_int : Integrable g := by
        have hs : MeasurableSet {z : Fin n → ℝ | dec (fun i => c m i + z i) ≠ m} :=
          (hdec.comp (measurable_pi_lambda _ fun i =>
            measurable_const.add (measurable_pi_apply i))) (MeasurableSet.singleton m).compl
        exact ((integrable_gN one_pos n).indicator hs).congr
          (ae_of_all _ fun z => by by_cases h : dec (fun i => c m i + z i) = m <;> simp [g, h])
      have h_enn : (fun z : Fin n → ℝ =>
          if dec (fun i => c m i + z i) ≠ m then ENNReal.ofReal (gN 1 z) else 0) =
          fun z => ENNReal.ofReal (g z) := by
        ext z; dsimp [g]; split_ifs <;> simp
      rw [h_enn]
      exact (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun z => by by_cases h : dec (fun i => c m i + z i) = m <;> simp [g, h, gN_nonneg one_pos])
        hg_int.aestronglyMeasurable).symm
    have hα_shift : α m = ∫ z : Fin n → ℝ, if dec (fun i => c m i + z i) = m then gN 1 z else 0 := by
      dsimp [α, p]
      have heq : (fun y : Fin n → ℝ => if dec y = m then gN 1 (fun i => y i - c m i) else 0) =
          fun y => (fun z : Fin n → ℝ =>
            if dec (fun i => c m i + z i) = m then gN 1 z else 0) (y + (-c m)) := by
        ext y
        have hsum : (fun i => c m i + (y + -c m) i) = y := by
          ext i; dsimp; ring
        have hdiff : (fun i => y i - c m i) = y + -c m := by
          ext i; simp [sub_eq_add_neg]
        dsimp only
        rw [hsum, hdiff]
      rw [heq, integral_add_right_eq_self (fun z : Fin n → ℝ =>
        if dec (fun i => c m i + z i) = m then gN 1 z else 0) (-c m)]
    have hs1 : MeasurableSet {z : Fin n → ℝ | dec (fun i => c m i + z i) = m} :=
      (hdec.comp (measurable_pi_lambda _ fun i =>
        measurable_const.add (measurable_pi_apply i))) (MeasurableSet.singleton m)
    have hs2 : MeasurableSet {z : Fin n → ℝ | dec (fun i => c m i + z i) ≠ m} := hs1.compl
    have hint1 : Integrable (fun z : Fin n → ℝ => if dec (fun i => c m i + z i) = m then gN 1 z else 0) :=
      ((integrable_gN one_pos n).indicator hs1).congr
        (ae_of_all _ fun z => by by_cases h : dec (fun i => c m i + z i) = m <;> simp [h])
    have hint2 : Integrable (fun z : Fin n → ℝ => if dec (fun i => c m i + z i) ≠ m then gN 1 z else 0) :=
      ((integrable_gN one_pos n).indicator hs2).congr
        (ae_of_all _ fun z => by by_cases h : dec (fun i => c m i + z i) = m <;> simp [h])
    rw [hα_shift, herr_eq, ← integral_add hint1 hint2]
    have hadd_fn : (fun z : Fin n → ℝ =>
        (if dec (fun i => c m i + z i) = m then gN 1 z else 0) +
          if dec (fun i => c m i + z i) ≠ m then gN 1 z else 0) = gN 1 := by
      ext z; by_cases h : dec (fun i => c m i + z i) = m <;> simp [h]
    rw [hadd_fn]
    exact integral_gN one_pos n
  have hsum_bound := Finset.sum_le_sum fun (m : Fin M) (_ : m ∈ Finset.univ) => hdv_int m
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hsum_bound
  have havg_bound := mul_le_mul_of_nonneg_left hsum_bound (by positivity : (0 : ℝ) ≤ 1 / M)
  have h1 : (1 / (M : ℝ)) * ((∑ m : Fin M, α m) * Real.log M - (M : ℝ) * ∑ m : Fin M, β m) =
      ((1 / (M : ℝ)) * ∑ m : Fin M, α m) * Real.log M - 1 := by
    rw [hsum_β]
    field_simp
  have h2 : (1 / (M : ℝ)) * ((M : ℝ) * (n : ℝ) * (Real.log (1 + P) / 2) +
      ((M : ℝ) * (n : ℝ) + ∑ m : Fin M, ∑ i : Fin n, (c m i) ^ 2) / (2 * (1 + P)) -
      (M : ℝ) * ((n : ℝ) / 2)) =
      (n : ℝ) * (Real.log (1 + P) / 2) +
        ((n : ℝ) + (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin n, (c m i) ^ 2) / (2 * (1 + P)) -
        (n : ℝ) / 2 := by
    field_simp
  rw [h1, h2] at havg_bound
  have hpow_step : ((n : ℝ) + (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin n, (c m i) ^ 2) / (2 * (1 + P)) -
      (n : ℝ) / 2 ≤ 0 := by
    have hpow2 : ((n : ℝ) + (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin n, (c m i) ^ 2) / (2 * (1 + P)) ≤
        ((n : ℝ) + (n : ℝ) * P) / (2 * (1 + P)) := by gcongr
    have heq : ((n : ℝ) + (n : ℝ) * P) / (2 * (1 + P)) - (n : ℝ) / 2 = 0 := by field_simp; ring
    linarith
  have havg_α : 1 - ε ≤ (1 / (M : ℝ)) * ∑ m : Fin M, α m := by
    have hsum_α_err : ∑ m : Fin M, α m + ∑ m : Fin M, err m = M := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hα_add_err]
      simp
    have havg_sum : (1 / (M : ℝ)) * ∑ m : Fin M, α m + (1 / (M : ℝ)) * ∑ m : Fin M, err m = 1 := by
      rw [← mul_add, hsum_α_err]
      field_simp
    dsimp [err] at havg_sum
    linarith
  have hmul_α := mul_le_mul_of_nonneg_right havg_α hlogM_nonneg
  linarith

/-! ## Marginalization and pair reductions -/

private lemma lintegral_errProb_eq_one_mul {n M₁ M₂ : ℕ}
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (a b : ℝ) :
    (∫⁻ z₁ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
      then ENNReal.ofReal (gN 1 z₁) else 0) ≤
    ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
         dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
      then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0 := by
  have hrhs : ∀ z₁ : Fin n → ℝ,
      (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
        then ENNReal.ofReal (gN 1 z₁) else 0) ≤
      ∫⁻ z₂ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0 := by
    intro z₁
    by_cases h1 : dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
    · rw [if_pos h1]; simp_rw [if_pos (Or.inl h1)]
      simp_rw [ENNReal.ofReal_mul (gN_nonneg one_pos z₁)]
      rw [lintegral_const_mul _ (measurable_gN 1 n).ennreal_ofReal, lintegral_gN one_pos n, mul_one]
    · simp only [h1, ↓reduceIte, zero_le]
  exact lintegral_mono hrhs

private lemma err₁_le_errProb {n M₁ M₂ : ℕ}
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (_hdec₁ : Measurable dec₁) (_hdec₂ : Measurable dec₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (a b : ℝ) :
    (∫⁻ z₁ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
      then ENNReal.ofReal (gN 1 z₁) else 0).toReal ≤
    (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
         dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
      then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal := by
  have hle := lintegral_errProb_eq_one_mul enc₁ enc₂ dec₁ dec₂ m₁ m₂ a b
  have htop : (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
         dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
      then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) ≠ ⊤ := by
    have hbd : (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) ≤ 1 := by
      calc
        _ ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) := by
              refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
              split_ifs <;> simp
        _ = 1 := by
              have hl : ∀ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) =
                  ENNReal.ofReal (gN 1 z₁) := fun z₁ => by
                simp_rw [ENNReal.ofReal_mul (gN_nonneg one_pos z₁)]
                rw [lintegral_const_mul _ (measurable_gN 1 n).ennreal_ofReal,
                  lintegral_gN one_pos n, mul_one]
              simp_rw [hl]
              exact lintegral_gN one_pos n
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hbd
  exact ENNReal.toReal_mono htop hle

private lemma errProb_swap {n M₁ M₂ : ℕ}
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (hdec₁ : Measurable dec₁) (hdec₂ : Measurable dec₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (a b : ℝ) :
    (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
         dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
      then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) =
    ∫⁻ z₂ : Fin n → ℝ, ∫⁻ z₁ : Fin n → ℝ,
      if dec₂ (fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₂ i) ≠ m₂ ∨
         dec₁ (fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₁ i) ≠ m₁
      then ENNReal.ofReal (gN 1 z₂ * gN 1 z₁) else 0 := by
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun z₁ z₂ =>
    if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
       dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
    then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0
  have hF : Measurable (Function.uncurry F) := by
    have hs1 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
        dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.1 i) ≠ m₁} :=
      (hdec₁.comp (measurable_pi_lambda _ fun i =>
        measurable_const.add ((measurable_pi_apply i).comp measurable_fst)))
        (MeasurableSet.singleton m₁).compl
    have hs2 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
        dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + p.2 i) ≠ m₂} :=
      (hdec₂.comp (measurable_pi_lambda _ fun i =>
        measurable_const.add ((measurable_pi_apply i).comp measurable_snd)))
        (MeasurableSet.singleton m₂).compl
    have hg : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (gN 1 p.1 * gN 1 p.2)) :=
      (((measurable_gN 1 n).comp measurable_fst).mul
        ((measurable_gN 1 n).comp measurable_snd)).ennreal_ofReal
    exact Measurable.ite (hs1.union hs2) hg measurable_const
  rw [lintegral_lintegral_swap hF.aemeasurable]
  congr 1; ext z₂; congr 1; ext z₁
  dsimp [F]
  have h1 : (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) =
      fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₁ i := by ext i; ring
  have h2 : (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) =
      fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₂ i := by ext i; ring
  simp only [h1, h2, or_comm, mul_comm (gN 1 z₁) (gN 1 z₂)]

private lemma avg_le_of_double_avg {M₁ M₂ : ℕ} (_hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (f : Fin M₁ → Fin M₂ → ℝ) {B : ℝ}
    (h : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, f m₁ m₂ ≤ B) :
    ∃ m₂ : Fin M₂, (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, f m₁ m₂ ≤ B := by
  by_contra! hgt
  have hsum : ∑ m₂ : Fin M₂, B < ∑ m₂ : Fin M₂, (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, f m₁ m₂ :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM₂⟩, Finset.mem_univ _⟩ fun m₂ _ => hgt m₂
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_comm] at hsum
  have hM₂pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr hM₂
  have havg := mul_lt_mul_of_pos_left hsum (by positivity : (0 : ℝ) < 1 / M₂)
  have hL : (1 / (M₂ : ℝ)) * ((M₂ : ℝ) * B) = B := by field_simp
  have hR : (1 / (M₂ : ℝ)) * ((1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, f m₁ m₂) =
      (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, f m₁ m₂ := by
    push_cast; ring
  rw [hL, hR] at havg
  linarith

private lemma single_user_bound {n M₁ M₂ : ℕ} (hn : 0 < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {P₁ ε a b : ℝ} (hP₁ : 0 < P₁) (hε0 : 0 < ε) (hε1 : ε < 1)
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (hdec₁ : Measurable dec₁) (hdec₂ : Measurable dec₂)
    (hpow₁ : ∀ m₁, (∑ i : Fin n, (enc₁ m₁ i) ^ 2) ≤ (n : ℝ) * P₁)
    (herr : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal ≤ ε / 2) :
    (1 - ε) * Real.log M₁ ≤ (n : ℝ) * (Real.log (1 + P₁) / 2) + 1 := by
  let f : Fin M₁ → Fin M₂ → ℝ := fun m₁ m₂ =>
    (∫⁻ z₁ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
      then ENNReal.ofReal (gN 1 z₁) else 0).toReal
  have hf_le : ∀ m₁ m₂, f m₁ m₂ ≤
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal :=
    fun m₁ m₂ => err₁_le_errProb enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ m₁ m₂ a b
  have hsum_le : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, f m₁ m₂ ≤ ε / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
      Finset.sum_le_sum fun m₂ _ => hf_le m₁ m₂) (by positivity)) herr
  obtain ⟨m₂₀, hm₂₀⟩ := avg_le_of_double_avg hM₁ hM₂ f hsum_le
  let dec' : (Fin n → ℝ) → Fin M₁ := fun y => dec₁ (fun i => y i + a * enc₂ m₂₀ i)
  have hdec' : Measurable dec' :=
    hdec₁.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _)
  have hpow' : (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i) ^ 2 ≤ (n : ℝ) * P₁ := by
    have hs := Finset.sum_le_sum fun (m₁ : Fin M₁) (_ : m₁ ∈ Finset.univ) => hpow₁ m₁
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hM₁pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr hM₁
    have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / M₁)
    rwa [show (1 / (M₁ : ℝ)) * ((M₁ : ℝ) * ((n : ℝ) * P₁)) = (n : ℝ) * P₁ by field_simp] at hmul
  have herr' : (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁,
      (∫⁻ z : Fin n → ℝ,
        if dec' (fun i => enc₁ m₁ i + z i) ≠ m₁ then ENNReal.ofReal (gN 1 z) else 0).toReal ≤ ε := by
    have heq : (fun m₁ => (∫⁻ z : Fin n → ℝ,
        if dec' (fun i => enc₁ m₁ i + z i) ≠ m₁ then ENNReal.ofReal (gN 1 z) else 0).toReal) =
        fun m₁ => f m₁ m₂₀ := by
      ext m₁; dsimp [dec', f]
      have harg : (fun z : Fin n → ℝ =>
          if dec₁ (fun i => (enc₁ m₁ i + z i) + a * enc₂ m₂₀ i) ≠ m₁
          then ENNReal.ofReal (gN 1 z) else 0) =
          fun z =>
          if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂₀ i + z i) ≠ m₁
          then ENNReal.ofReal (gN 1 z) else 0 := by
        ext z; congr 1
        have he : (fun i => (enc₁ m₁ i + z i) + a * enc₂ m₂₀ i) =
            fun i => enc₁ m₁ i + a * enc₂ m₂₀ i + z i := by ext i; ring
        rw [he]
      rw [harg]
    rw [heq]
    linarith
  exact awgn_converse hn hM₁ hP₁ hε0.le hε1.le enc₁ hpow' dec' hdec' herr'

private lemma centered_power_bound {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {P₁ P₂ : ℝ} (a : ℝ)
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (hpow₁ : ∀ m₁, (∑ i : Fin n, (enc₁ m₁ i) ^ 2) ≤ (n : ℝ) * P₁)
    (hpow₂ : ∀ m₂, (∑ i : Fin n, (enc₂ m₂ i) ^ 2) ≤ (n : ℝ) * P₂) :
    let μ₁ := fun i => (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, enc₁ m₁ i
    let μ₂ := fun i => (1 / (M₂ : ℝ)) * ∑ m₂ : Fin M₂, enc₂ m₂ i
    let c : Fin (M₁ * M₂) → Fin n → ℝ := fun k i =>
      let p := finProdFinEquiv.symm k
      (enc₁ p.1 i - μ₁ i) + a * (enc₂ p.2 i - μ₂ i)
    (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ k : Fin (M₁ * M₂), ∑ i : Fin n, (c k i) ^ 2 ≤
      (n : ℝ) * (P₁ + a ^ 2 * P₂) := by
  intro μ₁ μ₂ c
  have hM₁pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr hM₁
  have hM₂pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr hM₂
  have hz₁ : ∀ i, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ₁]; field_simp; ring
  have hsq₁ : ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2 ≤ (M₁ : ℝ) * ((n : ℝ) * P₁) := by
    have hpt : ∀ i, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 ≤ ∑ m₁ : Fin M₁, (enc₁ m₁ i) ^ 2 := by
      intro i
      have hexp : ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 =
          (∑ m₁ : Fin M₁, (enc₁ m₁ i) ^ 2) - (M₁ : ℝ) * (μ₁ i) ^ 2 := by
        have h1 : ∀ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 =
            (enc₁ m₁ i) ^ 2 - (2 * μ₁ i) * enc₁ m₁ i + (μ₁ i) ^ 2 := fun m₁ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [μ₁]; field_simp; ring
      nlinarith [sq_nonneg (μ₁ i)]
    calc
      ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2
          = ∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i) ^ 2 :=
            Finset.sum_le_sum fun i _ => hpt i
      _ = ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _m₁ : Fin M₁, (n : ℝ) * P₁ := Finset.sum_le_sum fun m₁ _ => hpow₁ m₁
      _ = (M₁ : ℝ) * ((n : ℝ) * P₁) := by simp
  have hsq₂ : ∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i - μ₂ i) ^ 2 ≤ (M₂ : ℝ) * ((n : ℝ) * P₂) := by
    have hpt : ∀ i, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 ≤ ∑ m₂ : Fin M₂, (enc₂ m₂ i) ^ 2 := by
      intro i
      have hexp : ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 =
          (∑ m₂ : Fin M₂, (enc₂ m₂ i) ^ 2) - (M₂ : ℝ) * (μ₂ i) ^ 2 := by
        have h1 : ∀ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 =
            (enc₂ m₂ i) ^ 2 - (2 * μ₂ i) * enc₂ m₂ i + (μ₂ i) ^ 2 := fun m₂ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [μ₂]; field_simp; ring
      nlinarith [sq_nonneg (μ₂ i)]
    calc
      ∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i - μ₂ i) ^ 2
          = ∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i) ^ 2 :=
            Finset.sum_le_sum fun i _ => hpt i
      _ = ∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _m₂ : Fin M₂, (n : ℝ) * P₂ := Finset.sum_le_sum fun m₂ _ => hpow₂ m₂
      _ = (M₂ : ℝ) * ((n : ℝ) * P₂) := by simp
  have hsum_k : ∑ k : Fin (M₁ * M₂), ∑ i : Fin n, (c k i) ^ 2 =
      (M₂ : ℝ) * (∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2) +
        a ^ 2 * (M₁ : ℝ) * (∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i - μ₂ i) ^ 2) := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin M₁ × Fin M₂ =>
        ∑ i : Fin n, ((enc₁ p.1 i - μ₁ i) + a * (enc₂ p.2 i - μ₂ i)) ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hsplit : ∀ m₁ m₂, (∑ i : Fin n, ((enc₁ m₁ i - μ₁ i) + a * (enc₂ m₂ i - μ₂ i)) ^ 2) =
        (∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2) +
          (∑ i : Fin n, 2 * a * (enc₁ m₁ i - μ₁ i) * (enc₂ m₂ i - μ₂ i)) +
          (∑ i : Fin n, a ^ 2 * (enc₂ m₂ i - μ₂ i) ^ 2) := by
      intro m₁ m₂
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        ∑ i : Fin n, 2 * a * (enc₁ m₁ i - μ₁ i) * (enc₂ m₂ i - μ₂ i) = 0 := by
      calc
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ i : Fin n, 2 * a * (enc₁ m₁ i - μ₁ i) * (enc₂ m₂ i - μ₂ i)
            = ∑ m₂ : Fin M₂, ∑ i : Fin n,
                (2 * a * (enc₂ m₂ i - μ₂ i)) * ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁ _ => by ring
        _ = 0 := by simp [hz₁]
    have hs1 : ∑ m₁ : Fin M₁, ∑ _m₂ : Fin M₂, ∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2 =
        (M₂ : ℝ) * ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2 := by
      simp [Finset.mul_sum]
    have hs2 : ∑ _m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ i : Fin n, a ^ 2 * (enc₂ m₂ i - μ₂ i) ^ 2 =
        a ^ 2 * (M₁ : ℝ) * ∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i - μ₂ i) ^ 2 := by
      simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hcross, hs1, hs2, add_zero]
  rw [hsum_k]
  have hmul_tot :
      (M₂ : ℝ) * (∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i - μ₁ i) ^ 2) +
        a ^ 2 * (M₁ : ℝ) * (∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i - μ₂ i) ^ 2) ≤
      ((M₁ * M₂ : ℕ) : ℝ) * ((n : ℝ) * (P₁ + a ^ 2 * P₂)) := by
    have hA := mul_le_mul_of_nonneg_left hsq₁ (by positivity : (0 : ℝ) ≤ M₂)
    have hB := mul_le_mul_of_nonneg_left hsq₂ (by positivity : (0 : ℝ) ≤ a ^ 2 * M₁)
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left hmul_tot (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₂ : ℕ) : ℝ))
  have hM12 : ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := by positivity
  rwa [show (1 / ((M₁ * M₂ : ℕ) : ℝ)) * (((M₁ * M₂ : ℕ) : ℝ) * ((n : ℝ) * (P₁ + a ^ 2 * P₂))) =
      (n : ℝ) * (P₁ + a ^ 2 * P₂) by field_simp] at this

private lemma strong_interference_bound {n M₁ M₂ : ℕ} (hn : 0 < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {P₁ P₂ ε a b : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ha : 1 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1)
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (hdec₁ : Measurable dec₁) (hdec₂ : Measurable dec₂)
    (hpow₁ : ∀ m₁, (∑ i : Fin n, (enc₁ m₁ i) ^ 2) ≤ (n : ℝ) * P₁)
    (hpow₂ : ∀ m₂, (∑ i : Fin n, (enc₂ m₂ i) ^ 2) ≤ (n : ℝ) * P₂)
    (herr : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal ≤ ε / 2) :
    (1 - ε) * Real.log ((M₁ : ℝ) * M₂) ≤ (n : ℝ) * (Real.log (1 + (P₁ + a ^ 2 * P₂)) / 2) + 1 := by
  have hM12 : 0 < M₁ * M₂ := Nat.mul_pos hM₁ hM₂
  have hP12 : 0 < P₁ + a ^ 2 * P₂ := by positivity
  -- Build a deterministic joint decoder `decJ : (Fin n → ℝ) → Fin (M₁ * M₂)` with average error ≤ ε
  have hdecJ_exists : ∃ decJ : (Fin n → ℝ) → Fin (M₁ * M₂), Measurable decJ ∧
      (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if decJ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
          then ENNReal.ofReal (gN 1 z₁) else 0).toReal ≤ ε := by
    let decJ_of : (Fin n → ℝ) → (Fin n → ℝ) → Fin (M₁ * M₂) := fun w y₁ =>
      let m₁' := dec₁ y₁
      let m₂' := dec₂ (fun i => b * enc₁ m₁' i + (y₁ i - enc₁ m₁' i) / a + w i)
      finProdFinEquiv (m₁', m₂')
    have hdecJ_of_meas : Measurable (Function.uncurry decJ_of) := by
      have hm1 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => dec₁ p.2) :=
        hdec₁.comp measurable_snd
      have henc : ∀ i : Fin n,
          Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => enc₁ (dec₁ p.2) i) := fun i =>
        (measurable_of_countable (fun m₁ => enc₁ m₁ i)).comp hm1
      have hm2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          dec₂ (fun i => b * enc₁ (dec₁ p.2) i + (p.2 i - enc₁ (dec₁ p.2) i) / a + p.1 i)) :=
        hdec₂.comp (measurable_pi_lambda _ fun i =>
          ((measurable_const.mul (henc i)).add
            (((measurable_pi_apply i).comp measurable_snd).sub (henc i) |>.div_const a)).add
            ((measurable_pi_apply i).comp measurable_fst))
      exact (measurable_of_countable (finProdFinEquiv : Fin M₁ × Fin M₂ → Fin (M₁ * M₂))).comp
        (hm1.prodMk hm2)
    have hunion : ∀ (w z₁ : Fin n → ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂),
        (if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
          then ENNReal.ofReal (gN 1 z₁) else 0) ≤
        (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
          then ENNReal.ofReal (gN 1 z₁) else 0) +
        (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
          then ENNReal.ofReal (gN 1 z₁) else 0) := by
      intro w z₁ m₁ m₂
      have ha0 : a ≠ 0 := by linarith
      by_cases h1 : dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) = m₁
      · have harg : (fun i => b * enc₁ m₁ i + (enc₁ m₁ i + a * enc₂ m₂ i + z₁ i - enc₁ m₁ i) / a + w i) =
            fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i) := by
          ext i; field_simp; ring
        dsimp [decJ_of]
        simp only [h1, harg]
        by_cases h2 : dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) = m₂
        · simp [h2]
        · have hne : finProdFinEquiv (m₁, dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i))) ≠
              finProdFinEquiv (m₁, m₂) := by
            intro h
            exact h2 (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
          simp [h2, hne]
      · have hne : decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠
            finProdFinEquiv (m₁, m₂) := by
          intro h
          dsimp [decJ_of] at h
          exact h1 (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
        simp [h1, hne]
    rcases eq_or_lt_of_le ha with rfl | ha_gt
    · refine ⟨decJ_of 0, hdecJ_of_meas.comp (Measurable.prodMk measurable_const measurable_id), ?_⟩
      have h_avg_bound : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          (∫⁻ z₁ : Fin n → ℝ,
            if decJ_of 0 (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
            then ENNReal.ofReal (gN 1 z₁) else 0).toReal ≤
          (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            ((∫⁻ z₁ : Fin n → ℝ,
              if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁
              then ENNReal.ofReal (gN 1 z₁) else 0).toReal +
             (∫⁻ z₂ : Fin n → ℝ,
              if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
              then ENNReal.ofReal (gN 1 z₂) else 0).toReal) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
          Finset.sum_le_sum fun m₂ _ => ?_) (by positivity)
        have hli := lintegral_mono (μ := (volume : Measure (Fin n → ℝ)))
          (fun z₁ => hunion 0 z₁ m₁ m₂)
        have hmA : Measurable (fun z₁ : Fin n → ℝ =>
            if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁
            then ENNReal.ofReal (gN 1 z₁) else 0) := by
          refine Measurable.ite ?_ (measurable_gN 1 n).ennreal_ofReal measurable_const
          exact (hdec₁.comp (measurable_pi_lambda _ fun i =>
            measurable_const.add (measurable_pi_apply i))) (MeasurableSet.singleton m₁).compl
        have hmB : Measurable (fun z₁ : Fin n → ℝ =>
            if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / 1 + 0)) ≠ m₂
            then ENNReal.ofReal (gN 1 z₁) else 0) := by
          refine Measurable.ite ?_ (measurable_gN 1 n).ennreal_ofReal measurable_const
          exact (hdec₂.comp (measurable_pi_lambda _ fun i =>
            measurable_const.add (((measurable_pi_apply i).div_const 1).add_const 0)))
            (MeasurableSet.singleton m₂).compl
        rw [lintegral_add_left hmA] at hli
        have htop1 : (∫⁻ z₁ : Fin n → ℝ,
            if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁
            then ENNReal.ofReal (gN 1 z₁) else 0) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (lintegral_mono fun z₁ => by
            split_ifs <;> simp) (lintegral_gN one_pos n).le)
        have htop2 : (∫⁻ z₁ : Fin n → ℝ,
            if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / 1 + 0)) ≠ m₂
            then ENNReal.ofReal (gN 1 z₁) else 0) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (lintegral_mono fun z₁ => by
            split_ifs <;> simp) (lintegral_gN one_pos n).le)
        have hsum_top := ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩
        have htr := ENNReal.toReal_mono hsum_top hli
        rw [ENNReal.toReal_add htop1 htop2] at htr
        simpa [Pi.zero_apply, div_one, add_zero] using htr
      have herr₁ : ∀ m₁ m₂, (∫⁻ z₁ : Fin n → ℝ,
          if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁
          then ENNReal.ofReal (gN 1 z₁) else 0).toReal ≤
          (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
            if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
               dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal :=
        fun m₁ m₂ => err₁_le_errProb enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ m₁ m₂ 1 b
      have herr₂ : ∀ m₁ m₂, (∫⁻ z₂ : Fin n → ℝ,
          if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
          then ENNReal.ofReal (gN 1 z₂) else 0).toReal ≤
          (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
            if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
               dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal := by
        intro m₁ m₂
        rw [errProb_swap enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ m₁ m₂ 1 b]
        have hle := err₁_le_errProb enc₂ enc₁ dec₂ dec₁ hdec₂ hdec₁ m₂ m₁ b 1
        simpa only [add_comm (b * enc₁ m₁ _), add_comm (1 * enc₂ m₂ _)] using hle
      have h_two : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          ((∫⁻ z₁ : Fin n → ℝ,
            if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁
            then ENNReal.ofReal (gN 1 z₁) else 0).toReal +
           (∫⁻ z₂ : Fin n → ℝ,
            if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal (gN 1 z₂) else 0).toReal) ≤ ε := by
        calc
          _ ≤ (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (2 *
              (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                   dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
              Finset.sum_le_sum fun m₂ _ => ?_) (by positivity)
            linarith [herr₁ m₁ m₂, herr₂ m₁ m₂]
          _ = 2 * ((1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
              (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                   dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal) := by
            simp_rw [← Finset.mul_sum]; ring
          _ ≤ 2 * (ε / 2) := by linarith
          _ = ε := by ring
      exact h_avg_bound.trans h_two
    · have ha2 : 1 < a ^ 2 := by nlinarith
      set v₂ : ℝ := 1 - 1 / a ^ 2
      have hv₂ : 0 < v₂ := by
        dsimp [v₂]
        rw [sub_pos, div_lt_one (by positivity)]
        exact ha2
      let F_enn : (Fin n → ℝ) → ℝ≥0∞ := fun w =>
        (ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ))) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            ∫⁻ z₁ : Fin n → ℝ,
              if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
              then ENNReal.ofReal (gN 1 z₁) else 0
      have hinner_meas : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂), Measurable (fun w : Fin n → ℝ =>
          ∫⁻ z₁ : Fin n → ℝ,
            if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
            then ENNReal.ofReal (gN 1 z₁) else 0) := fun m₁ m₂ => by
        let G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
          if decJ_of p.1 (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.2 i) ≠ finProdFinEquiv (m₁, m₂)
          then ENNReal.ofReal (gN 1 p.2) else 0
        have hG : Measurable G := by
          have hs : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
              decJ_of p.1 (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.2 i) ≠ finProdFinEquiv (m₁, m₂)} :=
            (hdecJ_of_meas.comp (Measurable.prodMk measurable_fst
              (measurable_pi_lambda _ fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_snd))))
              (MeasurableSet.singleton _).compl
          exact Measurable.ite hs ((measurable_gN 1 n).comp measurable_snd).ennreal_ofReal measurable_const
        exact hG.lintegral_prod_right'
      have hF_meas : Measurable F_enn :=
        Measurable.const_mul (Finset.measurable_sum Finset.univ fun m₁ _ =>
          Finset.measurable_sum Finset.univ fun m₂ _ => hinner_meas m₁ m₂) _
      have hF_int : (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) * F_enn w) ≤ ENNReal.ofReal ε := by
        have hsum_swap : (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) * F_enn w) =
            (ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ))) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
              ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
                (∫⁻ z₁ : Fin n → ℝ,
                  if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                  then ENNReal.ofReal (gN 1 z₁) else 0) := by
          have hm_term : ∀ m₁ m₂, Measurable (fun w : Fin n → ℝ => ENNReal.ofReal (gN v₂ w) *
              ∫⁻ z₁ : Fin n → ℝ,
                if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                then ENNReal.ofReal (gN 1 z₁) else 0) := fun m₁ m₂ =>
            (measurable_gN v₂ n).ennreal_ofReal.mul (hinner_meas m₁ m₂)
          have hprod_meas : Measurable (fun w : Fin n → ℝ => ENNReal.ofReal (gN v₂ w) *
              ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∫⁻ z₁ : Fin n → ℝ,
                if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                then ENNReal.ofReal (gN 1 z₁) else 0) :=
            (measurable_gN v₂ n).ennreal_ofReal.mul (Finset.measurable_sum Finset.univ fun m₁ _ =>
              Finset.measurable_sum Finset.univ fun m₂ _ => hinner_meas m₁ m₂)
          have hrew : (fun w : Fin n → ℝ => ENNReal.ofReal (gN v₂ w) * F_enn w) =
              fun w => ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ)) * (ENNReal.ofReal (gN v₂ w) *
                ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∫⁻ z₁ : Fin n → ℝ,
                  if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                  then ENNReal.ofReal (gN 1 z₁) else 0) := by
            ext w; dsimp [F_enn]; ring
          rw [hrew, lintegral_const_mul _ hprod_meas]
          congr 1
          have hrew2 : (fun w : Fin n → ℝ => ENNReal.ofReal (gN v₂ w) *
              ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∫⁻ z₁ : Fin n → ℝ,
                if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                then ENNReal.ofReal (gN 1 z₁) else 0) =
              fun w => ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ENNReal.ofReal (gN v₂ w) *
                ∫⁻ z₁ : Fin n → ℝ,
                  if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                  then ENNReal.ofReal (gN 1 z₁) else 0 := by
            ext w; simp_rw [Finset.mul_sum]
          rw [hrew2, lintegral_finsetSum Finset.univ fun m₁ _ =>
            Finset.measurable_sum Finset.univ fun m₂ _ => hm_term m₁ m₂]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          exact lintegral_finsetSum Finset.univ fun m₂ _ => hm_term m₁ m₂
        rw [hsum_swap]
        have hterm : ∀ m₁ m₂,
            (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
              (∫⁻ z₁ : Fin n → ℝ,
                if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                then ENNReal.ofReal (gN 1 z₁) else 0)) ≤
            2 * (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
              if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                 dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
              then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) := by
          intro m₁ m₂
          have hm1 : Measurable (fun _ : Fin n → ℝ =>
              ∫⁻ z₁ : Fin n → ℝ,
                if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
                then ENNReal.ofReal (gN 1 z₁) else 0) := measurable_const
          have hpart1 : (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
              ((∫⁻ z₁ : Fin n → ℝ,
                if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
                then ENNReal.ofReal (gN 1 z₁) else 0) +
               (∫⁻ z₁ : Fin n → ℝ,
                if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                then ENNReal.ofReal (gN 1 z₁) else 0))) =
              (∫⁻ z₁ : Fin n → ℝ,
                if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
                then ENNReal.ofReal (gN 1 z₁) else 0) +
              (∫⁻ z₂ : Fin n → ℝ,
                if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                then ENNReal.ofReal (gN 1 z₂) else 0) := by
            simp_rw [mul_add]
            rw [lintegral_add_left]
            · congr 1
              · rw [lintegral_mul_const _ (measurable_gN v₂ n).ennreal_ofReal, lintegral_gN hv₂ n, one_mul]
              · let g2 : (Fin n → ℝ) → ℝ≥0∞ := fun u =>
                  if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + u i) ≠ m₂ then 1 else 0
                have hg2_meas : Measurable g2 :=
                  Measurable.ite
                    ((hdec₂.comp (measurable_pi_lambda _ fun i =>
                      measurable_const.add (measurable_pi_apply i))) (MeasurableSet.singleton m₂).compl)
                    measurable_const measurable_const
                have hrewrite1 : ∀ w : Fin n → ℝ, (∫⁻ z₁ : Fin n → ℝ,
                    if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                    then ENNReal.ofReal (gN 1 z₁) else 0) =
                    ∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁) * g2 (fun i => z₁ i / a + w i) := by
                  intro w; congr 1; ext z₁; dsimp [g2]; split_ifs <;> simp
                have hrewrite2 : (∫⁻ z₂ : Fin n → ℝ,
                    if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                    then ENNReal.ofReal (gN 1 z₂) else 0) =
                    ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₂) * g2 z₂ := by
                  congr 1; ext z₂; dsimp [g2]; split_ifs <;> simp
                have hlhs_rw : (fun w : Fin n → ℝ => ENNReal.ofReal (gN v₂ w) *
                    (∫⁻ z₁ : Fin n → ℝ,
                      if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                      then ENNReal.ofReal (gN 1 z₁) else 0)) =
                    fun w : Fin n → ℝ => ENNReal.ofReal (gN v₂ w) *
                      (∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁) * g2 (fun i => z₁ i / a + w i)) := by
                  ext w
                  rw [hrewrite1 w]
                rw [show (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
                    (∫⁻ z₁ : Fin n → ℝ,
                      if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                      then ENNReal.ofReal (gN 1 z₁) else 0)) =
                    ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
                      (∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁) * g2 (fun i => z₁ i / a + w i)) by
                    rw [hlhs_rw]]
                rw [hrewrite2]
                exact lintegral_gN_conv n ha_gt g2 hg2_meas
            · exact (measurable_gN v₂ n).ennreal_ofReal.mul hm1
          have hsub : (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
              (∫⁻ z₁ : Fin n → ℝ,
                if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                then ENNReal.ofReal (gN 1 z₁) else 0)) ≤
              (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
                ((∫⁻ z₁ : Fin n → ℝ,
                  if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
                  then ENNReal.ofReal (gN 1 z₁) else 0) +
                 (∫⁻ z₁ : Fin n → ℝ,
                  if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                  then ENNReal.ofReal (gN 1 z₁) else 0))) := by
            refine lintegral_mono fun w => ?_
            gcongr
            have hli := lintegral_mono (μ := (volume : Measure (Fin n → ℝ)))
              (fun z₁ => hunion w z₁ m₁ m₂)
            have hmA : Measurable (fun z₁ : Fin n → ℝ =>
                if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
                then ENNReal.ofReal (gN 1 z₁) else 0) :=
              Measurable.ite ((hdec₁.comp (measurable_pi_lambda _ fun i =>
                measurable_const.add (measurable_pi_apply i))) (MeasurableSet.singleton m₁).compl)
                (measurable_gN 1 n).ennreal_ofReal measurable_const
            rwa [lintegral_add_left hmA] at hli
          have h₂ : (∫⁻ z₂ : Fin n → ℝ,
              if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
              then ENNReal.ofReal (gN 1 z₂) else 0) ≤
              (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                   dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) := by
            rw [errProb_swap enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ m₁ m₂ a b]
            have hle := lintegral_errProb_eq_one_mul enc₂ enc₁ dec₂ dec₁ m₂ m₁ b a
            simpa only [add_comm (b * enc₁ m₁ _), add_comm (a * enc₂ m₂ _)] using hle
          calc
            _ ≤ _ := hsub
            _ = _ := hpart1
            _ ≤ _ + _ := add_le_add (lintegral_errProb_eq_one_mul enc₁ enc₂ dec₁ dec₂ m₁ m₂ a b) h₂
            _ = 2 * _ := (two_mul _).symm
        calc
          (ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ))) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
              ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gN v₂ w) *
                (∫⁻ z₁ : Fin n → ℝ,
                  if decJ_of w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
                  then ENNReal.ofReal (gN 1 z₁) else 0)
              ≤ (ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ))) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
                  (2 * ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                    if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                       dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                    then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) := by
                gcongr
                exact hterm _ _
          _ = 2 * ((ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ))) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
                  ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                    if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                       dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                    then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) := by
                simp_rw [← Finset.mul_sum]; ring
          _ ≤ 2 * ENNReal.ofReal (ε / 2) := by
                gcongr
                have herr_eq : ((ENNReal.ofReal (1 / ((M₁ * M₂ : ℕ) : ℝ))) *
                    ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
                      ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                        (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                            dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                         then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0)) =
                    ENNReal.ofReal ((1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
                      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0).toReal) := by
                  have hterm_fin : ∀ m₁ m₂,
                      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) ≠ ⊤ := fun m₁ m₂ => by
                    have hle : (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
                        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
                           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
                        then ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) else 0) ≤ 1 := by
                      calc
                        _ ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) :=
                          lintegral_mono fun z₁ => lintegral_mono fun z₂ => by split_ifs <;> simp
                        _ = 1 := by
                          have hl : ∀ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal (gN 1 z₁ * gN 1 z₂) =
                              ENNReal.ofReal (gN 1 z₁) := fun z₁ => by
                            simp_rw [ENNReal.ofReal_mul (gN_nonneg one_pos z₁)]
                            rw [lintegral_const_mul _ (measurable_gN 1 n).ennreal_ofReal,
                              lintegral_gN one_pos n, mul_one]
                          simp_rw [hl]
                          exact lintegral_gN one_pos n
                    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
                  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun m₁ _ =>
                    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg]
                  congr 1; apply Finset.sum_congr rfl; intro m₁ _
                  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
                  apply Finset.sum_congr rfl; intro m₂ _
                  exact (ENNReal.ofReal_toReal (hterm_fin m₁ m₂)).symm
                rw [herr_eq]
                exact ENNReal.ofReal_le_ofReal herr
          _ = ENNReal.ofReal ε := by
                rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
      -- Extract `w*` with `F_enn w* ≤ ENNReal.ofReal ε`
      have hw_exists : ∃ w : Fin n → ℝ, F_enn w ≤ ENNReal.ofReal ε := by
        by_contra! hgt
        let g0 : (Fin n → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (gN v₂ w) * ENNReal.ofReal ε
        let g1 : (Fin n → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (gN v₂ w) * F_enn w
        let d : (Fin n → ℝ) → ℝ≥0∞ := fun w => g1 w - g0 w
        have hg0_meas : Measurable g0 :=
          (measurable_gN v₂ n).ennreal_ofReal.mul measurable_const
        have hg1_meas : Measurable g1 :=
          (measurable_gN v₂ n).ennreal_ofReal.mul hF_meas
        have hd_meas : Measurable d := hg1_meas.sub hg0_meas
        have hle : ∀ w, g0 w ≤ g1 w := fun w => by
          dsimp [g0, g1]
          gcongr
          exact (hgt w).le
        have hsum_fn : ∀ w, g0 w + d w = g1 w := fun w => add_tsub_cancel_of_le (hle w)
        have hsum_int : (∫⁻ w, g0 w) + (∫⁻ w, d w) = ∫⁻ w, g1 w := by
          rw [← lintegral_add_left hg0_meas]
          congr 1; ext w; exact hsum_fn w
        have hg0_val : ∫⁻ w, g0 w = ENNReal.ofReal ε := by
          dsimp [g0]
          rw [lintegral_mul_const _ (measurable_gN v₂ n).ennreal_ofReal, lintegral_gN hv₂ n, one_mul]
        have hd_pos : 0 < ∫⁻ w, d w := by
          refine pos_iff_ne_zero.mpr fun hzero => ?_
          rw [lintegral_eq_zero_iff hd_meas] at hzero
          have hsupp : {w : Fin n → ℝ | d w ≠ 0} = Set.univ := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            have hlt : g0 w < g1 w := ENNReal.mul_lt_mul_right
              (ENNReal.ofReal_pos.mpr (gN_pos hv₂ w)).ne' ENNReal.ofReal_ne_top (hgt w)
            exact tsub_pos_of_lt hlt |>.ne'
          have hnull : volume (Set.univ : Set (Fin n → ℝ)) = 0 := by
            rw [← hsupp]
            exact ae_iff.mp hzero
          have hgN_zero := lintegral_gN hv₂ n
          rw [← setLIntegral_univ, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure] at hgN_zero
          exact one_ne_zero hgN_zero.symm
        have hstrict : ENNReal.ofReal ε < ∫⁻ w, g1 w := by
          rw [← hsum_int, hg0_val]
          exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hd_pos.ne'
        exact absurd hF_int (not_le_of_gt hstrict)
      obtain ⟨w₀, hw₀⟩ := hw_exists
      refine ⟨decJ_of w₀, hdecJ_of_meas.comp (Measurable.prodMk measurable_const measurable_id), ?_⟩
      have herr_eq : ENNReal.ofReal ((1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          (∫⁻ z₁ : Fin n → ℝ,
            if decJ_of w₀ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
            then ENNReal.ofReal (gN 1 z₁) else 0).toReal) = F_enn w₀ := by
        dsimp [F_enn]
        have hterm_fin : ∀ m₁ m₂,
            (∫⁻ z₁ : Fin n → ℝ,
              if decJ_of w₀ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ finProdFinEquiv (m₁, m₂)
              then ENNReal.ofReal (gN 1 z₁) else 0) ≠ ⊤ := fun m₁ m₂ =>
          ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (lintegral_mono fun z₁ => by
            split_ifs <;> simp) (lintegral_gN one_pos n).le)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun m₁ _ =>
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg]
        congr 2; ext m₁
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
        congr 1; ext m₂
        exact ENNReal.ofReal_toReal (hterm_fin m₁ m₂)
      rw [← herr_eq] at hw₀
      exact ENNReal.ofReal_le_ofReal_iff hε0.le |>.mp hw₀
  obtain ⟨decJ, hdecJ, hdecJ_err⟩ := hdecJ_exists
  -- Center the joint codebook
  let μ₁ := fun i => (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, enc₁ m₁ i
  let μ₂ := fun i => (1 / (M₂ : ℝ)) * ∑ m₂ : Fin M₂, enc₂ m₂ i
  let c : Fin (M₁ * M₂) → Fin n → ℝ := fun k i =>
    let p := finProdFinEquiv.symm k
    (enc₁ p.1 i - μ₁ i) + a * (enc₂ p.2 i - μ₂ i)
  let decJ' : (Fin n → ℝ) → Fin (M₁ * M₂) := fun y => decJ (fun i => y i + (μ₁ i + a * μ₂ i))
  have hdecJ' : Measurable decJ' :=
    hdecJ.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _)
  have hc_pow := centered_power_bound hM₁ hM₂ a enc₁ enc₂ hpow₁ hpow₂
  have hc_err : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ k : Fin (M₁ * M₂),
      (∫⁻ z : Fin n → ℝ,
        if decJ' (fun i => c k i + z i) ≠ k then ENNReal.ofReal (gN 1 z) else 0).toReal ≤ ε := by
    have hsum_k : (∑ k : Fin (M₁ * M₂), (∫⁻ z : Fin n → ℝ,
        if decJ' (fun i => c k i + z i) ≠ k then ENNReal.ofReal (gN 1 z) else 0).toReal) =
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (∫⁻ z : Fin n → ℝ,
          if decJ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z i) ≠ finProdFinEquiv (m₁, m₂)
          then ENNReal.ofReal (gN 1 z) else 0).toReal := by
      refine (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin M₁ × Fin M₂ =>
        (∫⁻ z : Fin n → ℝ,
          if decJ (fun i => enc₁ p.1 i + a * enc₂ p.2 i + z i) ≠ finProdFinEquiv p
          then ENNReal.ofReal (gN 1 z) else 0).toReal) fun k => ?_).trans
        (Fintype.sum_prod_type _)
      congr 2; ext z
      have harg : (fun i => c k i + z i + (μ₁ i + a * μ₂ i)) =
          fun i => enc₁ (finProdFinEquiv.symm k).1 i + a * enc₂ (finProdFinEquiv.symm k).2 i + z i := by
        ext i; dsimp [c]; ring
      have hne : (decJ' (fun i => c k i + z i) ≠ k) ↔
          (decJ (fun i => enc₁ (finProdFinEquiv.symm k).1 i + a * enc₂ (finProdFinEquiv.symm k).2 i + z i) ≠
            finProdFinEquiv (finProdFinEquiv.symm k)) := by
        dsimp [decJ']; rw [harg, Equiv.apply_symm_apply]
      simp only [hne]
    rw [hsum_k]
    exact hdecJ_err
  have hconv := awgn_converse hn hM12 hP12 hε0.le hε1.le c hc_pow decJ' hdecJ' hc_err
  rwa [Nat.cast_mul] at hconv

end ItpGaussianICConverse

theorem OMA.solution :
    OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro a b P₁ P₂ _ _ hP₁ hP₂ _ ε hε0 hε1 n M₁ M₂ hn hM₁ hM₂
  rintro ⟨enc₁, enc₂, dec₁, dec₂, hdec₁, hdec₂, hpow₁, hpow₂, herr⟩
  have hb₁ : (1 - ε) * Real.log M₁ ≤ (n : ℝ) * (Real.log (1 + P₁) / 2) + 1 :=
    ItpGaussianICConverse.single_user_bound hn hM₁ hM₂ hP₁ hε0 hε1 enc₁ enc₂ dec₁ dec₂
      hdec₁ hdec₂ hpow₁ herr
  have herr_swap : (1 / ((M₂ * M₁ : ℕ) : ℝ)) * ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁,
      (∫⁻ z₂ : Fin n → ℝ, ∫⁻ z₁ : Fin n → ℝ,
        if dec₂ (fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₂ i) ≠ m₂ ∨
           dec₁ (fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₁ i) ≠ m₁
        then ENNReal.ofReal ((∏ i : Fin n, OMA.S_itp_gaussian_interference_channel.gaussianPdf1D 1 (z₂ i)) *
          (∏ i : Fin n, OMA.S_itp_gaussian_interference_channel.gaussianPdf1D 1 (z₁ i)))
        else 0).toReal ≤ ε / 2 := by
    rw [Finset.sum_comm]
    have hpt : ∀ m₁ m₂,
        (∫⁻ z₂ : Fin n → ℝ, ∫⁻ z₁ : Fin n → ℝ,
          if dec₂ (fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₂ i) ≠ m₂ ∨
             dec₁ (fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₁ i) ≠ m₁
          then ENNReal.ofReal ((∏ i : Fin n, OMA.S_itp_gaussian_interference_channel.gaussianPdf1D 1 (z₂ i)) *
            (∏ i : Fin n, OMA.S_itp_gaussian_interference_channel.gaussianPdf1D 1 (z₁ i)))
          else 0).toReal =
        (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
             dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
          then ENNReal.ofReal ((∏ i : Fin n, OMA.S_itp_gaussian_interference_channel.gaussianPdf1D 1 (z₁ i)) *
            (∏ i : Fin n, OMA.S_itp_gaussian_interference_channel.gaussianPdf1D 1 (z₂ i)))
          else 0).toReal := fun m₁ m₂ => by
      congr 1
      exact (ItpGaussianICConverse.errProb_swap enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ m₁ m₂ a b).symm
    simp_rw [hpt]
    simpa only [mul_comm M₂ M₁] using herr
  have hb₂ : (1 - ε) * Real.log M₂ ≤ (n : ℝ) * (Real.log (1 + P₂) / 2) + 1 :=
    ItpGaussianICConverse.single_user_bound hn hM₂ hM₁ hP₂ hε0 hε1 enc₂ enc₁ dec₂ dec₁
      hdec₂ hdec₁ hpow₂ herr_swap
  refine ⟨hb₁, hb₂, ?_, ?_⟩
  · intro ha
    exact ItpGaussianICConverse.strong_interference_bound hn hM₁ hM₂ hP₁ hP₂ ha hε0 hε1
      enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ hpow₁ hpow₂ herr
  · intro hb
    have h := ItpGaussianICConverse.strong_interference_bound hn hM₂ hM₁ hP₂ hP₁ hb hε0 hε1
      enc₂ enc₁ dec₂ dec₁ hdec₂ hdec₁ hpow₂ hpow₁ herr_swap
    rwa [mul_comm (M₂ : ℝ) (M₁ : ℝ)] at h

