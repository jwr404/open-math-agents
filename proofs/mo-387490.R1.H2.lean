import OMAReductions.R_mo_387490_R1

namespace OMA.P_mo_387490_R1_H2

open MeasureTheory Set Filter OMA.S_mo_387490
open scoped ENNReal Topology

/-! ## Part A: 1D Concavity Slope & Secant Lemmas -/

private lemma secant_ge_of_concave {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {a b x : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) (hx : x ∈ Icc a b) :
    ((φ b - φ a) / (b - a)) * x + (φ a - ((φ b - φ a) / (b - a)) * a) ≤ φ x := by
  let t : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
    linarith
  have hxcomb : (1 - t) • a + t • b = x := by
    dsimp only [t]
    rw [smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hle := hconc.2 ha hb ht1 ht0 (by ring)
  rw [hxcomb] at hle
  have hline : ((φ b - φ a) / (b - a)) * x + (φ a - ((φ b - φ a) / (b - a)) * a) =
      (1 - t) • φ a + t • φ b := by
    dsimp only [t]
    rw [smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  linarith

private lemma slope_antitone_of_concave {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {a b c : ℝ} (ha : a ∈ D) (hc : c ∈ D) (hab : a < b) (hbc : b < c) :
    (φ c - φ b) / (c - b) ≤ (φ b - φ a) / (b - a) := by
  have hsec := secant_ge_of_concave hconc ha hc (hab.trans hbc) ⟨hab.le, hbc.le⟩
  have hac : 0 < c - a := by linarith
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have h1 : (φ c - φ a) * (b - a) ≤ (φ b - φ a) * (c - a) := by
    have hmul := mul_le_mul_of_nonneg_right hsec hac.le
    have hlhs :
        (((φ c - φ a) / (c - a)) * b + (φ a - ((φ c - φ a) / (c - a)) * a)) * (c - a) =
          (φ c - φ a) * (b - a) + φ a * (c - a) := by
      field_simp
      ring
    linarith
  have h2 : (φ c - φ b) * (b - a) ≤ (φ b - φ a) * (c - b) := by
    have heq : (c - a) = (c - b) + (b - a) := by ring
    linarith
  exact (div_le_div_iff₀ hcb hba).mpr h2

private lemma concave_lower_semicont {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {x δ : ℝ} (hδ : 0 < δ) (hIcc : Icc (x - δ) (x + δ) ⊆ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ y ∈ Icc (x - r) (x + r), φ x - ε < φ y := by
  let M : ℝ := |φ x - φ (x - δ)| + |φ x - φ (x + δ)| + 1
  have hM : 0 < M := by positivity
  let r : ℝ := min δ (ε * δ / (2 * M))
  have hr : 0 < r := lt_min hδ (by positivity)
  refine ⟨r, hr, min_le_left _ _, fun y hy => ?_⟩
  have hxD : x ∈ D := hIcc ⟨by linarith, by linarith⟩
  have hloD : x - δ ∈ D := hIcc ⟨le_rfl, by linarith⟩
  have hhiD : x + δ ∈ D := hIcc ⟨by linarith, le_rfl⟩
  have hrM : r ≤ ε * δ / (2 * M) := min_le_right _ _
  by_cases hxy : x ≤ y
  · let t : ℝ := (y - x) / δ
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hδ.le
    have htr : t ≤ r / δ := div_le_div_of_nonneg_right (by linarith [hy.2]) hδ.le
    have ht1 : t ≤ 1 := htr.trans ((div_le_one hδ).mpr (min_le_left _ _))
    have htε : t ≤ ε / (2 * M) := by
      refine htr.trans ?_
      rw [div_le_div_iff₀ hδ (by positivity)]
      calc r * (2 * M) ≤ (ε * δ / (2 * M)) * (2 * M) :=
            mul_le_mul_of_nonneg_right hrM (by positivity)
        _ = ε * δ := by field_simp
    have hycomb : (1 - t) • x + t • (x + δ) = y := by
      dsimp only [t]
      rw [smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hge := hconc.2 hxD hhiD (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    rw [hycomb, smul_eq_mul, smul_eq_mul] at hge
    have hdiff : φ x - ((1 - t) * φ x + t * φ (x + δ)) = t * (φ x - φ (x + δ)) := by ring
    have hMbd : φ x - φ (x + δ) ≤ M := by
      have := le_abs_self (φ x - φ (x + δ))
      dsimp only [M]
      linarith [abs_nonneg (φ x - φ (x - δ))]
    have hbd : t * (φ x - φ (x + δ)) ≤ ε / 2 := by
      calc t * (φ x - φ (x + δ)) ≤ t * M := mul_le_mul_of_nonneg_left hMbd ht0
        _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right htε hM.le
        _ = ε / 2 := by field_simp
    linarith
  · push Not at hxy
    let t : ℝ := (x - y) / δ
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy.le) hδ.le
    have htr : t ≤ r / δ := div_le_div_of_nonneg_right (by linarith [hy.1]) hδ.le
    have ht1 : t ≤ 1 := htr.trans ((div_le_one hδ).mpr (min_le_left _ _))
    have htε : t ≤ ε / (2 * M) := by
      refine htr.trans ?_
      rw [div_le_div_iff₀ hδ (by positivity)]
      calc r * (2 * M) ≤ (ε * δ / (2 * M)) * (2 * M) :=
            mul_le_mul_of_nonneg_right hrM (by positivity)
        _ = ε * δ := by field_simp
    have hycomb : (1 - t) • x + t • (x - δ) = y := by
      dsimp only [t]
      rw [smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hge := hconc.2 hxD hloD (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    rw [hycomb, smul_eq_mul, smul_eq_mul] at hge
    have hdiff : φ x - ((1 - t) * φ x + t * φ (x - δ)) = t * (φ x - φ (x - δ)) := by ring
    have hMbd : φ x - φ (x - δ) ≤ M := by
      have := le_abs_self (φ x - φ (x - δ))
      dsimp only [M]
      linarith [abs_nonneg (φ x - φ (x + δ))]
    have hbd : t * (φ x - φ (x - δ)) ≤ ε / 2 := by
      calc t * (φ x - φ (x - δ)) ≤ t * M := mul_le_mul_of_nonneg_left hMbd ht0
        _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right htε hM.le
        _ = ε / 2 := by field_simp
    linarith

/-! ## Part B: Piecewise-Linear Concave Envelope on a Finite Grid -/

private noncomputable def gridPt (P : Finset ℝ) (i : Fin P.card) : ℝ :=
  P.orderEmbOfFin rfl i

private noncomputable def gridLeft (P : Finset ℝ) (hP : 2 ≤ P.card) : ℝ :=
  gridPt P ⟨0, by omega⟩

private noncomputable def gridRight (P : Finset ℝ) (hP : 2 ≤ P.card) : ℝ :=
  gridPt P ⟨P.card - 1, by omega⟩

private noncomputable def segL (P : Finset ℝ) (i : Fin (P.card - 1)) : ℝ :=
  gridPt P ⟨i.1, by omega⟩

private noncomputable def segR (P : Finset ℝ) (i : Fin (P.card - 1)) : ℝ :=
  gridPt P ⟨i.1 + 1, by omega⟩

private noncomputable def segSlope (φ : ℝ → ℝ) (P : Finset ℝ) (i : Fin (P.card - 1)) : ℝ :=
  (φ (segR P i) - φ (segL P i)) / (segR P i - segL P i)

private noncomputable def segIntercept (φ : ℝ → ℝ) (P : Finset ℝ) (i : Fin (P.card - 1)) : ℝ :=
  φ (segL P i) - segSlope φ P i * segL P i

private noncomputable def segLine (φ : ℝ → ℝ) (P : Finset ℝ) (i : Fin (P.card - 1)) (x : ℝ) : ℝ :=
  segSlope φ P i * x + segIntercept φ P i

private noncomputable def gridEnv (φ : ℝ → ℝ) (P : Finset ℝ) (hP : 2 ≤ P.card) (x : ℝ) : ℝ :=
  if x ∈ Icc (gridLeft P hP) (gridRight P hP) then
    Real.exp (⨅ i : Fin (P.card - 1), segLine φ P i x)
  else 0

private lemma gridPt_strictMono (P : Finset ℝ) : StrictMono (gridPt P) :=
  (P.orderEmbOfFin rfl).strictMono

private lemma gridPt_mem (P : Finset ℝ) (i : Fin P.card) : gridPt P i ∈ P :=
  Finset.orderEmbOfFin_mem P rfl i

private lemma mem_iff_exists_gridPt {P : Finset ℝ} {y : ℝ} :
    y ∈ P ↔ ∃ i : Fin P.card, gridPt P i = y := by
  have hsub : Finset.univ.image (gridPt P) ⊆ P := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact gridPt_mem P i
  have hcard : P.card ≤ (Finset.univ.image (gridPt P)).card := by
    rw [Finset.card_image_of_injective _ (gridPt_strictMono P).injective, Finset.card_univ,
      Fintype.card_fin]
  have heq : Finset.univ.image (gridPt P) = P := Finset.eq_of_subset_of_card_le hsub hcard
  conv_lhs => rw [← heq]
  simp

private lemma segL_lt_segR (P : Finset ℝ) (i : Fin (P.card - 1)) : segL P i < segR P i :=
  gridPt_strictMono P (Fin.mk_lt_mk.mpr (by omega))

private lemma segL_mem (P : Finset ℝ) (i : Fin (P.card - 1)) : segL P i ∈ P :=
  gridPt_mem P ⟨i.1, by omega⟩

private lemma segR_mem (P : Finset ℝ) (i : Fin (P.card - 1)) : segR P i ∈ P :=
  gridPt_mem P ⟨i.1 + 1, by omega⟩

private lemma gridLeft_lt_gridRight (P : Finset ℝ) (hP : 2 ≤ P.card) :
    gridLeft P hP < gridRight P hP :=
  gridPt_strictMono P (Fin.mk_lt_mk.mpr (by omega))

private lemma gridLeft_le_and_le_gridRight {P : Finset ℝ} (hP : 2 ≤ P.card) {y : ℝ}
    (hy : y ∈ P) : gridLeft P hP ≤ y ∧ y ≤ gridRight P hP := by
  obtain ⟨i, rfl⟩ := mem_iff_exists_gridPt.mp hy
  exact ⟨(gridPt_strictMono P).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    (gridPt_strictMono P).monotone (Fin.mk_le_mk.mpr (by omega))⟩

private lemma segLine_left (φ : ℝ → ℝ) (P : Finset ℝ) (i : Fin (P.card - 1)) :
    segLine φ P i (segL P i) = φ (segL P i) := by
  dsimp only [segLine, segIntercept]
  ring

private lemma segLine_right (φ : ℝ → ℝ) (P : Finset ℝ) (i : Fin (P.card - 1)) :
    segLine φ P i (segR P i) = φ (segR P i) := by
  have hne : segR P i - segL P i ≠ 0 := (sub_pos.mpr (segL_lt_segR P i)).ne'
  dsimp only [segLine, segIntercept, segSlope]
  field_simp
  ring

private lemma segSlope_step_le {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hPD : ∀ y ∈ P, y ∈ D) {r : ℕ} (hr : r + 1 < P.card - 1) :
    segSlope φ P ⟨r + 1, hr⟩ ≤ segSlope φ P ⟨r, by omega⟩ := by
  let i : Fin (P.card - 1) := ⟨r, by omega⟩
  let j : Fin (P.card - 1) := ⟨r + 1, hr⟩
  have hR : segR P i = segL P j := rfl
  change (φ (segR P j) - φ (segL P j)) / (segR P j - segL P j) ≤
    (φ (segR P i) - φ (segL P i)) / (segR P i - segL P i)
  rw [← hR]
  exact slope_antitone_of_concave hconc (hPD _ (segL_mem P i)) (hPD _ (segR_mem P j))
    (segL_lt_segR P i) (hR ▸ segL_lt_segR P j)

private lemma segLine_step_left {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hPD : ∀ y ∈ P, y ∈ D) {r : ℕ} (hr : r + 1 < P.card - 1)
    {x : ℝ} (hx : segL P ⟨r + 1, hr⟩ ≤ x) :
    segLine φ P ⟨r + 1, hr⟩ x ≤ segLine φ P ⟨r, by omega⟩ x := by
  let i : Fin (P.card - 1) := ⟨r, by omega⟩
  let j : Fin (P.card - 1) := ⟨r + 1, hr⟩
  have hR : segR P i = segL P j := rfl
  have hval : segLine φ P i (segL P j) = segLine φ P j (segL P j) := by
    rw [← hR, segLine_right, hR, segLine_left]
  have hslope : segSlope φ P j ≤ segSlope φ P i := segSlope_step_le hconc hPD hr
  have hmul : segSlope φ P j * (x - segL P j) ≤ segSlope φ P i * (x - segL P j) :=
    mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hx)
  have e1 : segLine φ P j x = segLine φ P j (segL P j) + segSlope φ P j * (x - segL P j) := by
    dsimp only [segLine]; ring
  have e2 : segLine φ P i x = segLine φ P i (segL P j) + segSlope φ P i * (x - segL P j) := by
    dsimp only [segLine]; ring
  linarith

private lemma segLine_step_right {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hPD : ∀ y ∈ P, y ∈ D) {r : ℕ} (hr : r + 1 < P.card - 1)
    {x : ℝ} (hx : x ≤ segR P ⟨r, by omega⟩) :
    segLine φ P ⟨r, by omega⟩ x ≤ segLine φ P ⟨r + 1, hr⟩ x := by
  let i : Fin (P.card - 1) := ⟨r, by omega⟩
  let j : Fin (P.card - 1) := ⟨r + 1, hr⟩
  have hR : segR P i = segL P j := rfl
  have hval : segLine φ P i (segR P i) = segLine φ P j (segR P i) := by
    rw [segLine_right, hR, segLine_left]
  have hslope : segSlope φ P j ≤ segSlope φ P i := segSlope_step_le hconc hPD hr
  have hmul : segSlope φ P i * (x - segR P i) ≤ segSlope φ P j * (x - segR P i) :=
    mul_le_mul_of_nonpos_right hslope (sub_nonpos.mpr hx)
  have e1 : segLine φ P i x = segLine φ P i (segR P i) + segSlope φ P i * (x - segR P i) := by
    dsimp only [segLine]; ring
  have e2 : segLine φ P j x = segLine φ P j (segR P i) + segSlope φ P j * (x - segR P i) := by
    dsimp only [segLine]; ring
  linarith

private lemma segLine_le_of_le {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hPD : ∀ y ∈ P, y ∈ D) {x : ℝ} :
    ∀ k : ℕ, ∀ j i : Fin (P.card - 1), i.1 = j.1 + k → segL P i ≤ x →
      segLine φ P i x ≤ segLine φ P j x := by
  intro k
  induction k with
  | zero =>
    intro j i hij _
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ k ih =>
    intro j i hij hix
    let i' : Fin (P.card - 1) := ⟨j.1 + k, by omega⟩
    have hi'L : segL P i' ≤ segL P i :=
      (gridPt_strictMono P).monotone (Fin.mk_le_mk.mpr (by dsimp [i']; omega))
    have hstep : segLine φ P i x ≤ segLine φ P i' x := by
      have heq : i = ⟨(j.1 + k) + 1, by omega⟩ := Fin.ext (by omega)
      rw [heq]
      exact segLine_step_left hconc hPD (by omega) (by simpa [heq] using hix)
    exact hstep.trans (ih j i' rfl (hi'L.trans hix))

private lemma segLine_le_of_ge {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hPD : ∀ y ∈ P, y ∈ D) {x : ℝ} :
    ∀ k : ℕ, ∀ i j : Fin (P.card - 1), j.1 = i.1 + k → x ≤ segR P i →
      segLine φ P i x ≤ segLine φ P j x := by
  intro k
  induction k with
  | zero =>
    intro i j hij _
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ k ih =>
    intro i j hij hxi
    let j' : Fin (P.card - 1) := ⟨i.1 + k, by omega⟩
    have hj'R : segR P i ≤ segR P j' :=
      (gridPt_strictMono P).monotone (Fin.mk_le_mk.mpr (by dsimp [j']; omega))
    have hstep : segLine φ P j' x ≤ segLine φ P j x := by
      have heq : j = ⟨(i.1 + k) + 1, by omega⟩ := Fin.ext (by omega)
      rw [heq]
      exact segLine_step_right hconc hPD (by omega) (hxi.trans hj'R)
    exact (ih i j' rfl hxi).trans hstep

private lemma iInf_segLine_eq {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hP : 2 ≤ P.card) (hPD : ∀ y ∈ P, y ∈ D)
    {i : Fin (P.card - 1)} {x : ℝ} (hx : x ∈ Icc (segL P i) (segR P i)) :
    (⨅ j : Fin (P.card - 1), segLine φ P j x) = segLine φ P i x := by
  let _ : Nonempty (Fin (P.card - 1)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
  refine le_ciInf fun j => ?_
  rcases le_total j i with hji | hij
  · exact segLine_le_of_le hconc hPD (i.1 - j.1) j i (by omega) hx.1
  · exact segLine_le_of_ge hconc hPD (j.1 - i.1) i j (by omega) hx.2

private lemma exists_seg_mem {P : Finset ℝ} (hP : 2 ≤ P.card) {x : ℝ}
    (hx : x ∈ Icc (gridLeft P hP) (gridRight P hP)) :
    ∃ i : Fin (P.card - 1), x ∈ Icc (segL P i) (segR P i) := by
  classical
  have hex : ∃ r : ℕ, ∃ hr : r < P.card, x ≤ gridPt P ⟨r, hr⟩ :=
    ⟨P.card - 1, by omega, hx.2⟩
  let r := Nat.find hex
  obtain ⟨hr, hxr⟩ := Nat.find_spec hex
  change r < P.card at hr
  change x ≤ gridPt P ⟨r, hr⟩ at hxr
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · refine ⟨⟨0, by omega⟩, hx.1, ?_⟩
    exact hxr.trans ((gridPt_strictMono P).monotone (Fin.mk_le_mk.mpr (by omega)))
  · let i := r - 1
    have hi : i < P.card - 1 := by omega
    have hmin : ¬ ∃ hlt : i < P.card, x ≤ gridPt P ⟨i, hlt⟩ :=
      Nat.find_min hex (by change i < r; omega)
    push Not at hmin
    have hx_segR : x ≤ segR P ⟨i, hi⟩ := by
      dsimp only [segR]
      convert hxr using 2
      ext
      dsimp [i]
      omega
    exact ⟨⟨i, hi⟩, (hmin (by omega)).le, hx_segR⟩

private lemma no_gridPt_between {P : Finset ℝ} (i : Fin (P.card - 1)) {y : ℝ} (hy : y ∈ P) :
    ¬ (segL P i < y ∧ y < segR P i) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, rfl⟩ := mem_iff_exists_gridPt.mp hy
  have hi1 : i.1 < r.1 := (gridPt_strictMono P).lt_iff_lt.mp h1
  have hi2 : r.1 < i.1 + 1 := (gridPt_strictMono P).lt_iff_lt.mp h2
  omega

private lemma iInf_segLine_at_mem {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hP : 2 ≤ P.card) (hPD : ∀ y ∈ P, y ∈ D)
    {y : ℝ} (hy : y ∈ P) :
    (⨅ j : Fin (P.card - 1), segLine φ P j y) = φ y := by
  obtain ⟨i, hi⟩ := exists_seg_mem hP (gridLeft_le_and_le_gridRight hP hy)
  rw [iInf_segLine_eq hconc hP hPD hi]
  have hnot := no_gridPt_between i hy
  rcases hi.1.eq_or_lt with heq | hlt
  · rw [← heq, segLine_left]
  · have heqR : y = segR P i := le_antisymm hi.2 (le_of_not_gt fun h => hnot ⟨hlt, h⟩)
    rw [heqR, segLine_right]

private lemma gridEnv_le {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hconc : ConcaveOn ℝ {x : ℝ | 0 < f x} (fun x => Real.log (f x)))
    {P : Finset ℝ} (hP : 2 ≤ P.card) (hPD : ∀ y ∈ P, y ∈ {x : ℝ | 0 < f x}) (x : ℝ) :
    gridEnv (fun y => Real.log (f y)) P hP x ≤ f x := by
  by_cases hx : x ∈ Icc (gridLeft P hP) (gridRight P hP)
  · rw [gridEnv, if_pos hx]
    obtain ⟨i, hi⟩ := exists_seg_mem hP hx
    rw [iInf_segLine_eq hconc hP hPD hi]
    have hxD : x ∈ {z : ℝ | 0 < f z} :=
      hconc.1.ordConnected.out (hPD _ (segL_mem P i)) (hPD _ (segR_mem P i)) hi
    have hlog := secant_ge_of_concave hconc (hPD _ (segL_mem P i)) (hPD _ (segR_mem P i))
      (segL_lt_segR P i) hi
    change segLine (fun y => Real.log (f y)) P i x ≤ Real.log (f x) at hlog
    calc Real.exp (segLine (fun y => Real.log (f y)) P i x)
        ≤ Real.exp (Real.log (f x)) := Real.exp_le_exp.mpr hlog
      _ = f x := Real.exp_log hxD
  · rw [gridEnv, if_neg hx]
    exact hf0 x

private lemma affine_le_on_Icc {m₁ b₁ m₂ b₂ a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (ha : m₁ * a + b₁ ≤ m₂ * a + b₂) (hb : m₁ * b + b₁ ≤ m₂ * b + b₂) :
    m₁ * x + b₁ ≤ m₂ * x + b₂ := by
  let t : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
    linarith
  have hxcomb : (1 - t) * a + t * b = x := by dsimp [t]; field_simp; ring
  have e1 : m₁ * x + b₁ = (1 - t) * (m₁ * a + b₁) + t * (m₁ * b + b₁) := by
    rw [← hxcomb]; ring
  have e2 : m₂ * x + b₂ = (1 - t) * (m₂ * a + b₂) + t * (m₂ * b + b₂) := by
    rw [← hxcomb]; ring
  rw [e1, e2]
  exact add_le_add (mul_le_mul_of_nonneg_left ha ht1) (mul_le_mul_of_nonneg_left hb ht0)

private lemma gridEnv_mono {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P Q : Finset ℝ} (hP : 2 ≤ P.card) (hQ : 2 ≤ Q.card)
    (hPQ : P ⊆ Q) (hQD : ∀ y ∈ Q, y ∈ D) (x : ℝ) :
    gridEnv φ P hP x ≤ gridEnv φ Q hQ x := by
  by_cases hx : x ∈ Icc (gridLeft P hP) (gridRight P hP)
  · have hPD : ∀ y ∈ P, y ∈ D := fun y hy => hQD y (hPQ hy)
    have hL_Q := gridLeft_le_and_le_gridRight hQ (hPQ (gridPt_mem P ⟨0, by omega⟩))
    have hR_Q := gridLeft_le_and_le_gridRight hQ (hPQ (gridPt_mem P ⟨P.card - 1, by omega⟩))
    have hxQ : x ∈ Icc (gridLeft Q hQ) (gridRight Q hQ) :=
      ⟨hL_Q.1.trans hx.1, hx.2.trans hR_Q.2⟩
    rw [gridEnv, if_pos hx, gridEnv, if_pos hxQ]
    apply Real.exp_le_exp.mpr
    obtain ⟨i, hi⟩ := exists_seg_mem hP hx
    by_cases hEndL : x = segL P i
    · rw [hEndL, iInf_segLine_at_mem hconc hP hPD (segL_mem P i),
        iInf_segLine_at_mem hconc hQ hQD (hPQ (segL_mem P i))]
    by_cases hEndR : x = segR P i
    · rw [hEndR, iInf_segLine_at_mem hconc hP hPD (segR_mem P i),
        iInf_segLine_at_mem hconc hQ hQD (hPQ (segR_mem P i))]
    have hx_open : segL P i < x ∧ x < segR P i :=
      ⟨lt_of_le_of_ne hi.1 (Ne.symm hEndL), lt_of_le_of_ne hi.2 hEndR⟩
    obtain ⟨j, hj⟩ := exists_seg_mem hQ hxQ
    have hL_le : segL P i ≤ segL Q j := by
      by_contra! hlt
      exact no_gridPt_between j (hPQ (segL_mem P i)) ⟨hlt, hx_open.1.trans_le hj.2⟩
    have hR_le : segR Q j ≤ segR P i := by
      by_contra! hlt
      exact no_gridPt_between j (hPQ (segR_mem P i)) ⟨hj.1.trans_lt hx_open.2, hlt⟩
    rw [iInf_segLine_eq hconc hP hPD hi, iInf_segLine_eq hconc hQ hQD hj]
    have ha : segLine φ P i (segL Q j) ≤ segLine φ Q j (segL Q j) := by
      rw [segLine_left]
      exact secant_ge_of_concave hconc (hPD _ (segL_mem P i)) (hPD _ (segR_mem P i))
        (segL_lt_segR P i) ⟨hL_le, (segL_lt_segR Q j).le.trans hR_le⟩
    have hb : segLine φ P i (segR Q j) ≤ segLine φ Q j (segR Q j) := by
      rw [segLine_right]
      exact secant_ge_of_concave hconc (hPD _ (segL_mem P i)) (hPD _ (segR_mem P i))
        (segL_lt_segR P i) ⟨hL_le.trans (segL_lt_segR Q j).le, hR_le⟩
    exact affine_le_on_Icc (segL_lt_segR Q j) hj ha hb
  · rw [gridEnv, if_neg hx]
    by_cases hxQ : x ∈ Icc (gridLeft Q hQ) (gridRight Q hQ)
    · rw [gridEnv, if_pos hxQ]; exact Real.exp_nonneg _
    · rw [gridEnv, if_neg hxQ]

private lemma gridEnv_ge_of_sandwich {D : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ D φ)
    {P : Finset ℝ} (hP : 2 ≤ P.card) (hPD : ∀ y ∈ P, y ∈ D)
    {y₁ y₂ x c : ℝ} (hy₁ : y₁ ∈ P) (hy₂ : y₂ ∈ P) (hx : x ∈ Icc y₁ y₂)
    (hc : ∀ z ∈ Icc y₁ y₂, c ≤ φ z) :
    Real.exp c ≤ gridEnv φ P hP x := by
  have hxP : x ∈ Icc (gridLeft P hP) (gridRight P hP) :=
    ⟨(gridLeft_le_and_le_gridRight hP hy₁).1.trans hx.1,
      hx.2.trans (gridLeft_le_and_le_gridRight hP hy₂).2⟩
  rw [gridEnv, if_pos hxP]
  apply Real.exp_le_exp.mpr
  by_cases h1 : x = y₁
  · rw [h1, iInf_segLine_at_mem hconc hP hPD hy₁]
    exact hc y₁ ⟨le_rfl, hx.1.trans hx.2⟩
  by_cases h2 : x = y₂
  · rw [h2, iInf_segLine_at_mem hconc hP hPD hy₂]
    exact hc y₂ ⟨hx.1.trans hx.2, le_rfl⟩
  have hx_open : y₁ < x ∧ x < y₂ :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩
  obtain ⟨i, hi⟩ := exists_seg_mem hP hxP
  have hy₁_le : y₁ ≤ segL P i := by
    by_contra! hlt
    exact no_gridPt_between i hy₁ ⟨hlt, hx_open.1.trans_le hi.2⟩
  have hy₂_ge : segR P i ≤ y₂ := by
    by_contra! hlt
    exact no_gridPt_between i hy₂ ⟨hi.1.trans_lt hx_open.2, hlt⟩
  rw [iInf_segLine_eq hconc hP hPD hi]
  have ha : (0 : ℝ) * segL P i + c ≤ segLine φ P i (segL P i) := by
    rw [zero_mul, zero_add, segLine_left]
    exact hc _ ⟨hy₁_le, (segL_lt_segR P i).le.trans hy₂_ge⟩
  have hb : (0 : ℝ) * segR P i + c ≤ segLine φ P i (segR P i) := by
    rw [zero_mul, zero_add, segLine_right]
    exact hc _ ⟨hy₁_le.trans (segL_lt_segR P i).le, hy₂_ge⟩
  simpa [segLine] using affine_le_on_Icc (segL_lt_segR P i) hi ha hb

/-! ## Part C: Dyadic Grids and Main Approximation -/

theorem main_aux : OMA.R_mo_387490_R1.H2 := by
  classical
  intro f hf
  let D : Set ℝ := {x : ℝ | 0 < f x}
  let U : Set ℝ := interior D
  let φ : ℝ → ℝ := fun x => Real.log (f x)
  have hconc : ConcaveOn ℝ D φ := LogConcaveTail.log_density_concave f hf.2.2.1
  have hae := LogConcaveTail.ae_interior_or_zero hf.2.2.1 hf.2.1
  have hU_ne : U.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have hf0 : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (f x) = 0 := by
      filter_upwards [hae] with x hx
      rcases hx with hU | hzero
      · change x ∈ U at hU
        rw [hEmp] at hU
        exact False.elim hU
      · simp [hzero]
    have hmass : (∫⁻ x, ENNReal.ofReal (f x)) = 0 := by
      rw [lintegral_congr_ae hf0, lintegral_zero]
    rw [hf.2.2.2] at hmass
    exact one_ne_zero hmass
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hball_U : Metric.ball x₀ r ⊆ U := interior_maximal hball Metric.isOpen_ball
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hIcc_U : Icc (x₀ - r₀) (x₀ + r₀) ⊆ U := fun y hy => hball_U <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [r₀] at hy
    constructor <;> linarith [hy.1, hy.2]
  let step : ℕ → ℝ := fun n => r₀ / (2 : ℝ) ^ n
  have hstep_pos (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  let dyadicGrid : ℕ → Finset ℝ := fun n =>
    ((Finset.Icc (-((n + 1 : ℤ) * 2 ^ n)) ((n + 1 : ℤ) * 2 ^ n)).image
      (fun k : ℤ => x₀ + (k : ℝ) * step n)).filter (· ∈ U)
  have hgrid_sub_U : ∀ n y, y ∈ dyadicGrid n → y ∈ U := fun n y hy =>
    (Finset.mem_filter.mp hy).2
  have hgrid_sub_D : ∀ n y, y ∈ dyadicGrid n → y ∈ D := fun n y hy =>
    interior_subset (hgrid_sub_U n y hy)
  have hgrid_card : ∀ n, 2 ≤ (dyadicGrid n).card := by
    intro n
    have hmem_neg : x₀ - r₀ ∈ dyadicGrid n := by
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨-((2 : ℤ) ^ n), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
        hIcc_U ⟨le_rfl, by linarith⟩⟩
      · have : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
        nlinarith
      · have : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
        nlinarith
      · dsimp only [step]
        push_cast
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
        ring
    have hmem_pos : x₀ + r₀ ∈ dyadicGrid n := by
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨(2 : ℤ) ^ n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
        hIcc_U ⟨by linarith, le_rfl⟩⟩
      · have : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
        nlinarith
      · have : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
        nlinarith
      · dsimp only [step]
        push_cast
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
    have hne : x₀ - r₀ ≠ x₀ + r₀ := by linarith
    have hsub : ({x₀ - r₀, x₀ + r₀} : Finset ℝ) ⊆ dyadicGrid n := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hmem_neg
      · rw [Finset.mem_singleton.mp hz']; exact hmem_pos
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hgrid_mono : Monotone dyadicGrid := by
    refine monotone_nat_of_le_succ fun n y hy => ?_
    rw [Finset.mem_filter, Finset.mem_image] at hy ⊢
    obtain ⟨⟨k, hkIcc, hky⟩, hyU⟩ := hy
    rw [Finset.mem_Icc] at hkIcc
    refine ⟨⟨2 * k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hyU⟩
    · have : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [hkIcc.1]
    · have : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [hkIcc.2]
    · dsimp only [step] at hky ⊢
      rw [← hky]
      push_cast
      rw [pow_succ]
      ring
  let g : ℕ → ℝ → ℝ := fun n x => gridEnv φ (dyadicGrid n) (hgrid_card n) x
  refine ⟨g, fun x => monotone_nat_of_le_succ fun n => ?_, fun n x => ?_, ?_, fun n => ?_⟩
  · exact gridEnv_mono hconc (hgrid_card n) (hgrid_card (n + 1))
      (hgrid_mono (Nat.le_succ n)) (hgrid_sub_D (n + 1)) x
  · exact gridEnv_le hf.2.1 hconc (hgrid_card n) (hgrid_sub_D n) x
  · filter_upwards [hae] with x hx
    rcases hx with hxU | hzero
    · apply le_antisymm
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (gridEnv_le hf.2.1 hconc (hgrid_card n) (hgrid_sub_D n) x)
      · have hxD : x ∈ D := interior_subset hxU
        obtain ⟨δ₁, hδ₁, hballx⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxU)
        have hballx_U : Metric.ball x δ₁ ⊆ U := interior_maximal hballx Metric.isOpen_ball
        let δ : ℝ := δ₁ / 2
        have hδ : 0 < δ := half_pos hδ₁
        have hxIccU : Icc (x - δ) (x + δ) ⊆ U := fun y hy => hballx_U <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp only [δ] at hy
          constructor <;> linarith [hy.1, hy.2]
        have hxIccD : Icc (x - δ) (x + δ) ⊆ D := hxIccU.trans interior_subset
        have heps : ∀ ε : ℝ, 0 < ε →
            ENNReal.ofReal (Real.exp (φ x - ε)) ≤ ⨆ n, ENNReal.ofReal (g n x) := by
          intro ε hε
          obtain ⟨r₁, hr₁, hr₁δ, hlow⟩ := concave_lower_semicont hconc hδ hxIccD hε
          obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * r₀ / r₁) (|x - x₀| / r₀ + 2))
          have hn_r : 2 * r₀ / r₁ < (n : ℝ) := (le_max_left _ _).trans_lt hn
          have hn_x : |x - x₀| / r₀ + 2 < (n : ℝ) := (le_max_right _ _).trans_lt hn
          have hpow_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have hstep_lt : step n < r₁ / 2 := by
            have h2n : 2 * r₀ / r₁ < (2 : ℝ) ^ n := hn_r.trans hpow_gt
            have hmul : 2 * r₀ < (2 : ℝ) ^ n * r₁ := (div_lt_iff₀ hr₁).mp h2n
            dsimp only [step]
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
          let k : ℤ := ⌊(x - x₀) / step n⌋
          let y₁ : ℝ := x₀ + (k : ℝ) * step n
          let y₂ : ℝ := x₀ + ((k + 1 : ℤ) : ℝ) * step n
          have hy₁_le : y₁ ≤ x := by
            have hfl := Int.floor_le ((x - x₀) / step n)
            have hmul := mul_le_mul_of_nonneg_right hfl (hstep_pos n).le
            rw [div_mul_cancel₀ _ (hstep_pos n).ne'] at hmul
            dsimp only [y₁, k]
            linarith
          have hx_le_y₂ : x ≤ y₂ := by
            have hfl := (Int.lt_floor_add_one ((x - x₀) / step n)).le
            have hmul := mul_le_mul_of_nonneg_right hfl (hstep_pos n).le
            rw [div_mul_cancel₀ _ (hstep_pos n).ne'] at hmul
            dsimp only [y₂, k]
            push_cast
            linarith
          have hy_diff : y₂ - y₁ = step n := by
            dsimp only [y₁, y₂]; push_cast; ring
          have hyIcc_r₁ : Icc y₁ y₂ ⊆ Icc (x - r₁) (x + r₁) := fun z hz =>
            ⟨by linarith [hz.1, hy_diff, hstep_lt, hx_le_y₂],
             by linarith [hz.2, hy_diff, hstep_lt, hy₁_le]⟩
          have hyIcc_r₁_sub_U : Icc y₁ y₂ ⊆ U :=
            hyIcc_r₁.trans ((Icc_subset_Icc (by linarith) (by linarith)).trans hxIccU)
          have hq_abs : |(x - x₀) / step n| ≤ (|x - x₀| / r₀) * (2 : ℝ) ^ n := by
            have heq : (x - x₀) / step n = ((x - x₀) / r₀) * (2 : ℝ) ^ n := by
              dsimp only [step]
              have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
              field_simp
            rw [heq, abs_mul, abs_div, abs_of_pos hr₀, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          have hk_bound_real : |((x - x₀) / step n)| + 1 < ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have h2 : |x - x₀| / r₀ + 1 < (n : ℝ) + 1 := by linarith
            calc |(x - x₀) / step n| + 1 ≤ (|x - x₀| / r₀) * (2 : ℝ) ^ n + 1 * (2 : ℝ) ^ n :=
                  add_le_add hq_abs (by linarith)
              _ = (|x - x₀| / r₀ + 1) * (2 : ℝ) ^ n := by ring
              _ < ((n : ℝ) + 1) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right h2 (by positivity)
          have hk_upper : (k : ℝ) + 1 < ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
            have hfl := Int.floor_le ((x - x₀) / step n)
            have habs := le_abs_self ((x - x₀) / step n)
            dsimp only [k]
            linarith
          have hk_lower : -(((n : ℝ) + 1) * (2 : ℝ) ^ n) < (k : ℝ) := by
            have hfl := Int.lt_floor_add_one ((x - x₀) / step n)
            have habs := neg_abs_le ((x - x₀) / step n)
            dsimp only [k]
            linarith
          have hk_upper_int : k + 1 ≤ (n + 1 : ℤ) * 2 ^ n := by
            have hlt : ((k + 1 : ℤ) : ℝ) < (((n + 1 : ℤ) * 2 ^ n : ℤ) : ℝ) := by
              push_cast; exact hk_upper
            exact (Int.cast_lt (R := ℝ)).mp hlt |>.le
          have hk_lower_int : -((n + 1 : ℤ) * 2 ^ n) ≤ k := by
            have hlt : ((-((n + 1 : ℤ) * 2 ^ n) : ℤ) : ℝ) < (k : ℝ) := by
              push_cast; exact hk_lower
            exact (Int.cast_lt (R := ℝ)).mp hlt |>.le
          have hy₁_mem : y₁ ∈ dyadicGrid n := by
            rw [Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨k, Finset.mem_Icc.mpr ⟨hk_lower_int, by omega⟩, rfl⟩,
              hyIcc_r₁_sub_U ⟨le_rfl, hy₁_le.trans hx_le_y₂⟩⟩
          have hy₂_mem : y₂ ∈ dyadicGrid n := by
            rw [Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hk_upper_int⟩, rfl⟩,
              hyIcc_r₁_sub_U ⟨hy₁_le.trans hx_le_y₂, le_rfl⟩⟩
          have hge : Real.exp (φ x - ε) ≤ g n x :=
            gridEnv_ge_of_sandwich hconc (hgrid_card n) (hgrid_sub_D n) hy₁_mem hy₂_mem
              ⟨hy₁_le, hx_le_y₂⟩ fun z hz => (hlow z (hyIcc_r₁ hz)).le
          exact (ENNReal.ofReal_le_ofReal hge).trans (le_iSup (fun m => ENNReal.ofReal (g m x)) n)
        have hcont : ContinuousAt (fun ε : ℝ => ENNReal.ofReal (Real.exp (φ x - ε))) 0 :=
          (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.sub continuous_id))).continuousAt
        have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (φ x - ε))) (𝓝[>] 0)
            (𝓝 (ENNReal.ofReal (f x))) := by
          have h0 : ENNReal.ofReal (Real.exp (φ x - 0)) = ENNReal.ofReal (f x) := by
            rw [sub_zero]
            dsimp only [φ]
            rw [Real.exp_log hxD]
          rw [← h0]
          exact hcont.continuousWithinAt
        exact le_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => heps ε hε)
    · have hf_le : ∀ n, ENNReal.ofReal (g n x) = 0 := fun n => by
        have hle := gridEnv_le hf.2.1 hconc (hgrid_card n) (hgrid_sub_D n) x
        rw [hzero] at hle
        exact ENNReal.ofReal_eq_zero.mpr hle
      simp [hf_le, hzero]
  · refine ⟨gridLeft (dyadicGrid n) (hgrid_card n),
      gridRight (dyadicGrid n) (hgrid_card n),
      Fin ((dyadicGrid n).card - 1), inferInstance, ⟨⟨0, by have := hgrid_card n; omega⟩⟩,
      segSlope φ (dyadicGrid n), segIntercept φ (dyadicGrid n),
      gridLeft_lt_gridRight (dyadicGrid n) (hgrid_card n), fun _ => rfl⟩

end OMA.P_mo_387490_R1_H2

theorem OMA.solution : OMA.R_mo_387490_R1.H2 :=
  OMA.P_mo_387490_R1_H2.main_aux
