import OMAReductions.R_mo_314983_R2

namespace OMA.P_mo_314983_R2_H2

open OMA.S_mo_314983

private noncomputable def pos (a : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)

private def ori (a b c : Fin 2 → ℤ) : ℚ :=
  ((b 0 : ℚ) - a 0) * ((c 1 : ℚ) - a 1) - ((b 1 : ℚ) - a 1) * ((c 0 : ℚ) - a 0)

private def gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
  (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0

private def inside (x z : ℚ) : Prop :=
  (0 < x ∧ x < z) ∨ (z < x ∧ x < 0)

private def meet {n : ℕ} (a : Fin n → Fin 2 → ℤ) (i j k l : Fin n) : Prop :=
  let z := ((a j 0 : ℚ) - a i 0) * ((a l 1 : ℚ) - a k 1) -
    ((a j 1 : ℚ) - a i 1) * ((a l 0 : ℚ) - a k 0)
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ inside (ori (a i) (a k) (a l)) z ∧ inside (ori (a i) (a k) (a j)) z

private def valid {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin 2 → ℤ) : Prop :=
  gen a ∧ ∀ i j k l u v, G.Adj i j → G.Adj k l → G.Adj u v →
    meet a i j k l → meet a i j u v → s(k, l) = s(u, v)

private lemma pos_apply (a : Fin 2 → ℤ) (c : Fin 2) :
    pos a c = ((a c : ℚ) : ℝ) := rfl

private lemma inside_iff_div {x z : ℚ} :
    inside x z ↔ z ≠ 0 ∧ 0 < x / z ∧ x / z < 1 := by
  constructor
  · rintro (⟨hx0, hxz⟩ | ⟨hzx, hx0⟩)
    · have hz : 0 < z := hx0.trans hxz
      exact ⟨hz.ne', div_pos hx0 hz, (div_lt_one hz).mpr hxz⟩
    · have hz : z < 0 := hzx.trans hx0
      exact ⟨hz.ne, div_pos_of_neg_of_neg hx0 hz, (div_lt_one_of_neg hz).mpr hzx⟩
  · rintro ⟨hz, h0, h1⟩
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · rcases div_pos_iff.mp h0 with ⟨_, hzpos⟩ | ⟨hx0, _⟩
      · exfalso; linarith
      · exact Or.inr ⟨(div_lt_one_of_neg hneg).mp h1, hx0⟩
    · rcases div_pos_iff.mp h0 with ⟨hx0, _⟩ | ⟨_, hzneg⟩
      · exact Or.inl ⟨hx0, (div_lt_one hpos).mp h1⟩
      · exfalso; linarith

private lemma pos_injective_of_gen {n : ℕ} {B : Fin n → Fin 2 → ℤ} (hgen : gen B) :
    Function.Injective (pos ∘ B) := by
  intro i j hij
  by_contra hne
  have h0 := congrArg (fun p : Plane => p 0) hij
  simp only [Function.comp_apply, pos_apply] at h0
  exact hgen.1 i j hne (Rat.cast_injective h0)

private lemma disjoint_edgeInterior_range_of_gen {n : ℕ} {B : Fin n → Fin 2 → ℤ}
    (hgen : gen B) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (openSegment ℝ (pos (B i)) (pos (B j))) (Set.range (pos ∘ B)) := by
  rw [Set.disjoint_left]
  rintro q ⟨a, b, ha, hb, hab, hq⟩ ⟨k, hk⟩
  have hq0 := congrArg (fun p : Plane => p 0) (hq.trans hk.symm)
  have hq1 := congrArg (fun p : Plane => p 1) (hq.trans hk.symm)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply, pos_apply] at hq0 hq1
  push_cast at hq0 hq1
  have hb0 : b * ((B j 0 : ℝ) - (B i 0 : ℝ)) = (B k 0 : ℝ) - (B i 0 : ℝ) := by
    linear_combination hq0 - (B i 0 : ℝ) * hab
  have hb1 : b * ((B j 1 : ℝ) - (B i 1 : ℝ)) = (B k 1 : ℝ) - (B i 1 : ℝ) := by
    linear_combination hq1 - (B i 1 : ℝ) * hab
  have hik : i ≠ k := by
    rintro rfl
    rw [sub_self, mul_eq_zero] at hb0
    rcases hb0 with rfl | hj0
    · exact hb.ne' rfl
    · apply hgen.1 i j hij
      exact_mod_cast (sub_eq_zero.mp hj0).symm
  have hjk : j ≠ k := by
    rintro rfl
    have ha0 : a * ((B i 0 : ℝ) - (B j 0 : ℝ)) = 0 := by
      linear_combination hq0 - (B j 0 : ℝ) * hab
    rcases mul_eq_zero.mp ha0 with rfl | hi0
    · exact ha.ne' rfl
    · apply hgen.1 i j hij
      exact_mod_cast sub_eq_zero.mp hi0
  have horiR : ((ori (B i) (B j) (B k) : ℚ) : ℝ) = 0 := by
    unfold ori
    push_cast
    linear_combination ((B j 1 : ℝ) - (B i 1 : ℝ)) * hb0 -
      ((B j 0 : ℝ) - (B i 0 : ℝ)) * hb1
  exact hgen.2 i j k hij hik hjk (Rat.cast_eq_zero.mp horiR)

private lemma not_inter_of_shared_endpoint {n : ℕ} {B : Fin n → Fin 2 → ℤ}
    (hgen : gen B) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ (openSegment ℝ (pos (B i)) (pos (B j)) ∩
        openSegment ℝ (pos (B i)) (pos (B l))).Nonempty := by
  rintro ⟨q, ⟨a₁, b₁, _ha₁, hb₁, hab₁, hq₁⟩, ⟨a₂, b₂, _ha₂, _hb₂, hab₂, hq₂⟩⟩
  have hc0 := congrArg (fun p : Plane => p 0) (hq₁.trans hq₂.symm)
  have hc1 := congrArg (fun p : Plane => p 1) (hq₁.trans hq₂.symm)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos_apply] at hc0 hc1
  push_cast at hc0 hc1
  have hdiff0 : b₁ * ((B j 0 : ℝ) - (B i 0 : ℝ)) = b₂ * ((B l 0 : ℝ) - (B i 0 : ℝ)) := by
    linear_combination hc0 - (B i 0 : ℝ) * (hab₁ - hab₂)
  have hdiff1 : b₁ * ((B j 1 : ℝ) - (B i 1 : ℝ)) = b₂ * ((B l 1 : ℝ) - (B i 1 : ℝ)) := by
    linear_combination hc1 - (B i 1 : ℝ) * (hab₁ - hab₂)
  have horiR : b₁ * ((ori (B i) (B j) (B l) : ℚ) : ℝ) = 0 := by
    unfold ori
    push_cast
    linear_combination ((B l 1 : ℝ) - (B i 1 : ℝ)) * hdiff0 -
      ((B l 0 : ℝ) - (B i 0 : ℝ)) * hdiff1
  rcases mul_eq_zero.mp horiR with h0 | h0
  · exact hb₁.ne' h0
  · exact hgen.2 i j l hij hil hjl (Rat.cast_eq_zero.mp h0)

private lemma meet_iff_inter {n : ℕ} {B : Fin n → Fin 2 → ℤ} (hgen : gen B)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    meet B i j k l ↔
      s(k, l) ≠ s(i, j) ∧
        (openSegment ℝ (pos (B i)) (pos (B j)) ∩
          openSegment ℝ (pos (B k)) (pos (B l))).Nonempty := by
  let z : ℚ := ((B j 0 : ℚ) - B i 0) * ((B l 1 : ℚ) - B k 1) -
    ((B j 1 : ℚ) - B i 1) * ((B l 0 : ℚ) - B k 0)
  constructor
  · rintro ⟨hik, hil, hjk, hjl, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hik rfl
      · exact hil rfl
    · obtain ⟨hz, ht0, ht1⟩ := inside_iff_div.mp h1
      obtain ⟨_, hs0, hs1⟩ := inside_iff_div.mp h2
      let t : ℚ := ori (B i) (B k) (B l) / z
      let s : ℚ := ori (B i) (B k) (B j) / z
      have ht0R : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht0
      have ht1R : (t : ℝ) < 1 := by simpa only [Rat.cast_one] using Rat.cast_lt.mpr ht1
      have hs0R : (0 : ℝ) < (s : ℝ) := Rat.cast_pos.mpr hs0
      have hs1R : (s : ℝ) < 1 := by simpa only [Rat.cast_one] using Rat.cast_lt.mpr hs1
      let q : Plane := (1 - (t : ℝ)) • pos (B i) + (t : ℝ) • pos (B j)
      refine ⟨q, ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1R, ht0R,
        sub_add_cancel 1 _, rfl⟩, ?_⟩
      refine ⟨1 - (s : ℝ), (s : ℝ), sub_pos.mpr hs1R, hs0R,
        sub_add_cancel 1 _, ?_⟩
      apply PiLp.ext
      intro c
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos_apply]
      have hcoord : (1 - s) * (B k c : ℚ) + s * (B l c : ℚ) =
          (1 - t) * (B i c : ℚ) + t * (B j c : ℚ) := by
        have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [left; right] <;> rfl
        dsimp only [t, s, ori, z]
        rcases hc with rfl | rfl <;> (field_simp [hz]; ring)
      exact_mod_cast hcoord
  · rintro ⟨hne, ⟨q, hq1, hq2⟩⟩
    have hik : i ≠ k := by
      intro heq
      subst heq
      have hjl : j ≠ l := by
        intro hjle
        subst hjle
        exact hne rfl
      exact not_inter_of_shared_endpoint hgen hij hkl hjl ⟨q, hq1, hq2⟩
    have hil : i ≠ l := by
      intro heq
      subst heq
      have hjk : j ≠ k := by
        intro hjke
        subst hjke
        exact hne (Sym2.eq_swap)
      have hq2' : q ∈ openSegment ℝ (pos (B i)) (pos (B k)) := by
        rwa [openSegment_symm]
      exact not_inter_of_shared_endpoint hgen hij hkl.symm hjk ⟨q, hq1, hq2'⟩
    have hjk : j ≠ k := by
      intro heq
      subst heq
      have hil' : j ≠ l := hkl
      have hq1' : q ∈ openSegment ℝ (pos (B j)) (pos (B i)) := by
        rwa [openSegment_symm]
      exact not_inter_of_shared_endpoint hgen hij.symm hil' hil ⟨q, hq1', hq2⟩
    have hjl : j ≠ l := by
      intro heq
      subst heq
      have hq1' : q ∈ openSegment ℝ (pos (B j)) (pos (B i)) := by
        rwa [openSegment_symm]
      have hq2' : q ∈ openSegment ℝ (pos (B j)) (pos (B k)) := by
        rwa [openSegment_symm]
      exact not_inter_of_shared_endpoint hgen hij.symm hkl.symm hik ⟨q, hq1', hq2'⟩
    rcases hq1 with ⟨a₁, b₁, ha₁, hb₁, hab₁, hq₁⟩
    rcases hq2 with ⟨a₂, b₂, ha₂, hb₂, hab₂, hq₂⟩
    have hc0 := congrArg (fun p : Plane => p 0) (hq₁.trans hq₂.symm)
    have hc1 := congrArg (fun p : Plane => p 1) (hq₁.trans hq₂.symm)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos_apply] at hc0 hc1
    push_cast at hc0 hc1
    have hsys0 : b₁ * ((B j 0 : ℝ) - (B i 0 : ℝ)) - b₂ * ((B l 0 : ℝ) - (B k 0 : ℝ)) =
        (B k 0 : ℝ) - (B i 0 : ℝ) := by
      linear_combination hc0 - (B i 0 : ℝ) * hab₁ + (B k 0 : ℝ) * hab₂
    have hsys1 : b₁ * ((B j 1 : ℝ) - (B i 1 : ℝ)) - b₂ * ((B l 1 : ℝ) - (B k 1 : ℝ)) =
        (B k 1 : ℝ) - (B i 1 : ℝ) := by
      linear_combination hc1 - (B i 1 : ℝ) * hab₁ + (B k 1 : ℝ) * hab₂
    have heq1 : b₁ * (z : ℝ) = ((ori (B i) (B k) (B l) : ℚ) : ℝ) := by
      unfold ori
      dsimp only [z]
      push_cast
      linear_combination ((B l 1 : ℝ) - (B k 1 : ℝ)) * hsys0 -
        ((B l 0 : ℝ) - (B k 0 : ℝ)) * hsys1
    have heq2 : b₂ * (z : ℝ) = ((ori (B i) (B k) (B j) : ℚ) : ℝ) := by
      unfold ori
      dsimp only [z]
      push_cast
      linear_combination ((B j 1 : ℝ) - (B i 1 : ℝ)) * hsys0 -
        ((B j 0 : ℝ) - (B i 0 : ℝ)) * hsys1
    have hz : z ≠ 0 := by
      intro hz0
      rw [hz0, Rat.cast_zero, mul_zero] at heq2
      exact hgen.2 i k j hik hij hjk.symm (Rat.cast_eq_zero.mp heq2.symm)
    have hb₁_lt : b₁ < 1 := by linarith
    have hb₂_lt : b₂ < 1 := by linarith
    refine ⟨hik, hil, hjk, hjl, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hz with hneg | hpos
      · have hnegR : (z : ℝ) < 0 := Rat.cast_lt_zero.mpr hneg
        have hl1 : (z : ℝ) < b₁ * (z : ℝ) := by nlinarith
        have hl2 : b₁ * (z : ℝ) < 0 := by nlinarith
        rw [heq1] at hl1 hl2
        exact Or.inr ⟨Rat.cast_lt.mp hl1, Rat.cast_lt_zero.mp hl2⟩
      · have hposR : (0 : ℝ) < (z : ℝ) := Rat.cast_pos.mpr hpos
        have hl1 : 0 < b₁ * (z : ℝ) := by nlinarith
        have hl2 : b₁ * (z : ℝ) < (z : ℝ) := by nlinarith
        rw [heq1] at hl1 hl2
        exact Or.inl ⟨Rat.cast_pos.mp hl1, Rat.cast_lt.mp hl2⟩
    · rcases lt_or_gt_of_ne hz with hneg | hpos
      · have hnegR : (z : ℝ) < 0 := Rat.cast_lt_zero.mpr hneg
        have hl1 : (z : ℝ) < b₂ * (z : ℝ) := by nlinarith
        have hl2 : b₂ * (z : ℝ) < 0 := by nlinarith
        rw [heq2] at hl1 hl2
        exact Or.inr ⟨Rat.cast_lt.mp hl1, Rat.cast_lt_zero.mp hl2⟩
      · have hposR : (0 : ℝ) < (z : ℝ) := Rat.cast_pos.mpr hpos
        have hl1 : 0 < b₂ * (z : ℝ) := by nlinarith
        have hl2 : b₂ * (z : ℝ) < (z : ℝ) := by nlinarith
        rw [heq2] at hl1 hl2
        exact Or.inl ⟨Rat.cast_pos.mp hl1, Rat.cast_lt.mp hl2⟩

end OMA.P_mo_314983_R2_H2

theorem OMA.solution : OMA.R_mo_314983_R2.H2 := by
  intro n G B
  dsimp only
  change OMA.P_mo_314983_R2_H2.valid G B ↔
    OMA.P_mo_314983_R2_H2.gen B ∧ OMA.S_mo_314983.IsOnePlaneDrawing G (OMA.P_mo_314983_R2_H2.pos ∘ B)
  constructor
  · rintro ⟨hgen, hvalid⟩
    refine ⟨hgen, OMA.P_mo_314983_R2_H2.pos_injective_of_gen hgen, ?_⟩
    intro e he
    refine Sym2.ind (fun i j hij => ?_) e he
    have hij_ne : i ≠ j := hij.ne
    refine ⟨OMA.P_mo_314983_R2_H2.disjoint_edgeInterior_range_of_gen hgen hij_ne, ?_⟩
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro f₁ hf₁ f₂ hf₂
    rcases hf₁ with ⟨hf₁E, hf₁ne, hf₁int⟩
    rcases hf₂ with ⟨hf₂E, hf₂ne, hf₂int⟩
    revert hf₁E hf₁ne hf₁int
    refine Sym2.ind (fun k l hklE hklne hklint => ?_) f₁
    revert hf₂E hf₂ne hf₂int
    refine Sym2.ind (fun u v huvE huvne huvint => ?_) f₂
    have hm1 : OMA.P_mo_314983_R2_H2.meet B i j k l :=
      (OMA.P_mo_314983_R2_H2.meet_iff_inter hgen hij_ne hklE.ne).2 ⟨hklne, hklint⟩
    have hm2 : OMA.P_mo_314983_R2_H2.meet B i j u v :=
      (OMA.P_mo_314983_R2_H2.meet_iff_inter hgen hij_ne huvE.ne).2 ⟨huvne, huvint⟩
    exact hvalid i j k l u v hij hklE huvE hm1 hm2
  · rintro ⟨hgen, _hinj, hdraw⟩
    refine ⟨hgen, ?_⟩
    intro i j k l u v hij hkl huv hm1 hm2
    have hcross := (hdraw s(i, j) hij).2
    rw [Set.ncard_le_one (Set.toFinite _)] at hcross
    have hc1 := (OMA.P_mo_314983_R2_H2.meet_iff_inter hgen hij.ne hkl.ne).1 hm1
    have hc2 := (OMA.P_mo_314983_R2_H2.meet_iff_inter hgen hij.ne huv.ne).1 hm2
    exact hcross s(k, l) ⟨hkl, hc1.1, hc1.2⟩ s(u, v) ⟨huv, hc2.1, hc2.2⟩
