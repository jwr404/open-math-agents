import OMAReductions.R_mo_512244_R1

namespace OMA.P_mo_512244_R1_H1

open Function OMA.S_mo_512244 OMA.R_mo_512244_R1

private theorem square_mul_iff {p : ℕ} [Fact p.Prime] {c x : ZMod p}
    (hc : c ≠ 0) (hs : IsSquare c) : IsSquare (c * x) ↔ IsSquare x := by
  refine ⟨fun h ↦ ?_, hs.mul⟩
  have hdiv := h.div hs
  rw [mul_comm, mul_div_cancel_right₀ _ hc] at hdiv
  exact hdiv

private theorem square_nonsquare_mul_iff {p : ℕ} [Fact p.Prime] {c x : ZMod p}
    (hc : ¬ IsSquare c) (hx : x ≠ 0) : IsSquare (c * x) ↔ ¬ IsSquare x := by
  have hc0 : c ≠ 0 := fun h ↦ hc (h.symm ▸ IsSquare.zero)
  have hcp : c ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p hc0).resolve_left
      (fun h ↦ hc ((ZMod.euler_criterion p hc0).mpr h))
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro he
    exact hc ((ZMod.euler_criterion p hc0).mpr (hcp.trans he))
  rw [ZMod.euler_criterion p (mul_ne_zero hc0 hx), ZMod.euler_criterion p hx, mul_pow, hcp]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with he | he <;> simp [he, hne]

private theorem exists_nonsquare {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ u : ZMod p, ¬ IsSquare u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨(g : ZMod p), fun hs ↦ ?_⟩
  have hOrder : orderOf (g : ZMod p) = p - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units]
  have hd := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p g.ne_zero).mp hs)
  rw [hOrder] at hd
  have hle := Nat.le_of_dvd (by omega : 0 < p / 2) hd
  omega

private theorem quadraticMap_zero {p : ℕ} (a b : ZMod p) :
    quadraticMap a b 0 = 0 := by
  classical
  simp [quadraticMap]

private theorem quadraticMap_of_isSquare {p : ℕ} {a b x : ZMod p} (hx : IsSquare x) :
    quadraticMap a b x = a * x := by
  classical
  simp [quadraticMap, hx]

private theorem quadraticMap_of_not_isSquare {p : ℕ} {a b x : ZMod p} (hx : ¬ IsSquare x) :
    quadraticMap a b x = b * x := by
  classical
  simp [quadraticMap, hx]

private theorem cycle_iff_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    hasCycleType (quadraticMap a b) ↔ orderOf (a * b) = (p - 1) / 2 := by
  let f : ZMod p → ZMod p := quadraticMap a b
  have ha0 : a ≠ 0 := fun h ↦ ha (h.symm ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h ↦ hb (h.symm ▸ IsSquare.zero)
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hab_sq : IsSquare (a * b) := (square_nonsquare_mul_iff ha hb0).mpr hb
  have hinj : Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · exact hx0.trans hy0.symm
      · exfalso
        rw [hx0, quadraticMap_zero] at hxy
        by_cases hy : IsSquare y
        · rw [quadraticMap_of_isSquare hy] at hxy
          exact mul_ne_zero ha0 hy0 hxy.symm
        · rw [quadraticMap_of_not_isSquare hy] at hxy
          exact mul_ne_zero hb0 hy0 hxy.symm
    · by_cases hy0 : y = 0
      · exfalso
        rw [hy0, quadraticMap_zero] at hxy
        by_cases hx : IsSquare x
        · rw [quadraticMap_of_isSquare hx] at hxy
          exact mul_ne_zero ha0 hx0 hxy
        · rw [quadraticMap_of_not_isSquare hx] at hxy
          exact mul_ne_zero hb0 hx0 hxy
      · by_cases hx : IsSquare x <;> by_cases hy : IsSquare y
        · rw [quadraticMap_of_isSquare hx, quadraticMap_of_isSquare hy] at hxy
          exact mul_left_cancel₀ ha0 hxy
        · exfalso
          rw [quadraticMap_of_isSquare hx, quadraticMap_of_not_isSquare hy] at hxy
          have hfx_not : ¬ IsSquare (a * x) :=
            fun h ↦ ((square_nonsquare_mul_iff ha hx0).mp h) hx
          have hfy_sq : IsSquare (b * y) := (square_nonsquare_mul_iff hb hy0).mpr hy
          exact hfx_not (hxy ▸ hfy_sq)
        · exfalso
          rw [quadraticMap_of_not_isSquare hx, quadraticMap_of_isSquare hy] at hxy
          have hfx_sq : IsSquare (b * x) := (square_nonsquare_mul_iff hb hx0).mpr hx
          have hfy_not : ¬ IsSquare (a * y) :=
            fun h ↦ ((square_nonsquare_mul_iff ha hy0).mp h) hy
          exact hfy_not (hxy.symm ▸ hfx_sq)
        · rw [quadraticMap_of_not_isSquare hx, quadraticMap_of_not_isSquare hy] at hxy
          exact mul_left_cancel₀ hb0 hxy
  have hbij : Bijective f := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hiter : ∀ n : ℕ, f^[2 * n] 1 = (a * b) ^ n ∧ f^[2 * n + 1] 1 = a * (a * b) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp [f, quadraticMap_of_isSquare (IsSquare.one : IsSquare (1 : ZMod p))]
    | succ n ih =>
      have hnot : ¬ IsSquare (a * (a * b) ^ n) :=
        fun h ↦ ((square_nonsquare_mul_iff ha (pow_ne_zero n hab0)).mp h) (hab_sq.pow n)
      have heven : f^[2 * (n + 1)] 1 = (a * b) ^ (n + 1) := by
        rw [show 2 * (n + 1) = 1 + (2 * n + 1) by omega, iterate_add_apply, iterate_one, ih.2]
        dsimp only [f]
        rw [quadraticMap_of_not_isSquare hnot]
        ring
      refine ⟨heven, ?_⟩
      rw [show 2 * (n + 1) + 1 = 1 + 2 * (n + 1) by omega, iterate_add_apply, iterate_one, heven]
      exact quadraticMap_of_isSquare (hab_sq.pow (n + 1))
  have hper_iff : ∀ k : ℕ, f^[k] 1 = 1 ↔ 2 * orderOf (a * b) ∣ k := by
    intro k
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [show n + n = 2 * n by omega, (hiter n).1, ← orderOf_dvd_iff_pow_eq_one,
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    · rw [(hiter n).2]
      constructor
      · intro h
        exfalso
        exact ((square_nonsquare_mul_iff ha (pow_ne_zero n hab0)).mp
          (h ▸ IsSquare.one)) (hab_sq.pow n)
      · intro hm
        have h2 : 2 ∣ 2 * n + 1 := dvd_trans ⟨orderOf (a * b), rfl⟩ hm
        omega
  have hmp : minimalPeriod f 1 = 2 * orderOf (a * b) := by
    refine Nat.dvd_antisymm ?_ ((hper_iff _).mp iterate_minimalPeriod)
    exact IsPeriodicPt.minimalPeriod_dvd ((hper_iff _).mpr dvd_rfl)
  have hmove : f 1 ≠ 1 := by
    intro h
    dsimp only [f] at h
    rw [quadraticMap_of_isSquare IsSquare.one, mul_one] at h
    exact ha (h ▸ IsSquare.one)
  rw [cycle_iff_minimalPeriod hbij (s := 0) (x := 1) (quadraticMap_zero a b) hmove, hmp]
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  omega

theorem H1_aux {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (a b : ZMod p) :
    hasCycleType (quadraticMap a b) ↔
      ¬ IsSquare a ∧ ¬ IsSquare b ∧ orderOf (a * b) = (p - 1) / 2 := by
  constructor
  · intro hcyc
    obtain ⟨hbij, s, hs, hcycle⟩ := hcyc
    let f : ZMod p → ZMod p := quadraticMap a b
    have hs0 : s = 0 := by
      by_contra hne
      have h20 : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have := Nat.le_of_dvd (by decide) hdvd
        omega
      have h21 : (2 : ZMod p) ≠ 1 := by
        intro h
        exact one_ne_zero (by linear_combination h)
      let y : ZMod p := if (1 : ZMod p) = s then 2 else 1
      have hy0 : y ≠ 0 := by
        dsimp only [y]
        split_ifs
        · exact h20
        · exact one_ne_zero
      have hys : y ≠ s := by
        dsimp only [y]
        split_ifs with h
        · exact fun he ↦ h21 (he.trans h.symm)
        · exact h
      obtain ⟨k, hk⟩ := hcycle 0 (Ne.symm hne) y hys
      have h0k : f^[k] 0 = 0 := (IsFixedPt.iterate (quadraticMap_zero a b) k).eq
      exact hy0 (hk.symm.trans h0k)
    obtain ⟨u, hu⟩ := exists_nonsquare hp2
    have hu0 : u ≠ 0 := fun h ↦ hu (h.symm ▸ IsSquare.zero)
    have ha0 : a ≠ 0 := by
      intro ha'
      have hf1 : f 1 = f 0 := by
        dsimp only [f]
        rw [quadraticMap_of_isSquare IsSquare.one, ha', zero_mul, quadraticMap_zero]
      exact one_ne_zero (hbij.1 hf1)
    have hb0 : b ≠ 0 := by
      intro hb'
      have hfu : f u = f 0 := by
        dsimp only [f]
        rw [quadraticMap_of_not_isSquare hu, hb', zero_mul, quadraticMap_zero]
      exact hu0 (hbij.1 hfu)
    have hsq_iff : IsSquare a ↔ IsSquare b := by
      constructor
      · intro ha
        by_contra hb
        let x : ZMod p := a⁻¹ * (b * u)
        have hxsq : IsSquare x := by
          dsimp only [x]
          exact (isSquare_inv.mpr ha).mul ((square_nonsquare_mul_iff hb hu0).mpr hu)
        have hfx : f x = f u := by
          dsimp only [f]
          rw [quadraticMap_of_isSquare hxsq, quadraticMap_of_not_isSquare hu]
          dsimp only [x]
          rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
        exact hu ((hbij.1 hfx) ▸ hxsq)
      · intro hb
        by_contra ha
        let x : ZMod p := b⁻¹ * a
        have hxs : ¬ IsSquare x := by
          dsimp only [x]
          rw [square_mul_iff (inv_ne_zero hb0) (isSquare_inv.mpr hb)]
          exact ha
        have hfx : f x = f 1 := by
          dsimp only [f]
          rw [quadraticMap_of_not_isSquare hxs, quadraticMap_of_isSquare IsSquare.one, mul_one]
          dsimp only [x]
          rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
        exact hxs ((hbij.1 hfx).symm ▸ IsSquare.one)
    have ha : ¬ IsSquare a := by
      intro ha
      have hsq_iter : ∀ k : ℕ, IsSquare (f^[k] 1) := by
        intro k
        induction k with
        | zero => exact IsSquare.one
        | succ k ih =>
          rw [iterate_succ_apply']
          dsimp only [f]
          rw [quadraticMap_of_isSquare ih]
          exact ha.mul ih
      obtain ⟨k, hk⟩ := hcycle 1 (hs0 ▸ one_ne_zero) u (hs0 ▸ hu0)
      exact hu (hk ▸ hsq_iter k)
    have hb : ¬ IsSquare b := fun h ↦ ha (hsq_iff.mpr h)
    exact ⟨ha, hb, (cycle_iff_of_not_isSquare hp2 ha hb).mp ⟨hbij, s, hs, hcycle⟩⟩
  · rintro ⟨ha, hb, hord⟩
    exact (cycle_iff_of_not_isSquare hp2 ha hb).mpr hord

end OMA.P_mo_512244_R1_H1

theorem OMA.solution : OMA.R_mo_512244_R1.H1 := by
  intro p hp hp2 a b
  exact @OMA.P_mo_512244_R1_H1.H1_aux p ⟨hp⟩ hp2 a b
