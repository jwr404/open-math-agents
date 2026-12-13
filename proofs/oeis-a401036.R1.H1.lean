import OMAReductions.R_oeis_a401036_R1

namespace OMA.P_oeis_a401036_R1_H1

open OMA.S_oeis_a401036 OMA.R_oeis_a401036_R1

private lemma pow_two_odd_mod_three (n : ℕ) : 2 ^ (2 * n + 1) % 3 = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    omega

private lemma sgn_zero (N : ℕ) : sgn N 0 = 1 := by
  simp [sgn]

private lemma sgn_add (N : ℕ) (x y : GaloisField 2 N) :
    sgn N (x + y) = sgn N x * sgn N y := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
    intro z
    fin_cases z <;> [left; right] <;> rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [sgn, map_add]
  rcases hz (Algebra.trace (ZMod 2) (GaloisField 2 N) x) with hx | hx <;>
    rcases hz (Algebra.trace (ZMod 2) (GaloisField 2 N) y) with hy | hy <;>
    simp [hx, hy, h11]

private lemma add_self_eq_zero_gf2 (N : ℕ) (x : GaloisField 2 N) : x + x = 0 := by
  have h2 : (2 : GaloisField 2 N) = 0 := CharP.cast_eq_zero (GaloisField 2 N) 2
  calc
    x + x = 2 * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma add_eq_zero_iff_eq_gf2 (N : ℕ) (x y : GaloisField 2 N) :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + 0 := (add_zero x).symm
      _ = x + (y + y) := by rw [add_self_eq_zero_gf2]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = 0 + y := by rw [h]
      _ = y := zero_add y
  · intro h
    rw [h]
    exact add_self_eq_zero_gf2 N y

private lemma exists_trace_one (N : ℕ) :
    ∃ u : GaloisField 2 N, Algebra.trace (ZMod 2) (GaloisField 2 N) u = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Algebra.trace_surjective (ZMod 2) (GaloisField 2 N) 1

private lemma sum_sgn_mul_eq_zero {N : ℕ} [Fintype (GaloisField 2 N)]
    (z : GaloisField 2 N) (hz : z ≠ 0) :
    ∑ b : GaloisField 2 N, sgn N (b * z) = 0 := by
  obtain ⟨u, hu⟩ := exists_trace_one N
  have hsgnu : sgn N u = -1 := by
    simp [sgn, hu]
  let S : ℤ := ∑ b : GaloisField 2 N, sgn N (b * z)
  have hshift : S = ∑ b : GaloisField 2 N, sgn N ((b + u * z⁻¹) * z) := by
    exact (Fintype.sum_equiv (Equiv.addRight (u * z⁻¹)) _ _ (fun _ => rfl)).symm
  have hneg : S = -S := by
    calc
      S = ∑ b : GaloisField 2 N, sgn N ((b + u * z⁻¹) * z) := hshift
      _ = ∑ b : GaloisField 2 N, sgn N (b * z + u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      _ = ∑ b : GaloisField 2 N, -sgn N (b * z) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sgn_add, hsgnu, mul_neg_one]
      _ = -S := by
        rw [Finset.sum_neg_distrib]
  omega

private lemma card_gf2 (N : ℕ) (hN : N ≠ 0) [Fintype (GaloisField 2 N)] :
    Fintype.card (GaloisField 2 N) = 2 ^ N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 N hN

private lemma parseval_zero {N d : ℕ} (hN : N ≠ 0)
    [Fintype (GaloisField 2 N)] [DecidableEq (GaloisField 2 N)] :
    ∑ b : GaloisField 2 N, (∑ x : GaloisField 2 N, sgn N (b * x ^ d)) ^ 2 =
      ((Finset.univ.filter fun p : GaloisField 2 N × GaloisField 2 N => p.1 ^ d = p.2 ^ d).card : ℤ) *
        (2 : ℤ) ^ N := by
  have hcard : (Fintype.card (GaloisField 2 N) : ℤ) = (2 : ℤ) ^ N := by
    exact_mod_cast card_gf2 N hN
  calc
    ∑ b : GaloisField 2 N, (∑ x : GaloisField 2 N, sgn N (b * x ^ d)) ^ 2
        = ∑ b : GaloisField 2 N,
            ∑ x : GaloisField 2 N, ∑ y : GaloisField 2 N,
              sgn N (b * (x ^ d + y ^ d)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_add, sgn_add]
    _ = ∑ x : GaloisField 2 N, ∑ y : GaloisField 2 N,
            ∑ b : GaloisField 2 N, sgn N (b * (x ^ d + y ^ d)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : GaloisField 2 N, ∑ y : GaloisField 2 N,
            (if x ^ d = y ^ d then (2 : ℤ) ^ N else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x ^ d = y ^ d
          · rw [if_pos hxy]
            have hsum0 : x ^ d + y ^ d = 0 := (add_eq_zero_iff_eq_gf2 N (x ^ d) (y ^ d)).2 hxy
            simp [hsum0, sgn_zero, hcard]
          · rw [if_neg hxy]
            have hne0 : x ^ d + y ^ d ≠ 0 := by
              intro h0
              exact hxy ((add_eq_zero_iff_eq_gf2 N (x ^ d) (y ^ d)).1 h0)
            exact sum_sgn_mul_eq_zero (x ^ d + y ^ d) hne0
    _ = ∑ p : GaloisField 2 N × GaloisField 2 N,
            (if p.1 ^ d = p.2 ^ d then (2 : ℤ) ^ N else 0) :=
          (Fintype.sum_prod_type (fun p : GaloisField 2 N × GaloisField 2 N =>
            if p.1 ^ d = p.2 ^ d then (2 : ℤ) ^ N else 0)).symm
    _ = ((Finset.univ.filter fun p : GaloisField 2 N × GaloisField 2 N => p.1 ^ d = p.2 ^ d).card : ℤ) *
          (2 : ℤ) ^ N := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_const]

private lemma card_pow_eq_ge {N d : ℕ} (hN : N ≠ 0)
    [Fintype (GaloisField 2 N)] [DecidableEq (GaloisField 2 N)] :
    Nat.gcd d (2 ^ N - 1) * (2 ^ N - 1) + 1 ≤
      (Finset.univ.filter fun p : GaloisField 2 N × GaloisField 2 N => p.1 ^ d = p.2 ^ d).card := by
  let M : ℕ := 2 ^ N - 1
  let g : ℕ := Nat.gcd d M
  let m : ℕ := M / g
  have h2N : 2 ≤ 2 ^ N := Nat.le_self_pow hN 2
  have hMpos : 0 < M := by omega
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right d hMpos
  have hg_le : g ≤ M := Nat.le_of_dvd hMpos (Nat.gcd_dvd_right d M)
  have hgm : g * m = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right d M)
  have hmpos : 0 < m := Nat.div_pos hg_le hgpos
  have hcardU : Fintype.card (GaloisField 2 N)ˣ = M := by
    rw [Fintype.card_units, card_gf2 N hN]
  obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := (GaloisField 2 N)ˣ)
  have hord : orderOf t = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ht, Nat.card_eq_fintype_card, hcardU]
  have hroot : ∀ k : Fin g, (t ^ (k.1 * m)) ^ d = 1 := by
    intro k
    obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d M
    change d = g * d' at hd'
    rw [← pow_mul, hd']
    have hexp : k.1 * m * (g * d') = M * (k.1 * d') := by
      calc
        k.1 * m * (g * d') = (g * m) * (k.1 * d') := by ring
        _ = M * (k.1 * d') := by rw [hgm]
    rw [hexp, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have hinj_pow : Function.Injective (fun k : Fin g => t ^ (k.1 * m)) := by
    intro i j hij
    dsimp only at hij
    rcases le_total i.1 j.1 with hle | hle
    · have hsub : t ^ ((j.1 - i.1) * m) = 1 := by
        have h1 : t ^ (i.1 * m) * t ^ ((j.1 - i.1) * m) = t ^ (i.1 * m) * 1 := by
          rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle, hij, mul_one]
        exact mul_left_cancel h1
      have hdvd : M ∣ (j.1 - i.1) * m := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.2 hsub
      have hlt : (j.1 - i.1) * m < M := by
        calc
          (j.1 - i.1) * m < g * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
          _ = M := hgm
      have hzero : (j.1 - i.1) * m = 0 := by
        by_contra hne
        have hpos : 0 < (j.1 - i.1) * m := Nat.pos_of_ne_zero hne
        have hleM := Nat.le_of_dvd hpos hdvd
        omega
      have hij' : j.1 - i.1 = 0 := (Nat.mul_eq_zero.mp hzero).resolve_right (Nat.ne_of_gt hmpos)
      exact Fin.ext (by omega)
    · have hsub : t ^ ((i.1 - j.1) * m) = 1 := by
        have h1 : t ^ (j.1 * m) * t ^ ((i.1 - j.1) * m) = t ^ (j.1 * m) * 1 := by
          rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle, ← hij, mul_one]
        exact mul_left_cancel h1
      have hdvd : M ∣ (i.1 - j.1) * m := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.2 hsub
      have hlt : (i.1 - j.1) * m < M := by
        calc
          (i.1 - j.1) * m < g * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
          _ = M := hgm
      have hzero : (i.1 - j.1) * m = 0 := by
        by_contra hne
        have hpos : 0 < (i.1 - j.1) * m := Nat.pos_of_ne_zero hne
        have hleM := Nat.le_of_dvd hpos hdvd
        omega
      have hij' : i.1 - j.1 = 0 := (Nat.mul_eq_zero.mp hzero).resolve_right (Nat.ne_of_gt hmpos)
      exact Fin.ext (by omega)
  let f : (Fin g × (GaloisField 2 N)ˣ) ⊕ Unit →
      {p : GaloisField 2 N × GaloisField 2 N // p.1 ^ d = p.2 ^ d} :=
    fun s => match s with
      | Sum.inl (k, u) =>
          ⟨((u : GaloisField 2 N), (u : GaloisField 2 N) * ((t ^ (k.1 * m) : (GaloisField 2 N)ˣ) : GaloisField 2 N)),
            by
              rw [mul_pow]
              have h1 : (((t ^ (k.1 * m) : (GaloisField 2 N)ˣ) : GaloisField 2 N)) ^ d = 1 := by
                rw [← Units.val_pow_eq_pow_val, hroot k, Units.val_one]
              rw [h1, mul_one]⟩
      | Sum.inr () => ⟨(0, 0), rfl⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl ku1 =>
      rcases ku1 with ⟨k1, u1⟩
      cases b with
      | inl ku2 =>
        rcases ku2 with ⟨k2, u2⟩
        have hpair := congrArg Subtype.val hab
        have hu : (u1 : GaloisField 2 N) = (u2 : GaloisField 2 N) := congrArg Prod.fst hpair
        have hu' : u1 = u2 := Units.ext hu
        subst hu'
        have hz : (u1 : GaloisField 2 N) * ((t ^ (k1.1 * m) : (GaloisField 2 N)ˣ) : GaloisField 2 N) =
            (u1 : GaloisField 2 N) * ((t ^ (k2.1 * m) : (GaloisField 2 N)ˣ) : GaloisField 2 N) :=
          congrArg Prod.snd hpair
        have hz' := mul_left_cancel₀ (Units.ne_zero u1) hz
        have hk : k1 = k2 := hinj_pow (Units.ext hz')
        rw [hk]
      | inr u =>
        exfalso
        have hpair := congrArg Subtype.val hab
        have hu0 : (u1 : GaloisField 2 N) = 0 := congrArg Prod.fst hpair
        exact Units.ne_zero u1 hu0
    | inr u1 =>
      cases b with
      | inl ku2 =>
        rcases ku2 with ⟨k2, u2⟩
        exfalso
        have hpair := congrArg Subtype.val hab
        have hu0 : (0 : GaloisField 2 N) = (u2 : GaloisField 2 N) := congrArg Prod.fst hpair
        exact Units.ne_zero u2 hu0.symm
      | inr u2 => rfl
  have hcard_le := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcardU, Fintype.card_unit] at hcard_le
  rw [Fintype.card_subtype] at hcard_le
  exact hcard_le

private lemma sum_sq_le_of_isAB {n d : ℕ} (hab : IsAB (2 * n + 1) d)
    [Fintype (GaloisField 2 (2 * n + 1))] [DecidableEq (GaloisField 2 (2 * n + 1))] :
    ∑ b : GaloisField 2 (2 * n + 1),
        (∑ x : GaloisField 2 (2 * n + 1), sgn (2 * n + 1) (b * x ^ d)) ^ 2 ≤
      (2 : ℤ) ^ (2 * n + 1) * (3 * ((2 : ℤ) ^ (2 * n + 1) - 1) + 1) := by
  let N := 2 * n + 1
  have hN : N ≠ 0 := by simp [N]
  have hcardN : Fintype.card (GaloisField 2 N) = 2 ^ N := card_gf2 N hN
  have hcard : (Fintype.card (GaloisField 2 N) : ℤ) = (2 : ℤ) ^ N := by
    exact_mod_cast hcardN
  let W : GaloisField 2 N → ℤ := fun b => ∑ x : GaloisField 2 N, sgn N (b * x ^ d)
  have hW0 : W 0 = (2 : ℤ) ^ N := by
    simp [W, sgn_zero, hcard]
  have hWb : ∀ b : GaloisField 2 N, b ≠ 0 → W b ^ 2 ≤ 2 * (2 : ℤ) ^ N := by
    intro b hb
    have h1 := hab 0 b hb
    have hfinsum : ∑ᶠ x : GaloisField 2 N, sgn N (b * x ^ d + 0 * x) = W b := by
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [hfinsum] at h1
    have hdiv : (N + 1) / 2 = n + 1 := by omega
    rw [hdiv] at h1
    have hsq : W b ^ 2 ≤ ((2 : ℤ) ^ (n + 1)) ^ 2 := by
      rw [← sq_abs (W b)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hpow : ((2 : ℤ) ^ (n + 1)) ^ 2 = 2 * (2 : ℤ) ^ N := by
      change ((2 : ℤ) ^ (n + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * n + 1)
      ring
    linarith
  have hsplit : ∑ b : GaloisField 2 N, W b ^ 2 =
      W 0 ^ 2 + ∑ b ∈ Finset.univ.erase 0, W b ^ 2 := by
    exact (Finset.add_sum_erase Finset.univ (fun b => W b ^ 2) (Finset.mem_univ 0)).symm
  have hbound : ∑ b ∈ Finset.univ.erase 0, W b ^ 2 ≤
      ((2 : ℤ) ^ N - 1) * (2 * (2 : ℤ) ^ N) := by
    have herase : ((Finset.univ.erase (0 : GaloisField 2 N)).card : ℤ) = (2 : ℤ) ^ N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : GaloisField 2 N)), Finset.card_univ, hcardN]
      have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
      omega
    calc
      ∑ b ∈ Finset.univ.erase 0, W b ^ 2
          ≤ ∑ _b ∈ Finset.univ.erase (0 : GaloisField 2 N), (2 * (2 : ℤ) ^ N) := by
            refine Finset.sum_le_sum fun b hb => hWb b (Finset.ne_of_mem_erase hb)
      _ = ((Finset.univ.erase (0 : GaloisField 2 N)).card : ℤ) * (2 * (2 : ℤ) ^ N) := by
            simp [Finset.sum_const]
      _ = ((2 : ℤ) ^ N - 1) * (2 * (2 : ℤ) ^ N) := by rw [herase]
  rw [hsplit, hW0]
  have hid : ((2 : ℤ) ^ N) ^ 2 + ((2 : ℤ) ^ N - 1) * (2 * (2 : ℤ) ^ N) =
      (2 : ℤ) ^ N * (3 * ((2 : ℤ) ^ N - 1) + 1) := by ring
  linarith

end OMA.P_oeis_a401036_R1_H1

theorem OMA.solution : OMA.R_oeis_a401036_R1.H1 := by
  intro n _hn d _hd1 _hd2 hab
  let N := 2 * n + 1
  have hN : N ≠ 0 := by omega
  let _instF : Fintype (GaloisField 2 N) := Fintype.ofFinite (GaloisField 2 N)
  classical
  have hlow := OMA.P_oeis_a401036_R1_H1.card_pow_eq_ge (N := N) (d := d) hN
  have hparseval := OMA.P_oeis_a401036_R1_H1.parseval_zero (N := N) (d := d) hN
  have hup := OMA.P_oeis_a401036_R1_H1.sum_sq_le_of_isAB hab
  let M := 2 ^ N - 1
  let g := Nat.gcd d M
  have hlowZ : (g : ℤ) * ((2 : ℤ) ^ N - 1) + 1 ≤
      ((Finset.univ.filter fun p : GaloisField 2 N × GaloisField 2 N => p.1 ^ d = p.2 ^ d).card : ℤ) := by
    have h2N : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
    exact_mod_cast hlow
  have h2Npos : (0 : ℤ) < (2 : ℤ) ^ N := by positivity
  have hmul : (2 : ℤ) ^ N * ((g : ℤ) * ((2 : ℤ) ^ N - 1) + 1) ≤
      (2 : ℤ) ^ N * (3 * ((2 : ℤ) ^ N - 1) + 1) := by
    have h1 : ((g : ℤ) * ((2 : ℤ) ^ N - 1) + 1) * (2 : ℤ) ^ N ≤
        ((Finset.univ.filter fun p : GaloisField 2 N × GaloisField 2 N => p.1 ^ d = p.2 ^ d).card : ℤ) *
          (2 : ℤ) ^ N := by
      exact mul_le_mul_of_nonneg_right hlowZ (le_of_lt h2Npos)
    linarith [hparseval, hup, h1]
  have hcancel1 : (g : ℤ) * ((2 : ℤ) ^ N - 1) + 1 ≤ 3 * ((2 : ℤ) ^ N - 1) + 1 :=
    (mul_le_mul_iff_right₀ h2Npos).mp hmul
  have hMpos : 0 < M := by
    have : 2 ≤ 2 ^ N := Nat.le_self_pow hN 2
    omega
  have hMZpos : (0 : ℤ) < (2 : ℤ) ^ N - 1 := by
    have : 2 ≤ (2 : ℤ) ^ N := by exact_mod_cast Nat.le_self_pow hN 2
    omega
  have hg3 : g ≤ 3 := by
    have : (g : ℤ) * ((2 : ℤ) ^ N - 1) ≤ 3 * ((2 : ℤ) ^ N - 1) := by omega
    have : (g : ℤ) ≤ 3 := (mul_le_mul_iff_left₀ hMZpos).mp this
    exact_mod_cast this
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right d hMpos
  have hgdvd : g ∣ M := Nat.gcd_dvd_right d M
  have hg123 : g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases hg123 with hg1 | hg2 | hg3'
  · exact hg1
  · exfalso
    rw [hg2] at hgdvd
    have h2N2 : 2 ≤ 2 ^ N := Nat.le_self_pow hN 2
    have heven : 2 ^ N % 2 = 0 := by
      have : 2 ∣ 2 ^ N := dvd_pow_self 2 hN
      exact Nat.dvd_iff_mod_eq_zero.mp this
    have hdvd2 : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hgdvd
    omega
  · exfalso
    rw [hg3'] at hgdvd
    have hmod3 : 2 ^ N % 3 = 2 := OMA.P_oeis_a401036_R1_H1.pow_two_odd_mod_three n
    have hdvd3 : M % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hgdvd
    have h2N2 : 2 ≤ 2 ^ N := Nat.le_self_pow hN 2
    omega
