import OMAReductions.R_arxiv_2412_08399_R1

namespace OMA.P_arxiv_2412_08399_R1_H1

open Finset OMA.S_arxiv_2412_08399

/-!
# Mex enumeration and finite counting identities for `arxiv-2412.08399.R1.H1`

We construct the mex enumeration `v : ℕ → Position`, prove the simultaneous
inductive invariants `StepInv N`, and deduce all coordinate and difference
counting bounds in `H1`.
-/

private def usedCoord {n : ℕ} (f : Fin (n + 1) → Position) (m : ℕ) : Prop :=
  ∃ i : Fin (n + 1), m = (f i).1 ∨ m = (f i).2.1 ∨ m = (f i).2.2

private def usedDiff {n : ℕ} (f : Fin (n + 1) → Position) (d : ℕ) : Prop :=
  ∃ i : Fin (n + 1), d = (f i).2.1 - (f i).1 ∨ d = (f i).2.2 - (f i).2.1 ∨
    d = (f i).2.2 - (f i).1

private def avail {n : ℕ} (f : Fin (n + 1) → Position) (x y : ℕ) : Prop :=
  x < y ∧ ¬ usedCoord f y ∧ ¬ usedDiff f (y - x)

private def prefixBound {n : ℕ} (f : Fin (n + 1) → Position) : ℕ :=
  1 + ∑ i : Fin (n + 1), ((f i).1 + (f i).2.1 + (f i).2.2)

private lemma not_usedCoord_of_ge_bound {n : ℕ} (f : Fin (n + 1) → Position) {m : ℕ}
    (hm : prefixBound f ≤ m) : ¬ usedCoord f m := by
  rintro ⟨i, hi⟩
  have hle : (f i).1 + (f i).2.1 + (f i).2.2 ≤
      ∑ j : Fin (n + 1), ((f j).1 + (f j).2.1 + (f j).2.2) :=
    Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j).1 + (f j).2.1 + (f j).2.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold prefixBound at hm
  omega

private lemma not_usedDiff_of_ge_bound {n : ℕ} (f : Fin (n + 1) → Position) {d : ℕ}
    (hd : prefixBound f ≤ d) : ¬ usedDiff f d := by
  rintro ⟨i, hi⟩
  have hle : (f i).1 + (f i).2.1 + (f i).2.2 ≤
      ∑ j : Fin (n + 1), ((f j).1 + (f j).2.1 + (f j).2.2) :=
    Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j).1 + (f j).2.1 + (f j).2.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold prefixBound at hd
  omega

private lemma exists_unused_coord {n : ℕ} (f : Fin (n + 1) → Position) :
    ∃ m, ¬ usedCoord f m :=
  ⟨prefixBound f, not_usedCoord_of_ge_bound f le_rfl⟩

private lemma exists_unused_diff_prefix {n : ℕ} (f : Fin (n + 1) → Position) :
    ∃ d, ¬ usedDiff f d :=
  ⟨prefixBound f, not_usedDiff_of_ge_bound f le_rfl⟩

private lemma exists_avail {n : ℕ} (f : Fin (n + 1) → Position) (x : ℕ) :
    ∃ y, avail f x y := by
  refine ⟨x + prefixBound f, ?_, ?_, ?_⟩
  · unfold prefixBound; omega
  · exact not_usedCoord_of_ge_bound f (by omega)
  · rw [Nat.add_sub_cancel_left]
    exact not_usedDiff_of_ge_bound f le_rfl

private noncomputable def vAux : (n : ℕ) → Fin (n + 1) → Position
  | 0 => fun _ => (0, 0, 0)
  | n + 1 =>
    let f := vAux n
    let x := @Nat.find (fun m => ¬ usedCoord f m) (Classical.decPred _) (exists_unused_coord f)
    let y := @Nat.find (fun m => avail f x m) (Classical.decPred _) (exists_avail f x)
    let z := @Nat.find (fun m => avail f y m) (Classical.decPred _) (exists_avail f y)
    fun i => if h : i.val ≤ n then f ⟨i.val, Nat.lt_succ_of_le h⟩ else (x, y, z)

private noncomputable def v (n : ℕ) : Position := vAux n ⟨n, Nat.lt_succ_self n⟩

private lemma vAux_eq (n k : ℕ) (hk : k ≤ n) :
    vAux n ⟨k, Nat.lt_succ_of_le hk⟩ = v k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · simp only [vAux, dif_pos hkn]
      exact ih hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rfl

private lemma usedCoord_vAux_iff (n m : ℕ) :
    usedCoord (vAux n) m ↔ UsedCoordinate v n m := by
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    refine ⟨i, Nat.lt_succ_iff.mp hi, ?_⟩
    simpa [vAux_eq n i (Nat.lt_succ_iff.mp hi)] using h
  · rintro ⟨i, hi, h⟩
    refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
    simpa [vAux_eq n i hi] using h

private lemma usedDiff_vAux_iff (n d : ℕ) :
    usedDiff (vAux n) d ↔ UsedDifference v n d := by
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    refine ⟨i, Nat.lt_succ_iff.mp hi, ?_⟩
    simpa [vAux_eq n i (Nat.lt_succ_iff.mp hi)] using h
  · rintro ⟨i, hi, h⟩
    refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
    simpa [vAux_eq n i hi] using h

private lemma avail_vAux_iff (n x y : ℕ) :
    avail (vAux n) x y ↔ AvailableAfter v n x y := by
  unfold avail AvailableAfter
  rw [usedCoord_vAux_iff, usedDiff_vAux_iff]

private lemma v_zero : v 0 = (0, 0, 0) := rfl

private lemma v_isMex : IsMexEnumeration v := by
  refine ⟨v_zero, fun n => ?_⟩
  let f := vAux n
  let x := @Nat.find (fun m => ¬ usedCoord f m) (Classical.decPred _) (exists_unused_coord f)
  let y := @Nat.find (fun m => avail f x m) (Classical.decPred _) (exists_avail f x)
  let z := @Nat.find (fun m => avail f y m) (Classical.decPred _) (exists_avail f y)
  have hv : v (n + 1) = (x, y, z) := by
    unfold v vAux
    exact dif_neg (by omega : ¬ n + 1 ≤ n)
  rw [hv]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change ¬ UsedCoordinate v n x
    rw [← usedCoord_vAux_iff]
    exact @Nat.find_spec (fun m => ¬ usedCoord f m) (Classical.decPred _) (exists_unused_coord f)
  · intro m hm
    change ¬ UsedCoordinate v n m at hm
    rw [← usedCoord_vAux_iff] at hm
    exact @Nat.find_min' (fun m => ¬ usedCoord f m) (Classical.decPred _)
      (exists_unused_coord f) m hm
  · change AvailableAfter v n x y
    rw [← avail_vAux_iff]
    exact @Nat.find_spec (fun m => avail f x m) (Classical.decPred _) (exists_avail f x)
  · intro m hm
    change AvailableAfter v n x m at hm
    rw [← avail_vAux_iff] at hm
    exact @Nat.find_min' (fun m => avail f x m) (Classical.decPred _)
      (exists_avail f x) m hm
  · change AvailableAfter v n y z
    rw [← avail_vAux_iff]
    exact @Nat.find_spec (fun m => avail f y m) (Classical.decPred _) (exists_avail f y)
  · intro m hm
    change AvailableAfter v n y m at hm
    rw [← avail_vAux_iff] at hm
    exact @Nat.find_min' (fun m => avail f y m) (Classical.decPred _)
      (exists_avail f y) m hm

private noncomputable def vx (i : ℕ) : ℕ := (v i).1
private noncomputable def vy (i : ℕ) : ℕ := (v i).2.1
private noncomputable def vz (i : ℕ) : ℕ := (v i).2.2
private noncomputable def vm (i : ℕ) : ℕ := vz i - vy i
private noncomputable def vd1 (i : ℕ) : ℕ := vy i - vx i
private noncomputable def vs (i : ℕ) : ℕ := vz i - vx i

private lemma usedCoord_mono {n m : ℕ} (h : n ≤ m) {x : ℕ}
    (hx : UsedCoordinate v n x) : UsedCoordinate v m x := by
  obtain ⟨i, hi, hix⟩ := hx
  exact ⟨i, hi.trans h, hix⟩

private lemma usedDiff_mono {n m : ℕ} (h : n ≤ m) {d : ℕ}
    (hd : UsedDifference v n d) : UsedDifference v m d := by
  obtain ⟨i, hi, hid⟩ := hd
  exact ⟨i, hi.trans h, hid⟩

private lemma exists_unused_diff (n : ℕ) : ∃ d, ¬ UsedDifference v n d := by
  obtain ⟨d, hd⟩ := exists_unused_diff_prefix (vAux n)
  exact ⟨d, fun h => hd ((usedDiff_vAux_iff n d).mpr h)⟩

private noncomputable def μ (n : ℕ) : ℕ :=
  @Nat.find (fun d => ¬ UsedDifference v n d) (Classical.decPred _) (exists_unused_diff n)

private lemma μ_spec (n : ℕ) : ¬ UsedDifference v n (μ n) :=
  @Nat.find_spec (fun d => ¬ UsedDifference v n d) (Classical.decPred _) (exists_unused_diff n)

private lemma μ_min (n d : ℕ) (hd : ¬ UsedDifference v n d) : μ n ≤ d :=
  @Nat.find_min' (fun d => ¬ UsedDifference v n d) (Classical.decPred _) (exists_unused_diff n) d hd

private lemma usedDiff_of_lt_μ {n d : ℕ} (hd : d < μ n) : UsedDifference v n d := by
  by_contra h
  have := μ_min n d h
  omega

private lemma μ_pos (n : ℕ) : 1 ≤ μ n := by
  have h0 : UsedDifference v n 0 := ⟨0, Nat.zero_le n, Or.inl (by simp [v_isMex.1])⟩
  have hne : μ n ≠ 0 := fun h => μ_spec n (h ▸ h0)
  omega

private lemma μ_mono {n m : ℕ} (h : n ≤ m) : μ n ≤ μ m :=
  μ_min n (μ m) fun hm => μ_spec m (usedDiff_mono h hm)

private lemma vx_isLeast {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {m | ¬ UsedCoordinate v (n - 1) m} (vx n) := by
  have h := v_isMex.2 (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.1

private lemma vy_isLeast {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {m | AvailableAfter v (n - 1) (vx n) m} (vy n) := by
  have h := v_isMex.2 (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.2.1

private lemma vz_isLeast {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {m | AvailableAfter v (n - 1) (vy n) m} (vz n) := by
  have h := v_isMex.2 (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.2.2

private lemma vx_lt_vy {n : ℕ} (hn : 1 ≤ n) : vx n < vy n := (vy_isLeast hn).1.1

private lemma vy_lt_vz {n : ℕ} (hn : 1 ≤ n) : vy n < vz n := (vz_isLeast hn).1.1

private lemma vx_lt_vz {n : ℕ} (hn : 1 ≤ n) : vx n < vz n :=
  (vx_lt_vy hn).trans (vy_lt_vz hn)

private lemma vd1_ge_μ {n : ℕ} (hn : 1 ≤ n) : μ (n - 1) ≤ vd1 n :=
  μ_min (n - 1) (vd1 n) (vy_isLeast hn).1.2.2

private lemma vm_ge_μ {n : ℕ} (hn : 1 ≤ n) : μ (n - 1) ≤ vm n :=
  μ_min (n - 1) (vm n) (vz_isLeast hn).1.2.2

private lemma vx_lt_succ (n : ℕ) : vx n < vx (n + 1) := by
  have hnot : ¬ UsedCoordinate v n (vx (n + 1)) := (vx_isLeast (by omega : 1 ≤ n + 1)).1
  have hused : UsedCoordinate v n (vx n) := ⟨n, le_rfl, Or.inl rfl⟩
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hnot (heq ▸ hused)
  · have hmin : vx (n + 1) ∈ {m | ¬ UsedCoordinate v (n - 1) m} := by
      intro hprev
      cases n with
      | zero =>
        have hx0 : vx 0 = 0 := by simp [vx, v_isMex.1]
        have h0 : vx 1 = 0 := by omega
        exact (vx_isLeast (by omega : 1 ≤ 1)).1 (h0 ▸ ⟨0, le_rfl, Or.inl (by simp [v_isMex.1])⟩)
      | succ k =>
        exact (vx_isLeast (by omega : 1 ≤ k + 1 + 1)).1 (usedCoord_mono (by omega : k ≤ k + 1) hprev)
    cases n with
    | zero =>
      have hx0 : vx 0 = 0 := by simp [vx, v_isMex.1]
      omega
    | succ k =>
      have hle' := (vx_isLeast (by omega : 1 ≤ k + 1)).2 hmin
      omega

private lemma vx_strictMono : StrictMono vx := strictMono_nat_of_lt_succ vx_lt_succ

private lemma vx_ge (n : ℕ) : n ≤ vx n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (vx_lt_succ n))

private lemma vx_ne_vy {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vx i ≠ vy j := by
  intro heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hused : UsedCoordinate v (j - 1) (vx i) := ⟨i, by omega, Or.inl rfl⟩
    exact (vy_isLeast hj).1.2.1 (heq ▸ hused)
  · exact (vx_lt_vy hi).ne heq
  · have hused : UsedCoordinate v (i - 1) (vy j) := ⟨j, by omega, Or.inr (Or.inl rfl)⟩
    exact (vx_isLeast hi).1 (heq.symm ▸ hused)

private lemma vx_ne_vz {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vx i ≠ vz j := by
  intro heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hused : UsedCoordinate v (j - 1) (vx i) := ⟨i, by omega, Or.inl rfl⟩
    exact (vz_isLeast hj).1.2.1 (heq ▸ hused)
  · exact (vx_lt_vz hi).ne heq
  · have hused : UsedCoordinate v (i - 1) (vz j) := ⟨j, by omega, Or.inr (Or.inr rfl)⟩
    exact (vx_isLeast hi).1 (heq.symm ▸ hused)

private lemma vy_ne_vz {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vy i ≠ vz j := by
  intro heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hused : UsedCoordinate v (j - 1) (vy i) := ⟨i, by omega, Or.inr (Or.inl rfl)⟩
    exact (vz_isLeast hj).1.2.1 (heq ▸ hused)
  · exact (vy_lt_vz hi).ne heq
  · have hused : UsedCoordinate v (i - 1) (vz j) := ⟨j, by omega, Or.inr (Or.inr rfl)⟩
    exact (vy_isLeast hi).1.2.1 (heq.symm ▸ hused)

private def StepInv (N : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ N →
    vm k = μ (k - 1) ∧
    vd1 k ≤ vm k + 2 ∧
    (vd1 k = vm k + 2 → UsedDifference v (k - 1) (vm k + 1))) ∧
  (∀ k, 1 ≤ k → k < N →
    vy k + 2 ≤ vy (k + 1) ∧ vz k + 3 ≤ vz (k + 1))

private lemma stepInv_one : StepInv 1 := by
  have huc0 (m : ℕ) : UsedCoordinate v 0 m ↔ m = 0 := by
    constructor
    · rintro ⟨i, hi, h⟩
      have hi0 : i = 0 := by omega
      subst hi0
      rcases h with rfl | rfl | rfl <;> simp [v_isMex.1]
    · rintro rfl
      exact ⟨0, le_rfl, Or.inl (by simp [v_isMex.1])⟩
  have hud0 (d : ℕ) : UsedDifference v 0 d ↔ d = 0 := by
    constructor
    · rintro ⟨i, hi, h⟩
      have hi0 : i = 0 := by omega
      subst hi0
      rcases h with rfl | rfl | rfl <;> simp [v_isMex.1]
    · rintro rfl
      exact ⟨0, le_rfl, Or.inl (by simp [v_isMex.1])⟩
  have hx1 : vx 1 = 1 := by
    have hge : 1 ≤ vx 1 := vx_ge 1
    have hle : vx 1 ≤ 1 := (vx_isLeast (by omega : 1 ≤ 1)).2 (by simp [huc0])
    omega
  have hμ0 : μ 0 = 1 := by
    have hge : 1 ≤ μ 0 := μ_pos 0
    have hle : μ 0 ≤ 1 := μ_min 0 1 (by rw [hud0]; omega)
    omega
  have hy1 : vy 1 = 2 := by
    have hlt := vx_lt_vy (by omega : 1 ≤ 1)
    have hle : vy 1 ≤ 2 := (vy_isLeast (by omega : 1 ≤ 1)).2
      (by simp [AvailableAfter, hx1, huc0, hud0])
    omega
  have hz1 : vz 1 = 3 := by
    have hlt := vy_lt_vz (by omega : 1 ≤ 1)
    have hle : vz 1 ≤ 3 := (vz_isLeast (by omega : 1 ≤ 1)).2
      (by simp [AvailableAfter, hy1, huc0, hud0])
    omega
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => by omega⟩
  have hk : k = 1 := by omega
  subst hk
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp [vm, hy1, hz1, hμ0]
  · simp [vd1, vm, hx1, hy1, hz1]
  · simp [vd1, vm, hx1, hy1, hz1] at h

private lemma vy_step_of_inv {N : ℕ} (hinv : StepInv N) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) : vy i + 2 ≤ vy j := by
  induction j, hij using Nat.le_induction with
  | base => exact (hinv.2 i hi hj).1
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := (hinv.2 k (by omega) hj).1
    omega

private lemma vz_step_of_inv {N : ℕ} (hinv : StepInv N) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) : vz i + 3 ≤ vz j := by
  induction j, hij using Nat.le_induction with
  | base => exact (hinv.2 i hi hj).2
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := (hinv.2 k (by omega) hj).2
    omega

private lemma vy_le_of_inv {N : ℕ} (hinv : StepInv N) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) : vy i ≤ vy j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (vy_step_of_inv hinv hi hlt hj).trans' (by omega)

private lemma vz_le_of_inv {N : ℕ} (hinv : StepInv N) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) : vz i ≤ vz j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (vz_step_of_inv hinv hi hlt hj).trans' (by omega)

private lemma vd1_lt_μ_of_inv {N : ℕ} (hinv : StepInv N) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) : vd1 k + 1 ≤ μ k := by
  by_contra! hlt
  have hle : μ k ≤ vd1 k := by omega
  have hprop := hinv.1 k hk1 hkN
  have hvm_le : vm k ≤ μ k := by rw [hprop.1]; exact μ_mono (by omega : k - 1 ≤ k)
  have hud : UsedDifference v k (μ k) := by
    rcases lt_or_eq_of_le hvm_le with hgt | heq
    · rcases eq_or_lt_of_le hle with heq2 | hlt2
      · exact ⟨k, le_rfl, Or.inl (by simpa [vd1, vx, vy] using heq2)⟩
      · have hvd : vd1 k = vm k + 2 := by omega
        have hμeq : μ k = vm k + 1 := by omega
        exact usedDiff_mono (by omega : k - 1 ≤ k) (hμeq ▸ hprop.2.2 hvd)
    · exact ⟨k, le_rfl, Or.inr (Or.inl (by simpa [vm, vy, vz] using heq.symm))⟩
  exact μ_spec k hud

private lemma vs_adj_of_inv {N : ℕ} (hinv : StepInv N) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ N) : vs k + 2 ≤ vs (k + 1) := by
  have hlt_xy := vx_lt_vy hk1
  have hlt_yz := vy_lt_vz hk1
  have hlt_xy' := vx_lt_vy (by omega : 1 ≤ k + 1)
  have hlt_yz' := vy_lt_vz (by omega : 1 ≤ k + 1)
  have hvd_lt : vd1 k + 1 ≤ μ k := vd1_lt_μ_of_inv hinv hk1 (by omega : k ≤ N)
  have hvm_k : vm k = μ (k - 1) := (hinv.1 k hk1 (by omega : k ≤ N)).1
  have hvm_k_le_vd1 : vm k ≤ vd1 k := by
    rw [hvm_k]
    exact vd1_ge_μ hk1
  have hvm_S : vm (k + 1) = μ k := by
    simpa [Nat.add_sub_cancel] using (hinv.1 (k + 1) (by omega) hk2).1
  have hvd_S : vm (k + 1) ≤ vd1 (k + 1) := by
    have := vd1_ge_μ (by omega : 1 ≤ k + 1)
    rwa [Nat.add_sub_cancel, ← hvm_S] at this
  have hvs_k : vs k = vd1 k + vm k := by dsimp [vs, vd1, vm]; omega
  have hvs_S : vs (k + 1) = vd1 (k + 1) + vm (k + 1) := by dsimp [vs, vd1, vm]; omega
  omega

private lemma vs_step_of_inv {N : ℕ} (hinv : StepInv N) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) : vs i + 2 ≤ vs j := by
  induction j, hij using Nat.le_induction with
  | base => exact vs_adj_of_inv hinv hi hj
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := vs_adj_of_inv hinv (by omega : 1 ≤ k) hj
    omega

private lemma stepInv_succ {N : ℕ} (hN : 1 ≤ N) (hinv : StepInv N) : StepInv (N + 1) := by
  have hxyN := vx_lt_vy hN
  have hyzN := vy_lt_vz hN
  have hxyS := vx_lt_vy (by omega : 1 ≤ N + 1)
  have hyzS := vy_lt_vz (by omega : 1 ≤ N + 1)
  have hvdN_lt := vd1_lt_μ_of_inv hinv hN le_rfl
  have hxN_lt := vx_lt_succ N
  have hvy_cand : vy N + 2 ≤ vx (N + 1) + μ N := by
    dsimp [vd1] at hvdN_lt
    omega
  have hvdS_ge : μ N ≤ vd1 (N + 1) := by
    simpa using vd1_ge_μ (by omega : 1 ≤ N + 1)
  have hvy_step : vy N + 2 ≤ vy (N + 1) := by
    dsimp [vd1] at hvdS_ge
    omega
  have hμN_pos : 1 ≤ μ N := μ_pos N
  have hvmN_eq := (hinv.1 N hN le_rfl).1
  have hvmN_le_vd1 : vm N ≤ vd1 N := by rw [hvmN_eq]; exact vd1_ge_μ hN
  have hvmN_lt : vm N + 1 ≤ μ N := by omega
  have hvzN_eq : vz N = vy N + vm N := by dsimp [vm]; omega
  have hvz_cand : vz N + 3 ≤ vy (N + 1) + μ N := by omega
  have huc_le_vz (u : ℕ) (hu : UsedCoordinate v N u) : u ≤ vz N := by
    obtain ⟨i, hiN, hiu⟩ := hu
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have h0 : vx 0 = 0 ∧ vy 0 = 0 ∧ vz 0 = 0 := by simp [vx, vy, vz, v_isMex.1]
      rcases hiu with h | h | h <;> dsimp [vx, vy, vz] at h0 <;> omega
    · have hxi := vx_lt_vy hipos
      have hyi := vy_lt_vz hipos
      have hvzi := vz_le_of_inv hinv hipos hiN le_rfl
      rcases hiu with h | h | h <;> dsimp [vx, vy, vz] at * <;> omega
  have hzS_avail : AvailableAfter v N (vy (N + 1)) (vy (N + 1) + μ N) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro hu
      have := huc_le_vz _ hu
      omega
    · rw [Nat.add_sub_cancel_left]
      exact μ_spec N
  have hzS_le : vz (N + 1) ≤ vy (N + 1) + μ N :=
    (vz_isLeast (by omega : 1 ≤ N + 1)).2 (by simpa using hzS_avail)
  have hvmS_ge : μ N ≤ vm (N + 1) := by
    simpa using vm_ge_μ (by omega : 1 ≤ N + 1)
  have hvmS_eq : vm (N + 1) = μ N := by
    dsimp [vm] at hvmS_ge ⊢
    omega
  have hvz_step : vz N + 3 ≤ vz (N + 1) := by
    dsimp [vm] at hvmS_eq
    omega
  have hud_gt_μ_eq_vs {d : ℕ} (hd : μ N < d) (hud : UsedDifference v N d) :
      ∃ i, 1 ≤ i ∧ i ≤ N ∧ d = vs i := by
    obtain ⟨i, hiN, hid⟩ := hud
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have h0 : vx 0 = 0 ∧ vy 0 = 0 ∧ vz 0 = 0 := by simp [vx, vy, vz, v_isMex.1]
      rcases hid with h | h | h <;> dsimp [vx, vy, vz] at h0 <;> omega
    · have hμ_le := μ_mono hiN
      have hvm_eq := (hinv.1 i hipos hiN).1
      have hμ_le2 : μ (i - 1) ≤ μ N := μ_mono (by omega : i - 1 ≤ N)
      rcases hid with h | h | h
      · have hdeq : d = vd1 i := h
        have hvd_le := vd1_lt_μ_of_inv hinv hipos hiN
        omega
      · have hdeq : d = vm i := h
        omega
      · exact ⟨i, hipos, hiN, h⟩
  have huc_ge_cand_eq_vz {u : ℕ} (hu : vx (N + 1) + μ N ≤ u) (huc : UsedCoordinate v N u) :
      ∃ i, 1 ≤ i ∧ i ≤ N ∧ u = vz i := by
    obtain ⟨i, hiN, hiu⟩ := huc
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have h0 : vx 0 = 0 ∧ vy 0 = 0 ∧ vz 0 = 0 := by simp [vx, vy, vz, v_isMex.1]
      rcases hiu with h | h | h <;> dsimp [vx, vy, vz] at h0 <;> omega
    · have hvy_le := vy_le_of_inv hinv hipos hiN le_rfl
      have hvx_lt : vx i < vx (N + 1) := vx_strictMono (by omega : i < N + 1)
      rcases hiu with h | h | h
      · have hueq : u = vx i := h
        omega
      · have hueq : u = vy i := h
        omega
      · exact ⟨i, hipos, hiN, h⟩
  let c₀ := vx (N + 1) + μ N
  have hvdS_branch : vd1 (N + 1) ≤ vm (N + 1) + 2 ∧
      (vd1 (N + 1) = vm (N + 1) + 2 → UsedDifference v N (vm (N + 1) + 1)) := by
    by_cases hc0 : ¬ UsedCoordinate v N c₀
    · have ha0 : AvailableAfter v N (vx (N + 1)) c₀ := by
        refine ⟨by dsimp [c₀]; omega, hc0, ?_⟩
        rw [show c₀ - vx (N + 1) = μ N by dsimp [c₀]; omega]
        exact μ_spec N
      have hle0 : vy (N + 1) ≤ c₀ := (vy_isLeast (by omega : 1 ≤ N + 1)).2 (by simpa using ha0)
      have hvd0 : vd1 (N + 1) ≤ μ N := by dsimp [vd1, c₀] at *; omega
      refine ⟨by omega, fun h => by omega⟩
    · have hc0' : UsedCoordinate v N c₀ := not_not.mp hc0
      obtain ⟨i, hi1, hiN, hci⟩ := huc_ge_cand_eq_vz (le_rfl) hc0'
      have hnc1 : ¬ UsedCoordinate v N (c₀ + 1) := by
        intro hc1
        obtain ⟨j, hj1, hjN, hcj⟩ := huc_ge_cand_eq_vz (by omega) hc1
        rcases lt_trichotomy i j with hij | rfl | hji
        · have := vz_step_of_inv hinv hi1 hij hjN
          omega
        · omega
        · have := vz_step_of_inv hinv hj1 hji hiN
          omega
      have hnc2 : ¬ UsedCoordinate v N (c₀ + 2) := by
        intro hc2
        obtain ⟨j, hj1, hjN, hcj⟩ := huc_ge_cand_eq_vz (by omega) hc2
        rcases lt_trichotomy i j with hij | rfl | hji
        · have := vz_step_of_inv hinv hi1 hij hjN
          omega
        · omega
        · have := vz_step_of_inv hinv hj1 hji hiN
          omega
      by_cases hd1 : ¬ UsedDifference v N (μ N + 1)
      · have ha1 : AvailableAfter v N (vx (N + 1)) (c₀ + 1) := by
          refine ⟨by dsimp [c₀]; omega, hnc1, ?_⟩
          rw [show c₀ + 1 - vx (N + 1) = μ N + 1 by dsimp [c₀]; omega]
          exact hd1
        have hle1 : vy (N + 1) ≤ c₀ + 1 := (vy_isLeast (by omega : 1 ≤ N + 1)).2 (by simpa using ha1)
        have hvd1 : vd1 (N + 1) ≤ μ N + 1 := by dsimp [vd1, c₀] at *; omega
        refine ⟨by omega, fun h => by omega⟩
      · have hd1' : UsedDifference v N (μ N + 1) := not_not.mp hd1
        obtain ⟨i', hi1', hiN', hdi'⟩ := hud_gt_μ_eq_vs (by omega) hd1'
        have hnd2 : ¬ UsedDifference v N (μ N + 2) := by
          intro hd2
          obtain ⟨j', hj1', hjN', hdj'⟩ := hud_gt_μ_eq_vs (by omega) hd2
          rcases lt_trichotomy i' j' with hij | rfl | hji
          · have := vs_step_of_inv hinv hi1' hij hjN'
            omega
          · omega
          · have := vs_step_of_inv hinv hj1' hji hiN'
            omega
        have ha2 : AvailableAfter v N (vx (N + 1)) (c₀ + 2) := by
          refine ⟨by dsimp [c₀]; omega, hnc2, ?_⟩
          rw [show c₀ + 2 - vx (N + 1) = μ N + 2 by dsimp [c₀]; omega]
          exact hnd2
        have hle2 : vy (N + 1) ≤ c₀ + 2 := (vy_isLeast (by omega : 1 ≤ N + 1)).2 (by simpa using ha2)
        have hvd2 : vd1 (N + 1) ≤ μ N + 2 := by dsimp [vd1, c₀] at *; omega
        refine ⟨by omega, fun _ => ?_⟩
        rw [hvmS_eq]
        exact hd1'
  refine ⟨fun k hk1 hkS => ?_, fun k hk1 hkS => ?_⟩
  · rcases eq_or_lt_of_le hkS with rfl | hkN
    · refine ⟨by simpa using hvmS_eq, hvdS_branch.1, fun h => ?_⟩
      simpa using hvdS_branch.2 h
    · exact hinv.1 k hk1 (Nat.lt_succ_iff.mp hkN)
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkS) with rfl | hkN
    · exact ⟨hvy_step, hvz_step⟩
    · exact hinv.2 k hk1 hkN

private lemma stepInv_one_add (d : ℕ) : StepInv (1 + d) := by
  induction d with
  | zero => exact stepInv_one
  | succ d ih => exact stepInv_succ (Nat.le_add_right 1 d) ih

private lemma stepInv_all (N : ℕ) (hN : 1 ≤ N) : StepInv N := by
  obtain ⟨d, hd⟩ : ∃ d, N = 1 + d := ⟨N - 1, by omega⟩
  rw [hd]
  exact stepInv_one_add d

private lemma vm_eq_μ {k : ℕ} (hk : 1 ≤ k) : vm k = μ (k - 1) :=
  ((stepInv_all k hk).1 k hk le_rfl).1

private lemma vd1_le_vm_add_two {k : ℕ} (hk : 1 ≤ k) : vd1 k ≤ vm k + 2 :=
  ((stepInv_all k hk).1 k hk le_rfl).2.1

private lemma vd1_ge_vm {k : ℕ} (hk : 1 ≤ k) : vm k ≤ vd1 k := by
  rw [vm_eq_μ hk]
  exact vd1_ge_μ hk

private lemma vd1_lt_μ_all {k : ℕ} (hk : 1 ≤ k) : vd1 k + 1 ≤ μ k :=
  vd1_lt_μ_of_inv (stepInv_all k hk) hk le_rfl

private lemma vd1_lt_vm_succ {k : ℕ} (hk : 1 ≤ k) : vd1 k < vm (k + 1) := by
  have h1 := vd1_lt_μ_all hk
  have h2 := vm_eq_μ (by omega : 1 ≤ k + 1)
  rw [Nat.add_sub_cancel] at h2
  omega

private lemma vy_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vy i < vy j := by
  have h := vy_step_of_inv (stepInv_all j (by omega)) hi hij le_rfl
  omega

private lemma vz_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vz i < vz j := by
  have h := vz_step_of_inv (stepInv_all j (by omega)) hi hij le_rfl
  omega

private lemma vm_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vm i < vm j := by
  have h1 : vm i ≤ vd1 i := vd1_ge_vm hi
  have h2 : vd1 i < vm (i + 1) := vd1_lt_vm_succ hi
  have h3 : μ i ≤ μ (j - 1) := μ_mono (by omega : i ≤ j - 1)
  have h4 := vm_eq_μ (by omega : 1 ≤ i + 1)
  have h5 := vm_eq_μ (by omega : 1 ≤ j)
  rw [Nat.add_sub_cancel] at h4
  omega

private lemma vd1_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vd1 i < vd1 j := by
  have h1 : vd1 i < vm (i + 1) := vd1_lt_vm_succ hi
  have h2 : vm (i + 1) ≤ vm j := by
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt
    · rw [heq]
    · exact (vm_strictMono_pos (by omega : 1 ≤ i + 1) hlt).le
  have h3 : vm j ≤ vd1 j := vd1_ge_vm (by omega : 1 ≤ j)
  omega

private lemma vs_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : vs i < vs j := by
  have h := vs_step_of_inv (stepInv_all j (by omega)) hi hij le_rfl
  omega

private lemma vs_eq_vd1_add_vm {k : ℕ} (hk : 1 ≤ k) : vs k = vd1 k + vm k := by
  have h1 := vx_lt_vy hk
  have h2 := vy_lt_vz hk
  dsimp [vs, vd1, vm]
  omega

private lemma vz_eq_vy_add_vm {k : ℕ} (hk : 1 ≤ k) : vz k = vy k + vm k := by
  have h2 := vy_lt_vz hk
  dsimp [vm]
  omega

private lemma vm_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ vm k := by
  rw [vm_eq_μ hk]
  exact μ_pos (k - 1)

private lemma coord_decomp {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm2 : m < vx n) :
    (∃ i ∈ Ico 1 n, vx i = m) ∨
    (∃ i ∈ (Icc 1 (vx n)).filter fun i => vy i ≤ vx n, vy i = m) ∨
    (∃ i ∈ (Icc 1 (vx n)).filter fun i => vz i ≤ vx n, vz i = m) := by
  have hus : UsedCoordinate v (n - 1) m := by
    by_contra h
    have hle := (vx_isLeast hn).2 h
    omega
  obtain ⟨i, hi, hiu⟩ := hus
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have h0 : vx 0 = 0 ∧ vy 0 = 0 ∧ vz 0 = 0 := by simp [vx, vy, vz, v_isMex.1]
    rcases hiu with h | h | h <;> dsimp [vx, vy, vz] at h0 <;> omega
  · have hi_lt_n : i < n := by omega
    have hi_le_vxn : i ≤ vx n := hi_lt_n.le.trans (vx_ge n)
    rcases hiu with h | h | h
    · left
      exact ⟨i, mem_Ico.mpr ⟨hipos, hi_lt_n⟩, h.symm⟩
    · right; left
      refine ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hipos, hi_le_vxn⟩, ?_⟩, h.symm⟩
      dsimp [vy] at h ⊢
      omega
    · right; right
      refine ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hipos, hi_le_vxn⟩, ?_⟩, h.symm⟩
      dsimp [vz] at h ⊢
      omega

private lemma vx_count_and_upper {n : ℕ} (hn : 1 ≤ n) :
    vx n = n + ((Icc 1 (vx n)).filter fun i => vy i ≤ vx n).card +
      ((Icc 1 (vx n)).filter fun i => vz i ≤ vx n).card ∧ vx n ≤ 3 * n := by
  classical
  let SX := (Ico 1 n).image vx
  let FY := (Icc 1 (vx n)).filter fun i => vy i ≤ vx n
  let FZ := (Icc 1 (vx n)).filter fun i => vz i ≤ vx n
  let SY := FY.image vy
  let SZ := FZ.image vz
  have hSX_sub : SX ⊆ Ico 1 (vx n) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨hi1.trans (vx_ge i), vx_strictMono hin⟩
  have hSY_sub : SY ⊆ Ico 1 (vx n) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    obtain ⟨hiIcc, hle⟩ := mem_filter.mp hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hiIcc).1
    have hlt_y : 1 ≤ vy i := (hi1.trans (vx_ge i)).trans (vx_lt_vy hi1).le
    have hne : vy i ≠ vx n := (vx_ne_vy hn hi1).symm
    exact mem_Ico.mpr ⟨hlt_y, lt_of_le_of_ne hle hne⟩
  have hSZ_sub : SZ ⊆ Ico 1 (vx n) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    obtain ⟨hiIcc, hle⟩ := mem_filter.mp hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hiIcc).1
    have hlt_z : 1 ≤ vz i := (hi1.trans (vx_ge i)).trans (vx_lt_vz hi1).le
    have hne : vz i ≠ vx n := (vx_ne_vz hn hi1).symm
    exact mem_Ico.mpr ⟨hlt_z, lt_of_le_of_ne hle hne⟩
  have hunion : Ico 1 (vx n) = SX ∪ SY ∪ SZ := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm1, hmn⟩ := mem_Ico.mp hm
      rcases coord_decomp hn hm1 hmn with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem vx hi))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem vy hi))
      · exact mem_union_right _ (mem_image_of_mem vz hi)
    · intro hm
      rcases mem_union.mp hm with hxy | hz
      · rcases mem_union.mp hxy with hx | hy
        · exact hSX_sub hx
        · exact hSY_sub hy
      · exact hSZ_sub hz
  have hdisjXY : Disjoint SX SY := by
    rw [Finset.disjoint_left]
    intro m hmX hmY
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmX
    obtain ⟨j, hj, hij⟩ := mem_image.mp hmY
    exact vx_ne_vy (mem_Ico.mp hi).1 (mem_Icc.mp (mem_filter.mp hj).1).1 hij.symm
  have hdisjXZ : Disjoint SX SZ := by
    rw [Finset.disjoint_left]
    intro m hmX hmZ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmX
    obtain ⟨j, hj, hij⟩ := mem_image.mp hmZ
    exact vx_ne_vz (mem_Ico.mp hi).1 (mem_Icc.mp (mem_filter.mp hj).1).1 hij.symm
  have hdisjYZ : Disjoint SY SZ := by
    rw [Finset.disjoint_left]
    intro m hmY hmZ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmY
    obtain ⟨j, hj, hij⟩ := mem_image.mp hmZ
    exact vy_ne_vz (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hj).1).1 hij.symm
  have hcardSX : SX.card = n - 1 := by
    rw [Finset.card_image_of_injective _ vx_strictMono.injective, Nat.card_Ico]
  have hcardSY : SY.card = FY.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((vy_strictMono_pos hi1 h).ne hij)
    · rfl
    · exact False.elim ((vy_strictMono_pos hj1 h).ne hij.symm)
  have hcardSZ : SZ.card = FZ.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((vz_strictMono_pos hi1 h).ne hij)
    · rfl
    · exact False.elim ((vz_strictMono_pos hj1 h).ne hij.symm)
  have hcard_eq : (Ico 1 (vx n)).card = SX.card + SY.card + SZ.card := by
    rw [hunion]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjXZ, hdisjYZ⟩),
      Finset.card_union_of_disjoint hdisjXY]
  have hvx_pos : 1 ≤ vx n := hn.trans (vx_ge n)
  rw [Nat.card_Ico, hcardSX, hcardSY, hcardSZ] at hcard_eq
  have hcount : vx n = n + FY.card + FZ.card := by omega
  have hFY_sub : FY ⊆ Ico 1 n := by
    intro i hi
    obtain ⟨hiIcc, hle⟩ := mem_filter.mp hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hiIcc).1
    refine mem_Ico.mpr ⟨hi1, ?_⟩
    by_contra! hni
    have hvy_n : vx n < vy n := vx_lt_vy hn
    have hvy_le : vy n ≤ vy i := by
      rcases eq_or_lt_of_le hni with rfl | hlt
      · exact le_rfl
      · exact (vy_strictMono_pos hn hlt).le
    omega
  have hFZ_sub : FZ ⊆ Ico 1 n := by
    intro i hi
    obtain ⟨hiIcc, hle⟩ := mem_filter.mp hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hiIcc).1
    refine mem_Ico.mpr ⟨hi1, ?_⟩
    by_contra! hni
    have hvz_n : vx n < vz n := vx_lt_vz hn
    have hvz_le : vz n ≤ vz i := by
      rcases eq_or_lt_of_le hni with rfl | hlt
      · exact le_rfl
      · exact (vz_strictMono_pos hn hlt).le
    omega
  have hFY_card : FY.card ≤ n - 1 := (card_le_card hFY_sub).trans (by simp [Nat.card_Ico])
  have hFZ_card : FZ.card ≤ n - 1 := (card_le_card hFZ_sub).trans (by simp [Nat.card_Ico])
  exact ⟨hcount, by omega⟩

private lemma vm_ne_vd1 {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hstrict : vm j < vd1 j) :
    vm i ≠ vd1 j := by
  intro heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := (vm_strictMono_pos hi hij).trans hstrict
    omega
  · exact hstrict.ne heq
  · have h1 := vd1_lt_vm_succ hj
    have h2 : vm (j + 1) ≤ vm i := by
      rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt
      · exact le_rfl
      · exact (vm_strictMono_pos (by omega : 1 ≤ j + 1) hlt).le
    omega

private lemma vm_ne_vs {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vm i ≠ vs j := by
  intro heq
  rcases le_or_gt i j with hij | hji
  · have h1 : vm i ≤ vm j := by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (vm_strictMono_pos hi hlt).le
    have h2 := vs_eq_vd1_add_vm hj
    have h3 := vm_pos hj
    have h4 := vd1_ge_vm hj
    omega
  · have hused : UsedDifference v (i - 1) (vs j) := ⟨j, by omega, Or.inr (Or.inr rfl)⟩
    have hnot : ¬ UsedDifference v (i - 1) (vm i) := (vm_eq_μ hi) ▸ μ_spec (i - 1)
    exact hnot (heq ▸ hused)

private lemma vd1_ne_vs {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : vd1 i ≠ vs j := by
  intro heq
  rcases le_or_gt i j with hij | hji
  · have h1 : vd1 i ≤ vd1 j := by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (vd1_strictMono_pos hi hlt).le
    have h2 := vs_eq_vd1_add_vm hj
    have h3 := vm_pos hj
    omega
  · have hused : UsedDifference v (i - 1) (vs j) := ⟨j, by omega, Or.inr (Or.inr rfl)⟩
    have hnot : ¬ UsedDifference v (i - 1) (vd1 i) := (vy_isLeast hi).1.2.2
    exact hnot (heq ▸ hused)

private lemma diff_decomp {n d : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hd2 : d < vm n) :
    (∃ i ∈ Ico 1 n, vm i = d) ∨
    (∃ i ∈ (Ico 1 n).filter fun i => vm i < vd1 i, vd1 i = d) ∨
    (∃ i ∈ (Ico 1 n).filter fun i => vs i < vm n, vs i = d) := by
  have hd_lt_μ : d < μ (n - 1) := by rwa [← vm_eq_μ hn]
  obtain ⟨i, hi, hid⟩ := usedDiff_of_lt_μ hd_lt_μ
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have h0 : vx 0 = 0 ∧ vy 0 = 0 ∧ vz 0 = 0 := by simp [vx, vy, vz, v_isMex.1]
    rcases hid with h | h | h <;> dsimp [vx, vy, vz] at h0 <;> omega
  · have hi_lt_n : i < n := by omega
    rcases hid with h | h | h
    · have hvd : vd1 i = d := h.symm
      have hle : vm i ≤ vd1 i := vd1_ge_vm hipos
      rcases eq_or_lt_of_le hle with heq | hlt
      · left
        exact ⟨i, mem_Ico.mpr ⟨hipos, hi_lt_n⟩, heq.trans hvd⟩
      · right; left
        exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hipos, hi_lt_n⟩, hlt⟩, hvd⟩
    · left
      exact ⟨i, mem_Ico.mpr ⟨hipos, hi_lt_n⟩, h.symm⟩
    · right; right
      have hvs : vs i = d := h.symm
      exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hipos, hi_lt_n⟩, hvs ▸ hd2⟩, hvs⟩

private lemma vm_count_and_bounds {n : ℕ} (hn : 1 ≤ n) :
    let D := (Ico 1 n).filter fun i => vm i < vd1 i
    let S := (Ico 1 n).filter fun i => vs i < vm n
    vm n = n + D.card + S.card ∧ n ≤ vm n ∧ vm n ≤ 4 * n := by
  classical
  let D := (Ico 1 n).filter fun i => vm i < vd1 i
  let S := (Ico 1 n).filter fun i => vs i < vm n
  let SM := (Ico 1 n).image vm
  let SD := D.image vd1
  let SS := S.image vs
  have hSM_sub : SM ⊆ Ico 1 (vm n) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨vm_pos hi1, vm_strictMono_pos hi1 hin⟩
  have hSD_sub : SD ⊆ Ico 1 (vm n) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    obtain ⟨hi1, hin⟩ := mem_Ico.mp (mem_filter.mp hi).1
    have hlt1 : 1 ≤ vd1 i := (vm_pos hi1).trans (vd1_ge_vm hi1)
    have hlt2 : vd1 i < vm (i + 1) := vd1_lt_vm_succ hi1
    have hle : vm (i + 1) ≤ vm n := by
      rcases eq_or_lt_of_le (show i + 1 ≤ n by omega) with heq | hlt
      · rw [heq]
      · exact (vm_strictMono_pos (by omega : 1 ≤ i + 1) hlt).le
    exact mem_Ico.mpr ⟨hlt1, hlt2.trans_le hle⟩
  have hSS_sub : SS ⊆ Ico 1 (vm n) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    obtain ⟨hiIco, hlt⟩ := mem_filter.mp hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hiIco).1
    have hpos : 1 ≤ vs i := by
      have := vs_eq_vd1_add_vm hi1
      have := vm_pos hi1
      omega
    exact mem_Ico.mpr ⟨hpos, hlt⟩
  have hunion : Ico 1 (vm n) = SM ∪ SD ∪ SS := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd1, hd2⟩ := mem_Ico.mp hd
      rcases diff_decomp hn hd1 hd2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem vm hi))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem vd1 hi))
      · exact mem_union_right _ (mem_image_of_mem vs hi)
    · intro hd
      rcases mem_union.mp hd with hmd | hs
      · rcases mem_union.mp hmd with hm | hdd
        · exact hSM_sub hm
        · exact hSD_sub hdd
      · exact hSS_sub hs
  have hdisjMD : Disjoint SM SD := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := mem_image.mp h2
    exact vm_ne_vd1 (mem_Ico.mp hi).1 (mem_Ico.mp (mem_filter.mp hj).1).1
      (mem_filter.mp hj).2 hij.symm
  have hdisjMS : Disjoint SM SS := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := mem_image.mp h2
    exact vm_ne_vs (mem_Ico.mp hi).1 (mem_Ico.mp (mem_filter.mp hj).1).1 hij.symm
  have hdisjDS : Disjoint SD SS := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := mem_image.mp h2
    exact vd1_ne_vs (mem_Ico.mp (mem_filter.mp hi).1).1
      (mem_Ico.mp (mem_filter.mp hj).1).1 hij.symm
  have hcardSM : SM.card = n - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((vm_strictMono_pos hi1 h).ne hij)
    · rfl
    · exact False.elim ((vm_strictMono_pos hj1 h).ne hij.symm)
  have hcardSD : SD.card = D.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Ico.mp (mem_filter.mp hi).1).1
    have hj1 : 1 ≤ j := (mem_Ico.mp (mem_filter.mp hj).1).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((vd1_strictMono_pos hi1 h).ne hij)
    · rfl
    · exact False.elim ((vd1_strictMono_pos hj1 h).ne hij.symm)
  have hcardSS : SS.card = S.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Ico.mp (mem_filter.mp hi).1).1
    have hj1 : 1 ≤ j := (mem_Ico.mp (mem_filter.mp hj).1).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((vs_strictMono_pos hi1 h).ne hij)
    · rfl
    · exact False.elim ((vs_strictMono_pos hj1 h).ne hij.symm)
  have hcard_eq : (Ico 1 (vm n)).card = SM.card + SD.card + SS.card := by
    rw [hunion]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjMS, hdisjDS⟩),
      Finset.card_union_of_disjoint hdisjMD]
  have hvm_pos : 1 ≤ vm n := vm_pos hn
  rw [Nat.card_Ico, hcardSM, hcardSD, hcardSS] at hcard_eq
  have hcount : vm n = n + D.card + S.card := by omega
  have hD_le : D.card ≤ n - 1 :=
    (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Ico])
  have hS_le : S.card ≤ n - 1 :=
    (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Ico])
  exact ⟨hcount, by omega, by omega⟩

private lemma bridge_bounds {n : ℕ} (hn : 1 ≤ n) :
    let Q := ((Icc 1 n).filter fun i => vm i < vy i - vx i).card
    let B := ((Icc 1 (vm n)).filter fun i => 2 * vm i ≤ vm n).card
    vm n ≤ n + Q + B ∧ n + Q + B ≤ vm n + 3 := by
  classical
  obtain ⟨hcount, hvm_ge_n, _⟩ := vm_count_and_bounds hn
  let D := (Ico 1 n).filter fun i => vm i < vd1 i
  let Qset := (Icc 1 n).filter fun i => vm i < vd1 i
  let S := (Ico 1 n).filter fun i => vs i < vm n
  let Bset := (Icc 1 (vm n)).filter fun i => 2 * vm i ≤ vm n
  change vm n = n + D.card + S.card at hcount
  have hD_le_Q : D.card ≤ Qset.card := by
    apply card_le_card
    intro i hi
    obtain ⟨hiIco, hlt⟩ := mem_filter.mp hi
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hiIco
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1, hin.le⟩, hlt⟩
  have hQ_le_D1 : Qset.card ≤ D.card + 1 := by
    have hsub : Qset ⊆ insert n D := by
      intro i hi
      obtain ⟨hiIcc, hlt⟩ := mem_filter.mp hi
      obtain ⟨hi1, hin⟩ := mem_Icc.mp hiIcc
      rcases eq_or_lt_of_le hin with rfl | hlt_n
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi1, hlt_n⟩, hlt⟩)
    exact (card_le_card hsub).trans (card_insert_le n D)
  have hS_sub_B : S ⊆ Bset := by
    intro i hi
    obtain ⟨hiIco, hvs⟩ := mem_filter.mp hi
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hiIco
    have h1 := vs_eq_vd1_add_vm hi1
    have h2 := vd1_ge_vm hi1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1, hin.le.trans hvm_ge_n⟩, by omega⟩
  have hS_le_B : S.card ≤ Bset.card := card_le_card hS_sub_B
  have hdiff_sub : (Bset \ S).image vm ⊆ Icc (vm n / 2 - 1) (vm n / 2) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    obtain ⟨hiB, hiS⟩ := mem_sdiff.mp hi
    obtain ⟨hiIcc, h2m⟩ := mem_filter.mp hiB
    obtain ⟨hi1, him⟩ := mem_Icc.mp hiIcc
    have hin : i < n := by
      by_contra! hni
      have hvm_le : vm n ≤ vm i := by
        rcases eq_or_lt_of_le hni with rfl | hlt
        · exact le_rfl
        · exact (vm_strictMono_pos hn hlt).le
      have := vm_pos hn
      omega
    have hnot_lt : ¬ vs i < vm n := by
      intro hlt
      exact hiS (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi1, hin⟩, hlt⟩)
    have hvs_ge : vm n ≤ vs i := Nat.le_of_not_lt hnot_lt
    have h1 := vs_eq_vd1_add_vm hi1
    have h2 := vd1_le_vm_add_two hi1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj_vm : Set.InjOn vm (Bset \ S : Finset ℕ) := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).1
    have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hj).1).1).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((vm_strictMono_pos hi1 h).ne hij)
    · rfl
    · exact False.elim ((vm_strictMono_pos hj1 h).ne hij.symm)
  have hdiff_card : (Bset \ S).card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hinj_vm]
    have hle := card_le_card hdiff_sub
    rw [Nat.card_Icc] at hle
    omega
  have hB_le_S2 : Bset.card ≤ S.card + 2 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hS_sub_B
    omega
  change vm n ≤ n + Qset.card + Bset.card ∧ n + Qset.card + Bset.card ≤ vm n + 3
  omega

theorem main_aux : OMA.R_arxiv_2412_08399_R1.H1 := by
  refine ⟨v, v_isMex, ?_⟩
  dsimp only
  intro n hn
  have hcnt_x := vx_count_and_upper hn
  have hcnt_m := vm_count_and_bounds hn
  have hbridge := bridge_bounds hn
  have hxy := vx_lt_vy hn
  have hyz := vy_lt_vz hn
  have hvd_ge := vd1_ge_vm hn
  have hvd_le := vd1_le_vm_add_two hn
  have hz_eq := vz_eq_vy_add_vm hn
  dsimp [vx, vy, vz, vm, vd1] at hcnt_x hcnt_m hbridge hxy hyz hvd_ge hvd_le hz_eq
  refine ⟨vx_ge n, hcnt_x.2, hcnt_m.2.1, hcnt_m.2.2, ?_, ?_, hz_eq,
    hbridge.1, hbridge.2, hcnt_x.1⟩
  · omega
  · omega

end OMA.P_arxiv_2412_08399_R1_H1

theorem OMA.solution : OMA.R_arxiv_2412_08399_R1.H1 :=
  OMA.P_arxiv_2412_08399_R1_H1.main_aux
