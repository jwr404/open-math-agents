import OMAReductions.R_mo_463658_R1

open OMA.S_mo_463658 OMA.R_mo_463658_R1

namespace OMA.P_mo_463658_R1_H2

open scoped Classical

private lemma adjacent_symm {u v : Vertex} (h : adjacent u v) : adjacent v u := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma adjacent_ydiff {u v : Vertex} (h : adjacent u v) :
    u.2 = v.2 ∨ u.2 + 1 = v.2 ∨ v.2 + 1 = u.2 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma accessible_symm {w r : ℕ} {a : CellColouring w r} {b : Bool} {u v : Vertex}
    (h : accessible a b u v) : accessible a b v u := by
  rcases h with ⟨hu, hv, hpath⟩
  refine ⟨hv, hu, ?_⟩
  clear hv
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, adjacent_symm hstep.2.2⟩ ih

private lemma accessible_trans {w r : ℕ} {a : CellColouring w r} {b : Bool} {u v z : Vertex}
    (h1 : accessible a b u v) (h2 : accessible a b v z) : accessible a b u z :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

private lemma accessible_ivt_top {w r : ℕ} {a : CellColouring w r} {u v : Vertex}
    (h : accessible a true u v) (hu : r + 1 ≤ u.2) (hv : v.2 ≤ r + 1) :
    ∃ x : ℕ, accessible a true u (x, r + 1) := by
  rcases h with ⟨hu_in, hv_in, hpath⟩
  clear hv_in
  induction hpath with
  | refl =>
    have hy : u = (u.1, r + 1) := Prod.ext rfl (by omega)
    refine ⟨u.1, hu_in, ?_, ?_⟩
    · rw [← hy]; exact hu_in
    · rw [← hy]
  | @tail p q hpq hstep ih =>
    by_cases hp : p.2 ≤ r + 1
    · exact ih hp
    · have hq : q = (q.1, r + 1) := Prod.ext rfl (by have := adjacent_ydiff hstep.2.2; omega)
      refine ⟨q.1, hu_in, ?_, ?_⟩
      · rw [← hq]; exact hstep.2.1
      · rw [← hq]; exact hpq.tail hstep

private lemma accessible_ivt_bot {w r : ℕ} {a : CellColouring w r} {u v : Vertex}
    (h : accessible a false u v) (hu : u.2 ≤ r) (hv : r ≤ v.2) :
    ∃ x : ℕ, accessible a false u (x, r) := by
  rcases h with ⟨hu_in, hv_in, hpath⟩
  clear hv_in
  induction hpath with
  | refl =>
    have hy : u = (u.1, r) := Prod.ext rfl (by omega)
    refine ⟨u.1, hu_in, ?_, ?_⟩
    · rw [← hy]; exact hu_in
    · rw [← hy]
  | @tail p q hpq hstep ih =>
    by_cases hp : r ≤ p.2
    · exact ih hp
    · have hq : q = (q.1, r) := Prod.ext rfl (by have := adjacent_ydiff hstep.2.2; omega)
      refine ⟨q.1, hu_in, ?_, ?_⟩
      · rw [← hq]; exact hstep.2.1
      · rw [← hq]; exact hpq.tail hstep

private def inTop {w r : ℕ} (a : CellColouring w r) (p : Vertex) : Prop :=
  ∃ z : ℕ, accessible a true p (z, 2 * r + 1)

private def inBot {w r : ℕ} (a : CellColouring w r) (p : Vertex) : Prop :=
  ∃ z : ℕ, accessible a false p (z, 0)

private lemma inTop_y {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a) {p : Vertex}
    (hp : inTop a p) : r + 2 ≤ p.2 := by
  by_contra hlt
  have hle : p.2 ≤ r + 1 := by omega
  rcases hp with ⟨z, hz⟩
  have hsym := accessible_symm hz
  obtain ⟨x, hx⟩ := accessible_ivt_top hsym (by omega) hle
  exact hno ⟨x, z, Or.inl (accessible_symm hx)⟩

private lemma inBot_y {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a) {p : Vertex}
    (hp : inBot a p) : p.2 < r := by
  by_contra hlt
  have hge : r ≤ p.2 := by omega
  rcases hp with ⟨z, hz⟩
  have hsym := accessible_symm hz
  obtain ⟨x, hx⟩ := accessible_ivt_bot hsym (by omega) hge
  exact hno ⟨x, z, Or.inr (accessible_symm hx)⟩

private noncomputable def modCol {w r : ℕ} (a : CellColouring w r) : CellColouring w r :=
  fun i j =>
    if inTop a (i.val + 1, j.val) then false
    else if inBot a (i.val + 1, j.val) then true
    else a i j

private lemma colour_modCol_eq {w r : ℕ} (a : CellColouring w r) (x y : ℕ) :
    colour (modCol a) x y =
      if inTop a (x, y) then false
      else if inBot a (x, y) then true
      else colour a x y := by
  by_cases hx : 0 < x ∧ x ≤ w
  · by_cases hy : y < 2 * r + 2
    · simp [colour, hx, hy, modCol, Nat.sub_add_cancel hx.1]
    · have hnt : ¬ inTop a (x, y) := fun ⟨_, h⟩ => hy h.1.2.2.1
      have hnb : ¬ inBot a (x, y) := fun ⟨_, h⟩ => hy h.1.2.2.1
      simp only [colour, hx, hy, ↓reduceDIte, hnt, hnb, ↓reduceIte]
  · have hnt : ¬ inTop a (x, y) := fun ⟨_, h⟩ => hx ⟨h.1.1, h.1.2.1⟩
    have hnb : ¬ inBot a (x, y) := fun ⟨_, h⟩ => hx ⟨h.1.1, h.1.2.1⟩
    simp only [colour, hx, ↓reduceDIte, hnt, hnb, ↓reduceIte]

private lemma colour_modCol_top {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a) (x : ℕ) :
    colour (modCol a) x (2 * r + 1) = false := by
  by_cases ht : inTop a (x, 2 * r + 1)
  · rw [colour_modCol_eq, if_pos ht]
  · by_cases hb : inBot a (x, 2 * r + 1)
    · exfalso
      have := inBot_y hno hb
      dsimp at this
      omega
    · rw [colour_modCol_eq, if_neg ht, if_neg hb]
      by_cases hx : 0 < x ∧ x ≤ w
      · by_cases hc : colour a x (2 * r + 1) = true
        · exfalso
          apply ht
          refine ⟨x, ?_, ?_, Relation.ReflTransGen.refl⟩
          · exact ⟨hx.1, hx.2, by omega, hc⟩
          · exact ⟨hx.1, hx.2, by omega, hc⟩
        · cases h : colour a x (2 * r + 1) <;> simp_all
      · simp only [colour, hx, ↓reduceDIte, decide_eq_false_iff_not]
        omega

private lemma colour_modCol_bot {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a) (x : ℕ) :
    colour (modCol a) x 0 = true := by
  by_cases ht : inTop a (x, 0)
  · exfalso
    have := inTop_y hno ht
    dsimp at this
    omega
  · by_cases hb : inBot a (x, 0)
    · rw [colour_modCol_eq, if_neg ht, if_pos hb]
    · rw [colour_modCol_eq, if_neg ht, if_neg hb]
      by_cases hx : 0 < x ∧ x ≤ w
      · by_cases hc : colour a x 0 = false
        · exfalso
          apply hb
          refine ⟨x, ?_, ?_, Relation.ReflTransGen.refl⟩
          · exact ⟨hx.1, hx.2, by omega, hc⟩
          · exact ⟨hx.1, hx.2, by omega, hc⟩
        · cases h : colour a x 0 <;> simp_all
      · simp only [colour, hx, ↓reduceDIte, decide_eq_true_eq]
        omega

private lemma not_inTop_of_adj_ne {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a)
    {p q : Vertex} (hqy : q.2 < 2 * r + 2) (hadj : adjacent p q)
    (hne : colour (modCol a) p.1 p.2 ≠ colour (modCol a) q.1 q.2) : ¬ inTop a p := by
  intro hp
  have hpy := inTop_y hno hp
  have hcp : colour (modCol a) p.1 p.2 = false := by
    rw [colour_modCol_eq, if_pos hp]
  have hcq : colour (modCol a) q.1 q.2 = true := by
    cases h : colour (modCol a) q.1 q.2
    · exact absurd (hcp.trans h.symm) hne
    · rfl
  have hqy_ge : r + 1 ≤ q.2 := by
    have := adjacent_ydiff hadj
    omega
  have hq_nt : ¬ inTop a q := by
    intro hqt
    rw [colour_modCol_eq, if_pos hqt] at hcq
    exact Bool.false_ne_true hcq
  have hq_nb : ¬ inBot a q := by
    intro hqb
    have := inBot_y hno hqb
    omega
  have hcq_orig : colour a q.1 q.2 = true := by
    rw [colour_modCol_eq, if_neg hq_nt, if_neg hq_nb] at hcq
    exact hcq
  by_cases hqx : 0 < q.1 ∧ q.1 ≤ w
  · apply hq_nt
    rcases hp with ⟨z, hz⟩
    refine ⟨z, accessible_trans ?_ hz⟩
    exact ⟨⟨hqx.1, hqx.2, hqy, hcq_orig⟩, hz.1,
      Relation.ReflTransGen.single ⟨⟨hqx.1, hqx.2, hqy, hcq_orig⟩, hz.1, adjacent_symm hadj⟩⟩
  · simp only [colour, hqx, ↓reduceDIte, decide_eq_true_eq] at hcq_orig
    omega

private lemma not_inBot_of_adj_ne {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a)
    {p q : Vertex} (hqy : q.2 < 2 * r + 2) (hadj : adjacent p q)
    (hne : colour (modCol a) p.1 p.2 ≠ colour (modCol a) q.1 q.2) : ¬ inBot a p := by
  intro hp
  have hpy := inBot_y hno hp
  have hp_nt : ¬ inTop a p := by
    intro hpt
    have := inTop_y hno hpt
    omega
  have hcp : colour (modCol a) p.1 p.2 = true := by
    rw [colour_modCol_eq, if_neg hp_nt, if_pos hp]
  have hcq : colour (modCol a) q.1 q.2 = false := by
    cases h : colour (modCol a) q.1 q.2
    · rfl
    · exact absurd (hcp.trans h.symm) hne
  have hqy_le : q.2 ≤ r := by
    have := adjacent_ydiff hadj
    omega
  have hq_nt : ¬ inTop a q := by
    intro hqt
    have := inTop_y hno hqt
    omega
  have hq_nb : ¬ inBot a q := by
    intro hqb
    rw [colour_modCol_eq, if_neg hq_nt, if_pos hqb] at hcq
    exact Bool.false_ne_true.symm hcq
  have hcq_orig : colour a q.1 q.2 = false := by
    rw [colour_modCol_eq, if_neg hq_nt, if_neg hq_nb] at hcq
    exact hcq
  by_cases hqx : 0 < q.1 ∧ q.1 ≤ w
  · apply hq_nb
    rcases hp with ⟨z, hz⟩
    refine ⟨z, accessible_trans ?_ hz⟩
    exact ⟨⟨hqx.1, hqx.2, hqy, hcq_orig⟩, hz.1,
      Relation.ReflTransGen.single ⟨⟨hqx.1, hqx.2, hqy, hcq_orig⟩, hz.1, adjacent_symm hadj⟩⟩
  · simp only [colour, hqx, ↓reduceDIte, decide_eq_false_iff_not] at hcq_orig
    omega

private lemma positiveEdge_of_modCol {w r : ℕ} {a : CellColouring w r} (hno : ¬ arm a)
    {u v : Vertex} (he : positiveEdge (modCol a) u v) : positiveEdge a u v := by
  rcases he with ⟨hv, h1, h2, h3, hne⟩ | ⟨hv, h1, h2, h3, h4, hne⟩
  · left
    refine ⟨hv, h1, h2, h3, ?_⟩
    have hadj : adjacent (u.1, u.2 - 1) (u.1, u.2) :=
      Or.inr (Or.inl (by ext <;> dsimp <;> omega))
    have h1nt := not_inTop_of_adj_ne hno (by omega) hadj hne
    have h1nb := not_inBot_of_adj_ne hno (by omega) hadj hne
    have h2nt := not_inTop_of_adj_ne hno (by omega) (adjacent_symm hadj) hne.symm
    have h2nb := not_inBot_of_adj_ne hno (by omega) (adjacent_symm hadj) hne.symm
    rw [colour_modCol_eq, if_neg h1nt, if_neg h1nb,
        colour_modCol_eq, if_neg h2nt, if_neg h2nb] at hne
    exact hne
  · right
    refine ⟨hv, h1, h2, h3, h4, ?_⟩
    have hadj : adjacent (u.1 - 1, u.2) (u.1, u.2) :=
      Or.inl (by ext <;> dsimp <;> omega)
    have h1nt := not_inTop_of_adj_ne hno (by omega) hadj hne
    have h1nb := not_inBot_of_adj_ne hno (by omega) hadj hne
    have h2nt := not_inTop_of_adj_ne hno (by omega) (adjacent_symm hadj) hne.symm
    have h2nb := not_inBot_of_adj_ne hno (by omega) (adjacent_symm hadj) hne.symm
    rw [colour_modCol_eq, if_neg h1nt, if_neg h1nb,
        colour_modCol_eq, if_neg h2nt, if_neg h2nb] at hne
    exact hne

private inductive Dir
  | E | N | W | S
  deriving DecidableEq

private instance : Finite Dir :=
  Finite.of_injective
    (fun | .E => (0 : Fin 4) | .N => 1 | .W => 2 | .S => 3)
    (by intro a b; cases a <;> cases b <;> decide)

private def turnRight : Dir → Dir
  | .E => .S
  | .S => .W
  | .W => .N
  | .N => .E

private def turnLeft : Dir → Dir
  | .E => .N
  | .N => .W
  | .W => .S
  | .S => .E

private structure DEdge where
  x : ℕ
  y : ℕ
  d : Dir
  deriving DecidableEq

private def dst (e : DEdge) : Vertex :=
  match e.d with
  | .E => (e.x + 1, e.y)
  | .N => (e.x, e.y + 1)
  | .W => (e.x - 1, e.y)
  | .S => (e.x, e.y - 1)

private def rightCell (e : DEdge) : Vertex :=
  match e.d with
  | .E => (e.x, e.y - 1)
  | .N => (e.x, e.y)
  | .W => (e.x - 1, e.y)
  | .S => (e.x - 1, e.y - 1)

private def leftCell (e : DEdge) : Vertex :=
  match e.d with
  | .E => (e.x, e.y)
  | .N => (e.x - 1, e.y)
  | .W => (e.x - 1, e.y - 1)
  | .S => (e.x, e.y - 1)

private def Valid {w r : ℕ} (c : CellColouring w r) (e : DEdge) : Prop :=
  match e.d with
  | .E => e.x < w + 2 ∧ 1 ≤ e.y ∧ e.y ≤ 2 * r + 1 ∧
      colour c e.x (e.y - 1) = true ∧ colour c e.x e.y = false
  | .N => 0 < e.x ∧ e.x < w + 2 ∧ 1 ≤ e.y ∧ e.y < 2 * r + 1 ∧
      colour c e.x e.y = true ∧ colour c (e.x - 1) e.y = false
  | .W => 0 < e.x ∧ e.x ≤ w + 2 ∧ 1 ≤ e.y ∧ e.y ≤ 2 * r + 1 ∧
      colour c (e.x - 1) e.y = true ∧ colour c (e.x - 1) (e.y - 1) = false
  | .S => 0 < e.x ∧ e.x < w + 2 ∧ 1 < e.y ∧ e.y ≤ 2 * r + 1 ∧
      colour c (e.x - 1) (e.y - 1) = true ∧ colour c e.x (e.y - 1) = false

private lemma valid_edge {w r : ℕ} {c : CellColouring w r} {e : DEdge} (hv : Valid c e) :
    positiveEdge c (e.x, e.y) (dst e) ∨ positiveEdge c (dst e) (e.x, e.y) := by
  rcases e with ⟨x, y, d⟩
  cases d <;> simp only [Valid] at hv
  · left; left
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨rfl, h1, h2, h3, by rw [h4, h5]; decide⟩
  · left; right
    rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨rfl, h1, h2, h3, h4, by rw [h5, h6]; decide⟩
  · right; left
    rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only [dst]
    refine ⟨?_, by omega, h3, h4, by rw [h5, h6]; decide⟩
    ext <;> dsimp <;> omega
  · right; right
    rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only [dst]
    refine ⟨?_, h1, h2, by omega, by omega, by rw [h5, h6]; decide⟩
    ext <;> dsimp <;> omega

private def stepEdge {w r : ℕ} (c : CellColouring w r) (e : DEdge) : DEdge :=
  let v := dst e
  let aR := rightCell ⟨v.1, v.2, e.d⟩
  let aL := leftCell ⟨v.1, v.2, e.d⟩
  if colour c aR.1 aR.2 = false then ⟨v.1, v.2, turnRight e.d⟩
  else if colour c aL.1 aL.2 = false then ⟨v.1, v.2, e.d⟩
  else ⟨v.1, v.2, turnLeft e.d⟩

private lemma colour_left_boundary {w r : ℕ} (c : CellColouring w r) (y : ℕ) :
    colour c 0 y = decide (y ≤ r) := by
  simp [colour]

private lemma colour_right_boundary {w r : ℕ} (c : CellColouring w r) (y : ℕ) :
    colour c (w + 1) y = decide (y ≤ r) := by
  have h : ¬ (0 < w + 1 ∧ w + 1 ≤ w) := by omega
  simp [colour, h]

private lemma dst_in_interior {w r : ℕ} {c : CellColouring w r}
    (htop : ∀ x, colour c x (2 * r + 1) = false)
    (hbot : ∀ x, colour c x 0 = true)
    {e : DEdge} (hv : Valid c e) (hnot : dst e ≠ (w + 2, r + 1)) :
    1 ≤ (dst e).1 ∧ (dst e).1 ≤ w + 1 ∧ 1 ≤ (dst e).2 ∧ (dst e).2 ≤ 2 * r + 1 := by
  rcases e with ⟨x, y, d⟩
  cases d <;> simp only [Valid] at hv
  · rcases hv with ⟨h1, h2, h3, h4, h5⟩
    simp only [dst] at hnot ⊢
    refine ⟨by omega, ?_, h2, h3⟩
    by_contra hgt
    have hx : x = w + 1 := by omega
    subst hx
    rw [colour_right_boundary] at h4 h5
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h4 h5
    exact hnot (by ext <;> dsimp <;> omega)
  · rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [dst]
    omega
  · rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [dst]
    refine ⟨?_, by omega, h3, h4⟩
    by_contra hlt
    have hx : x = 1 := by omega
    subst hx
    simp only [Nat.sub_self] at h5 h6
    rw [colour_left_boundary] at h5 h6
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h5 h6
    omega
  · rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [dst]
    omega

private lemma stepEdge_valid {w r : ℕ} {c : CellColouring w r}
    (htop : ∀ x, colour c x (2 * r + 1) = false)
    (hbot : ∀ x, colour c x 0 = true)
    {e : DEdge} (hv : Valid c e) (hnot : dst e ≠ (w + 2, r + 1)) :
    Valid c (stepEdge c e) := by
  have hint := dst_in_interior htop hbot hv hnot
  rcases e with ⟨x, y, d⟩
  cases d <;> simp only [Valid] at hv
  · rcases hv with ⟨h1, h2, h3, h4, h5⟩
    simp only [dst] at hint
    unfold stepEdge
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft]
    split_ifs with hR hL <;> dsimp only [Valid]
    · refine ⟨by omega, by omega, ?_, h3, ?_, hR⟩
      · by_contra hle
        have hy1 : y = 1 := by omega
        subst hy1
        simp only [Nat.sub_self] at hR
        exact Bool.false_ne_true.symm ((hbot (x + 1)).symm.trans hR)
      · simpa [Nat.add_sub_cancel] using h4
    · have hRt : colour c (x + 1) (y - 1) = true := by
        cases h : colour c (x + 1) (y - 1) <;> simp_all
      exact ⟨by omega, h2, h3, hRt, hL⟩
    · have hLt : colour c (x + 1) y = true := by
        cases h : colour c (x + 1) y <;> simp_all
      refine ⟨by omega, by omega, h2, ?_, hLt, by simpa [Nat.add_sub_cancel] using h5⟩
      by_contra hge
      have hy : y = 2 * r + 1 := by omega
      subst hy
      exact Bool.false_ne_true ((htop (x + 1)).symm.trans hLt)
  · rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [dst] at hint
    unfold stepEdge
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft]
    split_ifs with hR hL <;> dsimp only [Valid]
    · refine ⟨by omega, by omega, by omega, ?_, hR⟩
      simpa [Nat.add_sub_cancel] using h5
    · have hRt : colour c x (y + 1) = true := by
        cases h : colour c x (y + 1) <;> simp_all
      refine ⟨h1, h2, by omega, ?_, hRt, hL⟩
      by_contra hge
      have hy : y + 1 = 2 * r + 1 := by omega
      rw [hy] at hRt
      exact Bool.false_ne_true ((htop x).symm.trans hRt)
    · have hLt : colour c (x - 1) (y + 1) = true := by
        cases h : colour c (x - 1) (y + 1) <;> simp_all
      refine ⟨h1, by omega, by omega, by omega, hLt, ?_⟩
      simpa [Nat.add_sub_cancel] using h6
  · rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [dst] at hint
    unfold stepEdge
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft]
    split_ifs with hR hL <;> dsimp only [Valid]
    · refine ⟨by omega, by omega, h3, ?_, ?_, hR⟩
      · by_contra hge
        have hy : y = 2 * r + 1 := by omega
        subst hy
        exact Bool.false_ne_true ((htop (x - 1)).symm.trans h5)
      · exact h5
    · have hRt : colour c (x - 1 - 1) y = true := by
        cases h : colour c (x - 1 - 1) y <;> simp_all
      exact ⟨by omega, by omega, h3, h4, hRt, hL⟩
    · have hLt : colour c (x - 1 - 1) (y - 1) = true := by
        cases h : colour c (x - 1 - 1) (y - 1) <;> simp_all
      refine ⟨by omega, by omega, ?_, h4, hLt, h6⟩
      by_contra hle
      have hy : y = 1 := by omega
      subst hy
      simp only [Nat.sub_self] at h6
      exact Bool.false_ne_true.symm ((hbot (x - 1)).symm.trans h6)
  · rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [dst] at hint
    unfold stepEdge
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft]
    split_ifs with hR hL <;> dsimp only [Valid]
    · exact ⟨h1, by omega, by omega, by omega, h5, hR⟩
    · have hRt : colour c (x - 1) (y - 1 - 1) = true := by
        cases h : colour c (x - 1) (y - 1 - 1) <;> simp_all
      refine ⟨h1, h2, ?_, by omega, hRt, hL⟩
      by_contra hle
      have hy : y - 1 = 1 := by omega
      rw [hy] at hL
      simp only [Nat.sub_self] at hL
      exact Bool.false_ne_true.symm ((hbot x).symm.trans hL)
    · have hLt : colour c x (y - 1 - 1) = true := by
        cases h : colour c x (y - 1 - 1) <;> simp_all
      exact ⟨by omega, by omega, by omega, hLt, h6⟩

private lemma stepEdge_xy {w r : ℕ} (c : CellColouring w r) (e : DEdge) :
    ((stepEdge c e).x, (stepEdge c e).y) = dst e := by
  unfold stepEdge
  dsimp only
  split_ifs <;> rfl

private lemma stepEdge_inj {w r : ℕ} {c : CellColouring w r}
    (htop : ∀ x, colour c x (2 * r + 1) = false)
    (hbot : ∀ x, colour c x 0 = true)
    {e₁ e₂ : DEdge} (hv₁ : Valid c e₁) (hv₂ : Valid c e₂)
    (hn₁ : dst e₁ ≠ (w + 2, r + 1)) (hn₂ : dst e₂ ≠ (w + 2, r + 1))
    (heq : stepEdge c e₁ = stepEdge c e₂) : e₁ = e₂ := by
  have hdst : dst e₁ = dst e₂ := by
    rw [← stepEdge_xy c e₁, ← stepEdge_xy c e₂, heq]
  have hint₁ := dst_in_interior htop hbot hv₁ hn₁
  rcases e₁ with ⟨x₁, y₁, d₁⟩
  rcases e₂ with ⟨x₂, y₂, d₂⟩
  cases d₁ <;> cases d₂ <;> simp only [Valid] at hv₁ hv₂
  · simp only [dst, Prod.mk.injEq] at hdst
    have hx : x₁ = x₂ := by omega
    have hy : y₁ = y₂ := hdst.2
    subst hx; subst hy; rfl
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, h4, _⟩
    rcases hv₂ with ⟨_, _, _, _, _, h6⟩
    have hx : x₁ = x₂ - 1 := by omega
    have hy : y₁ - 1 = y₂ := by omega
    rw [hx, hy] at h4
    exact absurd (h4.symm.trans h6) Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, h4, h5⟩
    rcases hv₂ with ⟨_, _, _, _, h5', h6'⟩
    have hdir := congrArg DEdge.d heq
    unfold stepEdge at hdir
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft] at hdir
    have hx1 : x₂ - 1 = x₁ + 1 := by omega
    have hx2 : x₂ - 1 - 1 = x₁ := by omega
    have hy : y₂ = y₁ := hdst.2.symm
    simp only [hx1, hx2, hy] at hdir h5' h6'
    simp [h6', h5] at hdir
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5⟩
    rcases hv₂ with ⟨_, _, _, _, h5', _⟩
    have hx : x₁ = x₂ - 1 := by omega
    have hy : y₁ = y₂ - 1 := by omega
    rw [hx, hy] at h5
    exact absurd (h5'.symm.trans h5) Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, _, h6⟩
    rcases hv₂ with ⟨_, _, _, h4, _⟩
    have hx : x₂ = x₁ - 1 := by omega
    have hy : y₂ - 1 = y₁ := by omega
    rw [hx, hy] at h4
    exact absurd (h4.symm.trans h6) Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    have hx : x₁ = x₂ := hdst.1
    have hy : y₁ = y₂ := by omega
    subst hx; subst hy; rfl
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5, _⟩
    rcases hv₂ with ⟨_, _, _, _, _, h6'⟩
    have hx : x₁ = x₂ - 1 := by omega
    have hy : y₁ = y₂ - 1 := by omega
    rw [hx, hy] at h5
    exact absurd (h5.symm.trans h6') Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5, h6⟩
    rcases hv₂ with ⟨_, _, _, _, h5', h6'⟩
    have hdir := congrArg DEdge.d heq
    unfold stepEdge at hdir
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft] at hdir
    have hx : x₂ = x₁ := hdst.1.symm
    have hy1 : y₂ - 1 = y₁ + 1 := by omega
    have hy2 : y₂ - 1 - 1 = y₁ := by omega
    simp only [hx, hy1, hy2] at hdir h5' h6'
    simp [h6', h6] at hdir
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5, h6⟩
    rcases hv₂ with ⟨_, _, _, h4', h5'⟩
    have hdir := congrArg DEdge.d heq
    unfold stepEdge at hdir
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft] at hdir
    have hx1 : x₁ - 1 = x₂ + 1 := by omega
    have hx2 : x₁ - 1 - 1 = x₂ := by omega
    have hy : y₁ = y₂ := hdst.2
    simp only [hx1, hx2, hy] at hdir h5 h6
    simp [h6, h5'] at hdir
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, _, h6⟩
    rcases hv₂ with ⟨_, _, _, _, h5', _⟩
    have hx : x₂ = x₁ - 1 := by omega
    have hy : y₂ = y₁ - 1 := by omega
    rw [hx, hy] at h5'
    exact absurd (h5'.symm.trans h6) Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨h1, _, _, _, _, _⟩
    rcases hv₂ with ⟨h1', _, _, _, _, _⟩
    have hx : x₁ = x₂ := by omega
    have hy : y₁ = y₂ := hdst.2
    subst hx; subst hy; rfl
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5, _⟩
    rcases hv₂ with ⟨_, _, _, _, _, h6'⟩
    have hx : x₁ - 1 = x₂ := by omega
    have hy : y₁ = y₂ - 1 := by omega
    rw [hx, hy] at h5
    exact absurd (h5.symm.trans h6') Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5, _⟩
    rcases hv₂ with ⟨_, _, _, _, h5'⟩
    have hx : x₂ = x₁ - 1 := by omega
    have hy : y₂ = y₁ - 1 := by omega
    rw [hx, hy] at h5'
    exact absurd (h5.symm.trans h5') Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, h5, h6⟩
    rcases hv₂ with ⟨_, _, _, _, h5', h6'⟩
    have hdir := congrArg DEdge.d heq
    unfold stepEdge at hdir
    dsimp only [dst, rightCell, leftCell, turnRight, turnLeft] at hdir
    have hx : x₁ = x₂ := hdst.1
    have hy1 : y₁ - 1 = y₂ + 1 := by omega
    have hy2 : y₁ - 1 - 1 = y₂ := by omega
    simp only [hx, hy1, hy2] at hdir h5 h6
    simp [h6, h6'] at hdir
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, _, _, _, h6⟩
    rcases hv₂ with ⟨_, _, _, _, h5', _⟩
    have hx : x₂ - 1 = x₁ := by omega
    have hy : y₂ = y₁ - 1 := by omega
    rw [hx, hy] at h5'
    exact absurd (h5'.symm.trans h6) Bool.false_ne_true.symm
  · simp only [dst, Prod.mk.injEq] at hdst
    rcases hv₁ with ⟨_, _, h3, _, _, _⟩
    rcases hv₂ with ⟨_, _, h3', _, _, _⟩
    have hx : x₁ = x₂ := hdst.1
    have hy : y₁ = y₂ := by omega
    subst hx; subst hy; rfl

private lemma crossing_of_bounded_rows {w r : ℕ} (c : CellColouring w r)
    (htop : ∀ x, colour c x (2 * r + 1) = false)
    (hbot : ∀ x, colour c x 0 = true) : crossing c := by
  let e₀ : DEdge := ⟨0, r + 1, .E⟩
  have hv₀ : Valid c e₀ := by
    simp [e₀, Valid, colour]
    omega
  let walk : ℕ → DEdge := fun k => (stepEdge c)^[k] e₀
  have hreach : ∃ k : ℕ, dst (walk k) = (w + 2, r + 1) := by
    by_contra hnever
    push Not at hnever
    have hval : ∀ k : ℕ, Valid c (walk k) := by
      intro k
      induction k with
      | zero => exact hv₀
      | succ k ih =>
        rw [show walk (k + 1) = stepEdge c (walk k) by simp [walk, Function.iterate_succ_apply']]
        exact stepEdge_valid htop hbot ih (hnever k)
    have hxb : ∀ k : ℕ, (walk k).x < w + 3 := by
      intro k
      have hk := hval k
      cases h : (walk k).d <;> simp [Valid, h] at hk <;> omega
    have hyb : ∀ k : ℕ, (walk k).y < 2 * r + 2 := by
      intro k
      have hk := hval k
      cases h : (walk k).d <;> simp [Valid, h] at hk <;> omega
    let f : ℕ → Fin (w + 3) × Fin (2 * r + 2) × Dir :=
      fun k => (⟨(walk k).x, hxb k⟩, ⟨(walk k).y, hyb k⟩, (walk k).d)
    obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hweq : walk i = walk j := by
      have h1 := congrArg (fun t => t.1.val) hfeq
      have h2 := congrArg (fun t => t.2.1.val) hfeq
      have h3 := congrArg (fun t => t.2.2) hfeq
      cases hi : walk i
      cases hj : walk j
      simp [f, hi, hj] at h1 h2 h3
      simp [h1, h2, h3]
    have hpair : ∃ m n : ℕ, m < n ∧ walk m = walk n := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, hweq⟩
      · exact ⟨j, i, h, hweq.symm⟩
    rcases hpair with ⟨m, n, hmn, hmn_eq⟩
    have hzero : ∃ d : ℕ, 0 < d ∧ walk 0 = walk d := by
      induction m generalizing n with
      | zero => exact ⟨n, hmn, hmn_eq⟩
      | succ m ih =>
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hstep : stepEdge c (walk m) = stepEdge c (walk n') := by
          simpa [walk, Function.iterate_succ_apply'] using hmn_eq
        have heq' := stepEdge_inj htop hbot (hval m) (hval n') (hnever m) (hnever n') hstep
        exact ih n' (by omega) heq'
    rcases hzero with ⟨d, hd, h0d⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hstep0 : e₀ = stepEdge c (walk k) := by
      simpa [walk, Function.iterate_succ_apply'] using h0d
    have hxy := congrArg (fun e => (e.x, e.y)) hstep0
    rw [stepEdge_xy] at hxy
    have hint := dst_in_interior htop hbot (hval k) (hnever k)
    have h0x : (dst (walk k)).1 = 0 := congrArg Prod.fst hxy.symm
    omega
  have hmin : ∃ k : ℕ, dst (walk k) = (w + 2, r + 1) ∧
      ∀ j < k, dst (walk j) ≠ (w + 2, r + 1) := by
    classical
    let k0 := Nat.find hreach
    exact ⟨k0, Nat.find_spec hreach, fun j hj => Nat.find_min hreach hj⟩
  rcases hmin with ⟨k, hk, hlt⟩
  have hpath : ∀ j ≤ k, Valid c (walk j) ∧
      Relation.ReflTransGen (fun u v => positiveEdge c u v ∨ positiveEdge c v u)
        (0, r + 1) (dst (walk j)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨hv₀, Relation.ReflTransGen.single ?_⟩
      exact valid_edge hv₀
    | succ j ih =>
      obtain ⟨hvj, hpj⟩ := ih (by omega)
      have hjne : dst (walk j) ≠ (w + 2, r + 1) := hlt j (by omega)
      have hvj1 : Valid c (walk (j + 1)) := by
        rw [show walk (j + 1) = stepEdge c (walk j) by simp [walk, Function.iterate_succ_apply']]
        exact stepEdge_valid htop hbot hvj hjne
      refine ⟨hvj1, ?_⟩
      have hsrc : ((walk (j + 1)).x, (walk (j + 1)).y) = dst (walk j) := by
        rw [show walk (j + 1) = stepEdge c (walk j) by simp [walk, Function.iterate_succ_apply']]
        exact stepEdge_xy c (walk j)
      have hedge := valid_edge hvj1
      rw [hsrc] at hedge
      exact hpj.tail hedge
  have hfinal := (hpath k le_rfl).2
  rw [hk] at hfinal
  exact hfinal

end OMA.P_mo_463658_R1_H2

theorem OMA.solution : OMA.R_mo_463658_R1.H2 := by
  intro w r a hnc
  by_contra hna
  have hcross' : crossing (OMA.P_mo_463658_R1_H2.modCol a) :=
    OMA.P_mo_463658_R1_H2.crossing_of_bounded_rows
      (OMA.P_mo_463658_R1_H2.modCol a)
      (OMA.P_mo_463658_R1_H2.colour_modCol_top hna)
      (OMA.P_mo_463658_R1_H2.colour_modCol_bot hna)
  apply hnc
  unfold crossing at hcross' ⊢
  generalize (w + 2, r + 1) = target at hcross' ⊢
  induction hcross' with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    refine ih.tail ?_
    rcases h with h | h
    · exact Or.inl (OMA.P_mo_463658_R1_H2.positiveEdge_of_modCol hna h)
    · exact Or.inr (OMA.P_mo_463658_R1_H2.positiveEdge_of_modCol hna h)

