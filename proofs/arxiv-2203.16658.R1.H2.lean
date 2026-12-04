import OMAReductions.R_arxiv_2203_16658_R1

-- Step arxiv-2203.16658.R1.H2: hypothesis H2 of reduction arxiv-2203.16658.R1
-- Credit: @jwr404
-- H2 := ∀ (G : Type) [AddCommGroup G] (S : Finset G), (0 : G) ∉ S → 4 ≤ S.card → S.card ≤ 9 → Sequenceable S

namespace OMA.Arxiv2203H2

open OMA.S_arxiv_2203_16658

/-! ## Part 1: Bitmask primitives and Cert verifier -/

inductive Cert
  | P (code : Nat)
  | I (v : Nat)
  | B (x : Nat) (o i : Cert)
  | O (x : Nat) (tw : List Nat) (o i : Cert)
  | U (a b : Nat) (c : Cert)
  | D (a b : Nat) (c : Cert)
  | Ms (ms : List Nat) (c : Cert)
  | u (a b : Nat)
  | d (a b : Nat)
  | f (m : Nat)

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (if m.testBit k then 1 else 0) + popcount k m

def full (n : Nat) : Nat := (1 <<< n) - 1

def twinMaskAux (i j : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' :=
      if k == i then acc <<< (1 <<< k)
      else if k == j then acc
      else acc ||| (acc <<< (1 <<< k))
    twinMaskAux i j k acc'

def twinMask (n i j : Nat) : Nat := twinMaskAux i j n 1

def isTwin (n i j inB forbB : Nat) : Bool :=
  if i < j && j < n then
    let tm := twinMask n i j
    let d := (1 <<< j) - (1 <<< i)
    let tm2 := tm <<< d
    (((inB &&& tm) <<< d) == (inB &&& tm2)) &&
    (((forbB &&& tm) <<< d) == (forbB &&& tm2))
  else false

def applySwapBitset (n i j bs : Nat) : Nat :=
  let tm := twinMask n i j
  let d := (1 <<< j) - (1 <<< i)
  let tm2 := tm <<< d
  bs ||| ((bs &&& tm) <<< d) ||| ((bs &&& tm2) >>> d)

def expandOnce (n : Nat) : List Nat → Nat → Nat
  | [], bs => bs
  | p :: ps, bs => expandOnce n ps (applySwapBitset n (p / 9) (p % 9) bs)

def expandOrb (n : Nat) (tw : List Nat) : Nat → Nat → Nat
  | 0, bs => bs
  | fuel + 1, bs =>
    let bs' := expandOnce n tw bs
    if bs' == bs then bs else expandOrb n tw fuel bs'

def hasBitAux (v : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if k == v then acc <<< (1 <<< k) else acc ||| (acc <<< (1 <<< k))
    hasBitAux v k acc'

def containingMask (n v : Nat) : Nat :=
  let hb := hasBitAux v n 1
  hb ^^^ (1 <<< (1 <<< v)) ^^^ (1 <<< full n)

def forbidBySwap (n m i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc' := if !m.testBit j then acc ||| (1 <<< (m ^^^ (1 <<< i) ^^^ (1 <<< j))) else acc
    forbidBySwap n m i j acc'

def forbidByAux (n m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc1 := acc ||| (1 <<< (m ^^^ (1 <<< i)))
    let acc2 := if m.testBit i then forbidBySwap n m i n acc1 else acc1
    forbidByAux n m i acc2

def forbidBy (n m : Nat) : Nat :=
  forbidByAux n m n (1 <<< (full n ^^^ m))

def checkBigLoop (n forbB m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | fuel + 1, sub =>
    let oth := m ^^^ sub
    let ok :=
      if sub < oth then
        popcount n sub < 2 || popcount n oth < 2 || forbB.testBit sub || forbB.testBit oth
      else true
    ok && checkBigLoop n forbB m fuel ((sub - 1) &&& m)

def checkBig (n r forbB m : Nat) : Bool :=
  let pc := popcount n m
  r < pc && m < (1 <<< n) &&
  checkBigLoop n forbB m (1 <<< pc) ((m - 1) &&& m)

def checkBigList (n r : Nat) : List Nat → Nat → Option Nat
  | [], forbB => some forbB
  | m :: ms, forbB =>
    if checkBig n r forbB m then checkBigList n r ms (forbB ||| (1 <<< m))
    else none

def extractNth : Nat → List Nat → Option (Nat × List Nat)
  | _, [] => none
  | 0, x :: xs => some (x, xs)
  | k + 1, x :: xs =>
    match extractNth k xs with
    | none => none
    | some (y, ys) => some (y, x :: ys)

def lehmerDigitsAux : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | k + 1, radix, code, acc => lehmerDigitsAux k (radix + 1) (code / radix) ((code % radix) :: acc)

def applyDigits : List Nat → List Nat → Option (List Nat)
  | [], _ => some []
  | d :: ds, avail =>
    match extractNth d avail with
    | none => none
    | some (x, avail') =>
      match applyDigits ds avail' with
      | none => none
      | some rest => some (x :: rest)

def decodePerm (n code : Nat) : Option (List Nat) :=
  applyDigits (lehmerDigitsAux n 1 code []) (List.range n)

def checkPermBlocks (n forbB : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, pos =>
    let rec go (rem : List Nat) (cur : Nat) (len : Nat) : Bool :=
      match rem with
      | [] => true
      | y :: ys =>
        let cur' := cur ||| (1 <<< y)
        let len' := len + 1
        let ok := if pos == 0 && len' == n then true else forbB.testBit cur'
        ok && go ys cur' len'
    go xs (1 <<< x) 1 && checkPermBlocks n forbB xs (pos + 1)

def checkTwins (n inB forbB : Nat) : List Nat → Bool
  | [] => true
  | p :: ps => isTwin n (p / 9) (p % 9) inB forbB && checkTwins n inB forbB ps

def checkCert (n r : Nat) (inB forbB : Nat) : Cert → Bool
  | .P code =>
    match decodePerm n code with
    | some p => checkPermBlocks n forbB p 0
    | none => false
  | .I v =>
    v < n && (containingMask n v &&& forbB) == containingMask n v
  | .B x cOut cIn =>
    x < full n && 2 ≤ popcount n x &&
    checkCert n r inB (forbB ||| (1 <<< x)) cOut &&
    checkCert n r (inB ||| (1 <<< x)) (forbB ||| forbidBy n x) cIn
  | .O x tw cOut cIn =>
    x < full n && 2 ≤ popcount n x &&
    checkTwins n inB forbB tw &&
    let orbB := expandOrb n tw 16 (1 <<< x)
    checkCert n r inB (forbB ||| orbB) cOut &&
    checkCert n r (inB ||| (1 <<< x)) (forbB ||| forbidBy n x) cIn
  | .U a b c =>
    let u := a ||| b
    inB.testBit a && inB.testBit b && (a &&& b) == 0 && u < full n &&
    checkCert n r (inB ||| (1 <<< u)) (forbB ||| forbidBy n u) c
  | .D a b c =>
    let d := b ^^^ a
    inB.testBit a && inB.testBit b && (a &&& b) == a && a != b && 2 ≤ popcount n d &&
    checkCert n r (inB ||| (1 <<< d)) (forbB ||| forbidBy n d) c
  | .Ms ms c =>
    match checkBigList n r ms forbB with
    | some forbB' => checkCert n r inB forbB' c
    | none => false
  | .u a b =>
    let uv := a ||| b
    inB.testBit a && inB.testBit b && (a &&& b) == 0 && (uv == full n || forbB.testBit uv)
  | .d a b =>
    let dv := b ^^^ a
    inB.testBit a && inB.testBit b && (a &&& b) == a && a != b && (popcount n dv < 2 || forbB.testBit dv)
  | .f m =>
    inB.testBit m && forbB.testBit m

def initForb (n r : Nat) : Nat :=
  let m0 := (1 <<< r) - 1
  (((1 <<< m0) - 1) ^^^ 1) ||| forbidBy n m0

def runCert (n r : Nat) (c : Cert) : Bool :=
  let m0 := (1 <<< r) - 1
  checkCert n r (1 <<< m0) (initForb n r) c

/-! ## Part 2: Diffuse posets and Admissible orderings -/

structure Diffuse (n : Nat) (P : Nat → Prop) : Prop where
  lt_pow : ∀ m, P m → m < 2 ^ n
  card_ge_two : ∀ m, P m → 2 ≤ popcount n m
  disj_union : ∀ a b, P a → P b → a &&& b = 0 → P (a ||| b)
  sub_diff : ∀ a b, P a → P b → a &&& b = a → a ≠ b → P (b ^^^ a)
  no_swap : ∀ m i j, P m → i < n → j < n → m.testBit i = true → m.testBit j = false →
              ¬ P (m ^^^ (1 <<< i) ^^^ (1 <<< j))

def listMask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| listMask xs

def blockMask (π : List Nat) (i j : Nat) : Nat :=
  listMask ((π.drop i).take (j - i))

def Admissible (n : Nat) (P : Nat → Prop) : Prop :=
  ∃ π : List Nat, π.length = n ∧ π.Nodup ∧ (∀ x ∈ π, x < n) ∧
    ∀ i j, i < j → j ≤ n → (i = 0 → j ≠ n) → ¬ P (blockMask π i j)

def MaxAtom (n r : Nat) (P : Nat → Prop) : Prop :=
  ∀ m, P m → r < popcount n m →
    ∃ a, a ≠ 0 ∧ a ≠ m ∧ a &&& m = a ∧ P a ∧ P (m ^^^ a)

/-! ## Part 3: Basic bitwise lemmas -/

lemma full_eq (n : Nat) : full n = 2 ^ n - 1 := by
  simp [full, Nat.shiftLeft_eq]

lemma testBit_one_shiftLeft (k i : Nat) : (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

lemma testBit_full (n i : Nat) : (full n).testBit i = decide (i < n) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

lemma lt_two_pow_iff (n m : Nat) : m < 2 ^ n ↔ ∀ i ≥ n, m.testBit i = false := by
  constructor
  · intro hm i hi
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hi))
  · intro h
    by_contra! hge
    have hpos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos n) hge
    have hlog : n ≤ Nat.log2 m := (Nat.le_log2 hpos.ne').mpr hge
    have htb : m.testBit (Nat.log2 m) = true := Nat.testBit_log2 hpos.ne'
    rw [h (Nat.log2 m) hlog] at htb
    exact Bool.false_ne_true htb

lemma popcount_eq_card_range (k m : Nat) :
    popcount k m = ((Finset.range k).filter (fun i => m.testBit i)).card := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
    rw [popcount, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

def maskSet (n m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

lemma card_maskSet (n m : Nat) : (maskSet n m).card = popcount n m := by
  rw [popcount_eq_card_range]
  apply Finset.card_nbij (fun i : Fin n => i.val)
  · intro i hi
    simp only [Finset.mem_coe, maskSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi, i.isLt]
  · intro a _ b _ hab; exact Fin.ext hab
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    exact ⟨⟨x, hx.1⟩, by simp [maskSet, hx.2], rfl⟩

lemma popcount_zero (n : Nat) : popcount n 0 = 0 := by
  rw [← card_maskSet]; simp [maskSet]

lemma popcount_one_shiftLeft {n i : Nat} (hi : i < n) : popcount n (1 <<< i) = 1 := by
  rw [← card_maskSet]
  have h : maskSet n (1 <<< i) = {⟨i, hi⟩} := by
    ext ⟨j, hj⟩
    simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, testBit_one_shiftLeft,
      decide_eq_true_eq, Finset.mem_singleton, Fin.mk.injEq]
    exact eq_comm
  rw [h, Finset.card_singleton]

lemma popcount_eq_zero_iff {n m : Nat} (hm : m < 2 ^ n) : popcount n m = 0 ↔ m = 0 := by
  rw [← card_maskSet, Finset.card_eq_zero]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < n
    · have := Finset.notMem_empty (⟨i, hi⟩ : Fin n)
      rw [← h] at this
      simpa [maskSet] using this
    · exact (lt_two_pow_iff n m).mp hm i (by omega)
  · rintro rfl; simp [maskSet]

lemma maskSet_or (n a b : Nat) : maskSet n (a ||| b) = maskSet n a ∪ maskSet n b := by
  ext i; simp [maskSet, Nat.testBit_or]

lemma maskSet_and (n a b : Nat) : maskSet n (a &&& b) = maskSet n a ∩ maskSet n b := by
  ext i; simp [maskSet, Nat.testBit_and]

lemma maskSet_xor (n a b : Nat) :
    maskSet n (a ^^^ b) = (maskSet n a \ maskSet n b) ∪ (maskSet n b \ maskSet n a) := by
  ext i; simp [maskSet, Nat.testBit_xor]; cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma maskSet_sub_of_and {n a b : Nat} (h : a &&& b = a) : maskSet n a ⊆ maskSet n b := by
  intro i hi
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := congrArg (fun x => x.testBit i.val) h
  rw [Nat.testBit_and, hi, Bool.true_and] at this
  exact this

lemma maskSet_xor_of_and {n a b : Nat} (h : a &&& b = a) :
    maskSet n (b ^^^ a) = maskSet n b \ maskSet n a := by
  rw [maskSet_xor, Finset.sdiff_eq_empty_iff_subset.mpr (maskSet_sub_of_and h), Finset.union_empty]

lemma disjoint_maskSet_of_and {n a b : Nat} (h : a &&& b = 0) :
    Disjoint (maskSet n a) (maskSet n b) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← maskSet_and, h]; simp [maskSet]

lemma maskSet_injective {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : maskSet n a = maskSet n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    simpa [maskSet] using this
  · rw [(lt_two_pow_iff n a).mp ha i (by omega), (lt_two_pow_iff n b).mp hb i (by omega)]

lemma maskSet_full (n : Nat) : maskSet n (full n) = Finset.univ := by
  ext i; simp [maskSet, testBit_full]

lemma lt_two_pow_xor {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ^^^ b < 2 ^ n := by
  rw [lt_two_pow_iff] at ha hb ⊢
  intro i hi; rw [Nat.testBit_xor, ha i hi, hb i hi]; rfl

lemma lt_two_pow_or {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := by
  rw [lt_two_pow_iff] at ha hb ⊢
  intro i hi; rw [Nat.testBit_or, ha i hi, hb i hi]; rfl

lemma lt_two_pow_one_shiftLeft {n i : Nat} (hi : i < n) : 1 <<< i < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by omega) hi

lemma full_lt_two_pow (n : Nat) : full n < 2 ^ n := by
  rw [full_eq]; exact Nat.sub_lt (Nat.two_pow_pos n) (by omega)

lemma full_and_eq_self {n m : Nat} (hm : m < 2 ^ n) : m &&& full n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_full]
  by_cases hi : i < n
  · simp [hi]
  · rw [(lt_two_pow_iff n m).mp hm i (by omega)]; simp

lemma compl_and_eq_zero {n m : Nat} (hm : m < 2 ^ n) : m &&& (full n ^^^ m) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  by_cases hi : i < n
  · rw [testBit_full]; simp [hi]
  · rw [(lt_two_pow_iff n m).mp hm i (by omega)]; simp

lemma compl_or_eq_full {n m : Nat} (hm : m < 2 ^ n) : m ||| (full n ^^^ m) = full n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, testBit_full]
  by_cases hi : i < n
  · simp [hi]
  · rw [(lt_two_pow_iff n m).mp hm i (by omega)]; simp [hi]

/-! ## Part 4: Soundness of forbidBy -/

lemma testBit_forbidBySwap (n m i j acc z : Nat) :
    (forbidBySwap n m i j acc).testBit z = true ↔
      acc.testBit z = true ∨ ∃ t < j, m.testBit t = false ∧ z = m ^^^ (1 <<< i) ^^^ (1 <<< t) := by
  induction j generalizing acc with
  | zero => simp [forbidBySwap]
  | succ j ih =>
    simp only [forbidBySwap]
    rw [ih]
    by_cases ht : m.testBit j = false
    · simp only [ht, Bool.not_false, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨t, htj, hmt, hz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, ht, h.symm⟩
        · exact Or.inr ⟨t, by omega, hmt, hz⟩
      · rintro (h | ⟨t, htj, hmt, hz⟩)
        · exact Or.inl (Or.inl h)
        · by_cases htj' : t = j
          · subst htj'; exact Or.inl (Or.inr hz.symm)
          · exact Or.inr ⟨t, by omega, hmt, hz⟩
    · have ht' : m.testBit j = true := by cases hm : m.testBit j <;> simp_all
      simp only [ht', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨t, htj, hmt, hz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t, by omega, hmt, hz⟩
      · rintro (h | ⟨t, htj, hmt, hz⟩)
        · exact Or.inl h
        · have hne : t ≠ j := by intro heq; subst heq; rw [ht'] at hmt; cases hmt
          exact Or.inr ⟨t, by omega, hmt, hz⟩

lemma testBit_forbidByAux (n m k acc z : Nat) :
    (forbidByAux n m k acc).testBit z = true ↔
      acc.testBit z = true ∨
      (∃ i < k, z = m ^^^ (1 <<< i)) ∨
      (∃ i < k, ∃ j < n, m.testBit i = true ∧ m.testBit j = false ∧
        z = m ^^^ (1 <<< i) ^^^ (1 <<< j)) := by
  induction k generalizing acc with
  | zero => simp [forbidByAux]
  | succ k ih =>
    simp only [forbidByAux]
    rw [ih]
    by_cases hmk : m.testBit k = true
    · simp only [hmk, ↓reduceIte, testBit_forbidBySwap, Nat.testBit_or, testBit_one_shiftLeft,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (((h | h) | ⟨j, hj, hmj, hz⟩) | ⟨i, hi, hz⟩ | ⟨i, hi, j, hj, hmi, hmj, hz⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨k, by omega, h.symm⟩)
        · exact Or.inr (Or.inr ⟨k, by omega, j, hj, hmk, hmj, hz⟩)
        · exact Or.inr (Or.inl ⟨i, by omega, hz⟩)
        · exact Or.inr (Or.inr ⟨i, by omega, j, hj, hmi, hmj, hz⟩)
      · rintro (h | ⟨i, hi, hz⟩ | ⟨i, hi, j, hj, hmi, hmj, hz⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · by_cases hik : i = k
          · subst hik; exact Or.inl (Or.inl (Or.inr hz.symm))
          · exact Or.inr (Or.inl ⟨i, by omega, hz⟩)
        · by_cases hik : i = k
          · subst hik; exact Or.inl (Or.inr ⟨j, hj, hmj, hz⟩)
          · exact Or.inr (Or.inr ⟨i, by omega, j, hj, hmi, hmj, hz⟩)
    · have hmk' : m.testBit k = false := by cases hm : m.testBit k <;> simp_all
      simp only [hmk', Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨i, hi, hz⟩ | ⟨i, hi, j, hj, hmi, hmj, hz⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨k, by omega, h.symm⟩)
        · exact Or.inr (Or.inl ⟨i, by omega, hz⟩)
        · exact Or.inr (Or.inr ⟨i, by omega, j, hj, hmi, hmj, hz⟩)
      · rintro (h | ⟨i, hi, hz⟩ | ⟨i, hi, j, hj, hmi, hmj, hz⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hik : i = k
          · subst hik; exact Or.inl (Or.inr hz.symm)
          · exact Or.inr (Or.inl ⟨i, by omega, hz⟩)
        · have hik : i ≠ k := by intro heq; subst heq; rw [hmk'] at hmi; exact Bool.false_ne_true hmi
          exact Or.inr (Or.inr ⟨i, by omega, j, hj, hmi, hmj, hz⟩)

lemma forbidBy_sound {n m z : Nat} {P : Nat → Prop} (hD : Diffuse n P) (hfull : ¬ P (full n))
    (hm : P m) (hz : (forbidBy n m).testBit z = true) : ¬ P z := by
  unfold forbidBy at hz
  rw [testBit_forbidByAux, testBit_one_shiftLeft, decide_eq_true_eq] at hz
  rcases hz with h1 | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hmi, hmj, rfl⟩
  · subst h1
    intro hPz
    have hlt := hD.lt_pow m hm
    have hu := hD.disj_union m (full n ^^^ m) hm hPz (compl_and_eq_zero hlt)
    rw [compl_or_eq_full hlt] at hu
    exact hfull hu
  · intro hPz
    by_cases hmi : m.testBit i = true
    · have hand : (m ^^^ (1 <<< i)) &&& m = m ^^^ (1 <<< i) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft]
        by_cases hk : i = k
        · subst hk; simp [hmi]
        · simp [hk]
      have hne : m ^^^ (1 <<< i) ≠ m := by
        intro heq
        have := congrArg (fun x => x.testBit i) heq
        rw [Nat.testBit_xor, testBit_one_shiftLeft] at this
        simp [hmi] at this
      have hd := hD.sub_diff _ _ hPz hm hand hne
      have hxor : m ^^^ (m ^^^ (1 <<< i)) = 1 <<< i := by
        apply Nat.eq_of_testBit_eq; intro k; simp
      rw [hxor] at hd
      have hc := hD.card_ge_two _ hd
      rw [popcount_one_shiftLeft hi] at hc
      omega
    · have hmi' : m.testBit i = false := by cases h : m.testBit i <;> simp_all
      have hand : m &&& (m ^^^ (1 <<< i)) = m := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft]
        by_cases hk : i = k
        · subst hk; simp [hmi']
        · simp [hk]
      have hne : m ≠ m ^^^ (1 <<< i) := by
        intro heq
        have := congrArg (fun x => x.testBit i) heq
        rw [Nat.testBit_xor, testBit_one_shiftLeft] at this
        simp [hmi'] at this
      have hd := hD.sub_diff _ _ hm hPz hand hne
      have hxor : (m ^^^ (1 <<< i)) ^^^ m = 1 <<< i := by
        apply Nat.eq_of_testBit_eq; intro k; simp
      rw [hxor] at hd
      have hc := hD.card_ge_two _ hd
      rw [popcount_one_shiftLeft hi] at hc
      omega
  · exact hD.no_swap m i j hm hi hj hmi hmj

/-! ## Part 5: Soundness of twinMask, swapMask, containingMask, checkBig, decodePerm, checkCert -/

def swapMask (m i j : Nat) : Nat :=
  if m.testBit i == m.testBit j then m
  else m ^^^ (1 <<< i) ^^^ (1 <<< j)

lemma testBit_swapMask (m i j k : Nat) :
    (swapMask m i j).testBit k =
      if k = i then m.testBit j else if k = j then m.testBit i else m.testBit k := by
  unfold swapMask
  by_cases hij : m.testBit i = m.testBit j
  · simp only [hij, beq_self_eq_true, ↓reduceIte]
    by_cases h1 : k = i
    · subst h1; simp [hij]
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  · have hne : (m.testBit i == m.testBit j) = false := beq_false_of_ne hij
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases h1 : k = i
    · subst h1
      have hji : j ≠ k := fun h => hij (h ▸ rfl)
      simp only [↓reduceIte, decide_true, decide_eq_false hji, Bool.xor_false]
      cases hi' : m.testBit k <;> cases hj' : m.testBit j <;> simp_all
    · by_cases h2 : k = j
      · subst h2
        have hik : i ≠ k := Ne.symm h1
        simp only [h1, ↓reduceIte, decide_eq_false hik, decide_true, Bool.xor_false]
        cases hi' : m.testBit i <;> cases hj' : m.testBit k <;> simp_all
      · have hik : i ≠ k := Ne.symm h1
        have hjk : j ≠ k := Ne.symm h2
        simp [h1, h2, hik, hjk]

lemma swapMask_involutive (m i j : Nat) : swapMask (swapMask m i j) i j = m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_swapMask, testBit_swapMask, testBit_swapMask, testBit_swapMask]
  split_ifs with h1 h2 <;> simp_all

lemma swapMask_lt {n m i j : Nat} (hm : m < 2 ^ n) (hi : i < n) (hj : j < n) :
    swapMask m i j < 2 ^ n := by
  rw [lt_two_pow_iff] at hm ⊢
  intro k hk
  rw [testBit_swapMask]
  split_ifs with h1 h2
  · omega
  · omega
  · exact hm k hk

lemma swapMask_full {n i j : Nat} (hi : i < n) (hj : j < n) :
    swapMask (full n) i j = full n := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_swapMask]
  split_ifs with h1 h2
  · subst h1; simp [testBit_full, hi, hj]
  · subst h2; simp [testBit_full, hi, hj]
  · rfl

lemma swapMask_or (a b i j : Nat) : swapMask (a ||| b) i j = swapMask a i j ||| swapMask b i j := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_swapMask, Nat.testBit_or]
  split_ifs <;> rfl

lemma swapMask_and (a b i j : Nat) : swapMask (a &&& b) i j = swapMask a i j &&& swapMask b i j := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_swapMask, Nat.testBit_and]
  split_ifs <;> rfl

lemma swapMask_xor (a b i j : Nat) : swapMask (a ^^^ b) i j = swapMask a i j ^^^ swapMask b i j := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_swapMask, Nat.testBit_xor]
  split_ifs <;> rfl

lemma popcount_swapMask {n m i j : Nat} (hi : i < n) (hj : j < n) :
    popcount n (swapMask m i j) = popcount n m := by
  rw [← card_maskSet, ← card_maskSet]
  let e : Fin n ≃ Fin n := Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
  apply Finset.card_nbij (fun x => e x)
  · intro x hx
    simp only [Finset.mem_coe, maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_swapMask] at hx ⊢
    by_cases hxi : x = ⟨i, hi⟩
    · subst hxi; simp [e, Equiv.swap_apply_left] at hx ⊢; exact hx
    · by_cases hxj : x = ⟨j, hj⟩
      · subst hxj
        have hji : j ≠ i := fun h => hxi (Fin.ext h)
        simp [e, Equiv.swap_apply_right, hji] at hx ⊢; exact hx
      · have h1 : x.val ≠ i := fun h => hxi (Fin.ext h)
        have h2 : x.val ≠ j := fun h => hxj (Fin.ext h)
        simp [e, Equiv.swap_apply_of_ne_of_ne hxi hxj, h1, h2] at hx ⊢; exact hx
  · intro a _ b _ hab; exact e.injective hab
  · intro y hy
    refine ⟨e y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_coe, maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_swapMask] at hy ⊢
    by_cases hyi : y = ⟨i, hi⟩
    · subst hyi
      by_cases hij : i = j
      · subst hij; simp [e] at hy ⊢; exact hy
      · have hji : j ≠ i := Ne.symm hij
        simp [e, Equiv.swap_apply_left, hji] at hy ⊢; exact hy
    · by_cases hyj : y = ⟨j, hj⟩
      · subst hyj
        simp [e, Equiv.swap_apply_right] at hy ⊢; exact hy
      · have h1 : y.val ≠ i := fun h => hyi (Fin.ext h)
        have h2 : y.val ≠ j := fun h => hyj (Fin.ext h)
        simp [e, Equiv.swap_apply_of_ne_of_ne hyi hyj, h1, h2] at hy ⊢; exact hy

lemma swapMask_one_shiftLeft (i j k : Nat) :
    swapMask (1 <<< k) i j = 1 <<< (if k = i then j else if k = j then i else k) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_swapMask, testBit_one_shiftLeft, testBit_one_shiftLeft, testBit_one_shiftLeft,
    testBit_one_shiftLeft]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]; split_ifs <;> simp_all [eq_comm]
  · by_cases hkj : k = j
    · subst hkj; simp only [hki, ↓reduceIte]; split_ifs <;> simp_all [eq_comm]
    · simp only [hki, hkj, ↓reduceIte]; split_ifs <;> simp_all [eq_comm]

lemma diffuse_swap {n i j : Nat} (hi : i < n) (hj : j < n) {P : Nat → Prop} (hD : Diffuse n P) :
    Diffuse n (fun m => P (swapMask m i j)) where
  lt_pow m hm := by
    have := swapMask_lt (hD.lt_pow _ hm) hi hj
    rwa [swapMask_involutive] at this
  card_ge_two m hm := by
    have := hD.card_ge_two _ hm
    rwa [popcount_swapMask hi hj] at this
  disj_union a b ha hb hdisj := by
    rw [swapMask_or]
    exact hD.disj_union _ _ ha hb (by rw [← swapMask_and, hdisj]; simp [swapMask])
  sub_diff a b ha hb hsub hne := by
    rw [swapMask_xor]
    refine hD.sub_diff _ _ ha hb (by rw [← swapMask_and, hsub]) ?_
    intro heq
    have := congrArg (fun x => swapMask x i j) heq
    rw [swapMask_involutive, swapMask_involutive] at this
    exact hne this
  no_swap m a b hm ha hb hma hmb := by
    intro hP
    rw [swapMask_xor, swapMask_xor, swapMask_one_shiftLeft, swapMask_one_shiftLeft] at hP
    let a' := if a = i then j else if a = j then i else a
    let b' := if b = i then j else if b = j then i else b
    have ha' : a' < n := by dsimp [a']; split_ifs <;> omega
    have hb' : b' < n := by dsimp [b']; split_ifs <;> omega
    have hma' : (swapMask m i j).testBit a' = true := by
      dsimp [a']; rw [testBit_swapMask]; split_ifs <;> simp_all
    have hmb' : (swapMask m i j).testBit b' = false := by
      dsimp [b']; rw [testBit_swapMask]; split_ifs <;> simp_all
    exact hD.no_swap (swapMask m i j) a' b' hm ha' hb' hma' hmb' hP

lemma maxAtom_swap {n r i j : Nat} (hi : i < n) (hj : j < n) {P : Nat → Prop}
    (hM : MaxAtom n r P) : MaxAtom n r (fun m => P (swapMask m i j)) := by
  intro m hm hpc
  rw [← popcount_swapMask hi hj] at hpc
  obtain ⟨a, ha0, ham, hand, hPa, hPxa⟩ := hM (swapMask m i j) hm hpc
  refine ⟨swapMask a i j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun x => swapMask x i j) h0
    rw [swapMask_involutive] at this
    exact ha0 (by simpa [swapMask] using this)
  · intro heq
    have := congrArg (fun x => swapMask x i j) heq
    rw [swapMask_involutive] at this
    exact ham this
  · have := congrArg (fun x => swapMask x i j) hand
    rw [swapMask_and, swapMask_involutive] at this
    exact this
  · dsimp only; rwa [swapMask_involutive]
  · dsimp only; rw [swapMask_xor, swapMask_involutive]; exact hPxa

lemma listMask_map_swap (l : List Nat) (i j : Nat) :
    listMask (l.map (fun x => if x = i then j else if x = j then i else x)) =
      swapMask (listMask l) i j := by
  induction l with
  | nil => simp [listMask, swapMask]
  | cons x xs ih =>
    simp only [List.map_cons, listMask, ih, swapMask_or, swapMask_one_shiftLeft]

lemma admissible_of_swap {n i j : Nat} (hi : i < n) (hj : j < n) {P : Nat → Prop}
    (h : Admissible n (fun m => P (swapMask m i j))) : Admissible n P := by
  obtain ⟨π, hlen, hnd, hlt, hblk⟩ := h
  let f : Nat → Nat := fun x => if x = i then j else if x = j then i else x
  have hfinv : ∀ x, f (f x) = x := by
    intro x; dsimp [f]; split_ifs <;> omega
  have hfinj : Function.Injective f := Function.LeftInverse.injective hfinv
  refine ⟨π.map f, by simp [hlen], hnd.map hfinj, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hlt y hy
    dsimp [f]; split_ifs <;> omega
  · intro a b hab hb hne hP
    apply hblk a b hab hb hne
    have hbm : blockMask (π.map f) a b = swapMask (blockMask π a b) i j := by
      simp only [blockMask, ← List.map_drop, ← List.map_take]
      exact listMask_map_swap _ i j
    rw [hbm] at hP
    exact hP

/-! ### Bit-parallel twinMask & containingMask -/

lemma testBit_shiftLeft_add (bs k m : Nat) :
    (bs <<< k).testBit m = if k ≤ m then bs.testBit (m - k) else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ m
  · simp [h]
  · simp [h]

lemma add_eq_or_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, ← Nat.testBit_and, h,
          Nat.zero_testBit, Nat.zero_testBit]
      have h0 : a % 2 = 0 ∨ b % 2 = 0 := by
        have := congrArg (fun x => x.testBit 0) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at this
        by_cases ha0 : a % 2 = 0
        · exact Or.inl ha0
        · by_cases hb0 : b % 2 = 0
          · exact Or.inr hb0
          · have ha1 : a % 2 = 1 := by omega
            have hb1 : b % 2 = 1 := by omega
            simp [ha1, hb1] at this
      have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two,
          Nat.testBit_div_two]
      have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have := Nat.testBit_or a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at this
        have h1 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
        have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have h3 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          simp [h1, h2, h3] at this <;> omega
      omega

lemma add_two_pow_eq_or {a k : Nat} (ha : a.testBit k = false) :
    a + 2 ^ k = a ||| (1 <<< k) := by
  have hdisj : a &&& (1 <<< k) = 0 := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases ht : k = t
    · subst ht; simp [ha]
    · simp [ht]
  have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [← hpow]
  exact add_eq_or_of_and_eq_zero a (1 <<< k) hdisj

lemma sub_two_pow_eq_xor {y k : Nat} (hy : y.testBit k = true) :
    2 ^ k ≤ y ∧ y - 2 ^ k = y ^^^ (1 <<< k) := by
  have hx : (y ^^^ (1 <<< k)).testBit k = false := by
    rw [Nat.testBit_xor, testBit_one_shiftLeft]; simp [hy]
  have hadd := add_two_pow_eq_or hx
  have hor : (y ^^^ (1 <<< k)) ||| (1 <<< k) = y := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_or, Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases ht : k = t
    · subst ht; simp [hy]
    · simp [ht]
  rw [hor] at hadd
  exact ⟨by omega, by omega⟩

lemma testBit_twinMaskAux (n i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ∀ k ≤ n, ∀ acc : Nat,
      (∀ m, acc.testBit m = true ↔
        m < 2 ^ n ∧
        (∀ t, k ≤ t → t < n → (t = i → m.testBit t = true) ∧ (t = j → m.testBit t = false)) ∧
        (∀ t < k, m.testBit t = false)) →
      ∀ m, (twinMaskAux i j k acc).testBit m = true ↔
        m < 2 ^ n ∧ m.testBit i = true ∧ m.testBit j = false := by
  intro k hk
  induction k with
  | zero =>
    intro acc hacc m
    simp only [twinMaskAux]
    rw [hacc m]
    constructor
    · rintro ⟨hlt, hmid, _⟩
      exact ⟨hlt, (hmid i (Nat.zero_le _) hi).1 rfl, (hmid j (Nat.zero_le _) hj).2 rfl⟩
    · rintro ⟨hlt, hmi, hmj⟩
      refine ⟨hlt, fun t _ _ => ⟨fun ht => ht ▸ hmi, fun ht => ht ▸ hmj⟩, fun t ht => by omega⟩
  | succ k ih =>
    intro acc hacc m
    simp only [twinMaskAux]
    apply ih (by omega)
    intro x
    have hk_lt : k < n := by omega
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have hshift : ∀ y, (acc <<< (1 <<< k)).testBit y = true ↔
        y.testBit k = true ∧ y < 2 ^ n ∧
        (∀ t, k + 1 ≤ t → t < n → (t = i → y.testBit t = true) ∧ (t = j → y.testBit t = false)) ∧
        (∀ t < k, y.testBit t = false) := by
      intro y
      rw [testBit_shiftLeft_add, hpow]
      constructor
      · intro h
        split_ifs at h with hle
        · have hlow := (hacc (y - 2 ^ k)).mp h
          have hsub_bit : (y - 2 ^ k).testBit k = false := hlow.2.2 k (by omega)
          have hy_eq : y = (y - 2 ^ k) ||| (1 <<< k) := by
            have := add_two_pow_eq_or hsub_bit; omega
          have hy_tb : ∀ t, y.testBit t = if k = t then true else (y - 2 ^ k).testBit t := by
            intro t
            conv_lhs => rw [hy_eq]
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            by_cases ht : k = t <;> simp [ht]
          refine ⟨by simp [hy_tb], ?_, ?_, ?_⟩
          · rw [hy_eq]; exact lt_two_pow_or hlow.1 (lt_two_pow_one_shiftLeft hk_lt)
          · intro t ht1 ht2
            have hne : k ≠ t := by omega
            rw [hy_tb t, if_neg hne]; exact hlow.2.1 t ht1 ht2
          · intro t ht
            have hne : k ≠ t := by omega
            rw [hy_tb t, if_neg hne]; exact hlow.2.2 t (by omega)
      · rintro ⟨hyk, hlt, hmid, hlow⟩
        obtain ⟨hle, hsub⟩ := sub_two_pow_eq_xor hyk
        rw [if_pos hle, hacc]
        have hsub_tb : ∀ t, (y - 2 ^ k).testBit t = if k = t then false else y.testBit t := by
          intro t; rw [hsub, Nat.testBit_xor, testBit_one_shiftLeft]
          by_cases ht : k = t
          · subst ht; simp [hyk]
          · simp [ht]
        refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hlt, ?_, ?_⟩
        · intro t ht1 ht2
          have hne : k ≠ t := by omega
          rw [hsub_tb t, if_neg hne]; exact hmid t ht1 ht2
        · intro t ht
          by_cases hkt : k = t
          · subst hkt; simp [hsub_tb]
          · rw [hsub_tb t, if_neg hkt]; exact hlow t (by omega)
    by_cases hki : k = i
    · subst hki
      have hkj : k ≠ j := hij
      simp only [beq_self_eq_true, ↓reduceIte, hshift]
      constructor
      · rintro ⟨hxk, hlt, hmid, hlow⟩
        refine ⟨hlt, ?_, hlow⟩
        intro t ht1 ht2
        by_cases htk : t = k
        · subst htk; exact ⟨fun _ => hxk, fun h => absurd h hkj⟩
        · exact hmid t (by omega) ht2
      · rintro ⟨hlt, hmid, hlow⟩
        exact ⟨(hmid k (le_refl k) hi).1 rfl, hlt, fun t ht1 ht2 => hmid t (by omega) ht2, hlow⟩
    · have hki_b : (k == i) = false := beq_false_of_ne hki
      simp only [hki_b, Bool.false_eq_true, ↓reduceIte]
      by_cases hkj : k = j
      · subst j
        simp only [beq_self_eq_true, ↓reduceIte, hacc]
        constructor
        · rintro ⟨hlt, hmid, hlow⟩
          refine ⟨hlt, ?_, fun t ht => hlow t (by omega)⟩
          intro t ht1 ht2
          by_cases htk : t = k
          · subst t; exact ⟨fun h => absurd h hki, fun _ => hlow k (by omega)⟩
          · exact hmid t (by omega) ht2
        · rintro ⟨hlt, hmid, hlow⟩
          refine ⟨hlt, fun t ht1 ht2 => hmid t (by omega) ht2, ?_⟩
          intro t ht
          by_cases htk : t = k
          · subst t; exact (hmid k (le_refl k) hj).2 rfl
          · exact hlow t (by omega)
      · have hkj_b : (k == j) = false := beq_false_of_ne hkj
        simp only [hkj_b, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true,
          hacc, hshift]
        constructor
        · rintro (⟨hlt, hmid, hlow⟩ | ⟨_, hlt, hmid, hlow⟩)
          · refine ⟨hlt, ?_, fun t ht => hlow t (by omega)⟩
            intro t ht1 ht2
            by_cases htk : t = k
            · subst htk; exact ⟨fun h => absurd h hki, fun h => absurd h hkj⟩
            · exact hmid t (by omega) ht2
          · refine ⟨hlt, ?_, hlow⟩
            intro t ht1 ht2
            by_cases htk : t = k
            · subst htk; exact ⟨fun h => absurd h hki, fun h => absurd h hkj⟩
            · exact hmid t (by omega) ht2
        · rintro ⟨hlt, hmid, hlow⟩
          by_cases hxk : x.testBit k = true
          · exact Or.inr ⟨hxk, hlt, fun t ht1 ht2 => hmid t (by omega) ht2, hlow⟩
          · have hxk' : x.testBit k = false := by cases h : x.testBit k <;> simp_all
            refine Or.inl ⟨hlt, fun t ht1 ht2 => hmid t (by omega) ht2, ?_⟩
            intro t ht
            by_cases htk : t = k
            · subst htk; exact hxk'
            · exact hlow t (by omega)

lemma testBit_twinMask {n i j m : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    (twinMask n i j).testBit m = true ↔ m < 2 ^ n ∧ m.testBit i = true ∧ m.testBit j = false := by
  apply testBit_twinMaskAux n i j hi hj hij n (le_refl n) 1
  intro x
  rw [show (1 : Nat) = 1 <<< 0 from rfl, testBit_one_shiftLeft, decide_eq_true_eq]
  constructor
  · rintro rfl
    exact ⟨Nat.two_pow_pos n, fun t ht1 ht2 => by omega, fun t _ => Nat.zero_testBit t⟩
  · rintro ⟨hlt, _, hlow⟩
    symm
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.zero_testBit]
    by_cases ht : t < n
    · exact hlow t ht
    · exact (lt_two_pow_iff n x).mp hlt t (by omega)

lemma swapMask_add_sub {i j m : Nat} (hij : i < j) (hmi : m.testBit i = true)
    (hmj : m.testBit j = false) :
    swapMask m i j = m + ((1 <<< j) - (1 <<< i)) := by
  have h1 : 1 <<< i = 2 ^ i := by rw [Nat.shiftLeft_eq, one_mul]
  have h2 : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
  have hlt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hij
  obtain ⟨hle, hsub⟩ := sub_two_pow_eq_xor hmi
  have hmj' : (m - 2 ^ i).testBit j = false := by
    rw [hsub, Nat.testBit_xor, testBit_one_shiftLeft]
    have : i ≠ j := by omega
    simp [this, hmj]
  have hadd := add_two_pow_eq_or hmj'
  have hsw : swapMask m i j = (m - 2 ^ i) ||| (1 <<< j) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [testBit_swapMask, Nat.testBit_or, hsub, Nat.testBit_xor, testBit_one_shiftLeft,
      testBit_one_shiftLeft]
    by_cases hti : t = i
    · subst hti
      have : j ≠ t := by omega
      simp [this, hmi, hmj]
    · by_cases htj : t = j
      · subst htj
        have : i ≠ t := by omega
        simp [this, hti, hmi]
      · have h1' : i ≠ t := Ne.symm hti
        have h2' : j ≠ t := Ne.symm htj
        simp [hti, htj, h1', h2']
  rw [hsw, ← hadd, h1, h2]
  omega

lemma isTwin_sound {n i j inB forbB : Nat} (h : isTwin n i j inB forbB = true) :
    i < j ∧ j < n ∧
    (∀ m < 2 ^ n, inB.testBit (swapMask m i j) = inB.testBit m) ∧
    (∀ m < 2 ^ n, forbB.testBit (swapMask m i j) = forbB.testBit m) := by
  unfold isTwin at h
  split_ifs at h with hlt
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlt h
    obtain ⟨hij, hjn⟩ := hlt
    obtain ⟨hin_eq, hforb_eq⟩ := h
    have hin : i < n := by omega
    have hne : i ≠ j := by omega
    have aux : ∀ bs : Nat,
        ((bs &&& twinMask n i j) <<< ((1 <<< j) - (1 <<< i))) =
        (bs &&& (twinMask n i j <<< ((1 <<< j) - (1 <<< i)))) →
        ∀ m < 2 ^ n, bs.testBit (swapMask m i j) = bs.testBit m := by
      intro bs hbs m hm
      let d := (1 <<< j) - (1 <<< i)
      by_cases hmi : m.testBit i = true
      · by_cases hmj : m.testBit j = false
        · have hsw := swapMask_add_sub hij hmi hmj
          have htb := congrArg (fun x => x.testBit (m + d)) hbs
          rw [testBit_shiftLeft_add, if_pos (by omega), Nat.add_sub_cancel,
            Nat.testBit_and, Nat.testBit_and, testBit_shiftLeft_add, if_pos (by omega),
            Nat.add_sub_cancel] at htb
          have htm : (twinMask n i j).testBit m = true :=
            (testBit_twinMask hin hjn hne).mpr ⟨hm, hmi, hmj⟩
          rw [htm, Bool.and_true, Bool.and_true] at htb
          rw [hsw, htb]
        · have hmj' : m.testBit j = true := by cases hc : m.testBit j <;> simp_all
          simp [swapMask, hmi, hmj']
      · have hmi' : m.testBit i = false := by cases hc : m.testBit i <;> simp_all
        by_cases hmj : m.testBit j = true
        · let m' := swapMask m i j
          have hm' : m' < 2 ^ n := swapMask_lt hm hin hjn
          have hm'i : m'.testBit i = true := by simp [m', testBit_swapMask, hmj]
          have hm'j : m'.testBit j = false := by
            simp [m', testBit_swapMask, Ne.symm hne, hmi']
          have hsw := swapMask_add_sub hij hm'i hm'j
          have hsw' : swapMask m' i j = m := swapMask_involutive m i j
          have htb := congrArg (fun x => x.testBit (m' + d)) hbs
          rw [testBit_shiftLeft_add, if_pos (by omega), Nat.add_sub_cancel,
            Nat.testBit_and, Nat.testBit_and, testBit_shiftLeft_add, if_pos (by omega),
            Nat.add_sub_cancel] at htb
          have htm : (twinMask n i j).testBit m' = true :=
            (testBit_twinMask hin hjn hne).mpr ⟨hm', hm'i, hm'j⟩
          rw [htm, Bool.and_true, Bool.and_true] at htb
          change bs.testBit m' = bs.testBit m
          rw [← hsw', hsw]; exact htb
        · have hmj' : m.testBit j = false := by cases hc : m.testBit j <;> simp_all
          simp [swapMask, hmi', hmj']
    exact ⟨hij, hjn, aux inB hin_eq, aux forbB hforb_eq⟩

lemma testBit_applySwapBitset {n i j bs y : Nat} (hij : i < j) (hjn : j < n)
    (hy : (applySwapBitset n i j bs).testBit y = true) :
    bs.testBit y = true ∨ (y < 2 ^ n ∧ bs.testBit (swapMask y i j) = true) := by
  have hin : i < n := by omega
  have hne : i ≠ j := by omega
  unfold applySwapBitset at hy
  simp only [Nat.testBit_or, Bool.or_eq_true] at hy
  rcases hy with (h1 | h2) | h3
  · exact Or.inl h1
  · rw [testBit_shiftLeft_add] at h2
    split_ifs at h2 with hle
    · rw [Nat.testBit_and, Bool.and_eq_true] at h2
      obtain ⟨hbs, htm⟩ := h2
      obtain ⟨hlt, hmi, hmj⟩ := (testBit_twinMask hin hjn hne).mp htm
      have hsw := swapMask_add_sub hij hmi hmj
      have hy_eq : y = swapMask (y - ((1 <<< j) - (1 <<< i))) i j := by rw [hsw]; omega
      refine Or.inr ⟨hy_eq ▸ swapMask_lt hlt hin hjn, ?_⟩
      rw [hy_eq, swapMask_involutive]; exact hbs
  · rw [Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true, testBit_shiftLeft_add] at h3
    obtain ⟨hbs, htm⟩ := h3
    rw [if_pos (by omega), Nat.add_sub_cancel_left] at htm
    obtain ⟨hlt, hmi, hmj⟩ := (testBit_twinMask hin hjn hne).mp htm
    have hsw := swapMask_add_sub hij hmi hmj
    exact Or.inr ⟨hlt, by rwa [hsw, Nat.add_comm]⟩

/-! ### Soundness of containingMask, checkBig, decodePerm, checkPermBlocks, checkCert -/

lemma testBit_hasBitAux (n v : Nat) (hv : v < n) :
    ∀ k ≤ n, ∀ acc : Nat,
      (∀ m, acc.testBit m = true ↔
        m < 2 ^ n ∧
        (∀ t, k ≤ t → t < n → t = v → m.testBit t = true) ∧
        (∀ t < k, m.testBit t = false)) →
      ∀ m, (hasBitAux v k acc).testBit m = true ↔ m < 2 ^ n ∧ m.testBit v = true := by
  intro k hk
  induction k with
  | zero =>
    intro acc hacc m
    simp only [hasBitAux]; rw [hacc m]
    constructor
    · rintro ⟨hlt, hmid, _⟩; exact ⟨hlt, hmid v (Nat.zero_le _) hv rfl⟩
    · rintro ⟨hlt, hmv⟩; exact ⟨hlt, fun t _ _ ht => ht ▸ hmv, fun t ht => by omega⟩
  | succ k ih =>
    intro acc hacc m
    simp only [hasBitAux]
    apply ih (by omega)
    intro x
    have hk_lt : k < n := by omega
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have hshift : ∀ y, (acc <<< (1 <<< k)).testBit y = true ↔
        y.testBit k = true ∧ y < 2 ^ n ∧
        (∀ t, k + 1 ≤ t → t < n → t = v → y.testBit t = true) ∧
        (∀ t < k, y.testBit t = false) := by
      intro y
      rw [testBit_shiftLeft_add, hpow]
      constructor
      · intro h
        split_ifs at h with hle
        have hlow := (hacc (y - 2 ^ k)).mp h
        have hsub_bit : (y - 2 ^ k).testBit k = false := hlow.2.2 k (by omega)
        have hy_eq : y = (y - 2 ^ k) ||| (1 <<< k) := by
          have := add_two_pow_eq_or hsub_bit; omega
        have hy_tb : ∀ t, y.testBit t = if k = t then true else (y - 2 ^ k).testBit t := by
          intro t; conv_lhs => rw [hy_eq]
          rw [Nat.testBit_or, testBit_one_shiftLeft]
          by_cases ht : k = t <;> simp [ht]
        refine ⟨by simp [hy_tb], ?_, ?_, ?_⟩
        · rw [hy_eq]; exact lt_two_pow_or hlow.1 (lt_two_pow_one_shiftLeft hk_lt)
        · intro t ht1 ht2 htv
          have hne : k ≠ t := by omega
          rw [hy_tb t, if_neg hne]; exact hlow.2.1 t ht1 ht2 htv
        · intro t ht
          have hne : k ≠ t := by omega
          rw [hy_tb t, if_neg hne]; exact hlow.2.2 t (by omega)
      · rintro ⟨hyk, hlt, hmid, hlow⟩
        obtain ⟨hle, hsub⟩ := sub_two_pow_eq_xor hyk
        rw [if_pos hle, hacc]
        have hsub_tb : ∀ t, (y - 2 ^ k).testBit t = if k = t then false else y.testBit t := by
          intro t; rw [hsub, Nat.testBit_xor, testBit_one_shiftLeft]
          by_cases ht : k = t
          · subst ht; simp [hyk]
          · simp [ht]
        refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hlt, ?_, ?_⟩
        · intro t ht1 ht2 htv
          have hne : k ≠ t := by omega
          rw [hsub_tb t, if_neg hne]; exact hmid t ht1 ht2 htv
        · intro t ht
          by_cases hkt : k = t
          · subst hkt; simp [hsub_tb]
          · rw [hsub_tb t, if_neg hkt]; exact hlow t (by omega)
    by_cases hkv : k = v
    · subst v
      simp only [beq_self_eq_true, ↓reduceIte, hshift]
      constructor
      · rintro ⟨hxk, hlt, hmid, hlow⟩
        refine ⟨hlt, ?_, hlow⟩
        intro t ht1 ht2 htk; subst t; exact hxk
      · rintro ⟨hlt, hmid, hlow⟩
        exact ⟨hmid k (le_refl k) hv rfl, hlt, fun t ht1 ht2 htk => by omega, hlow⟩
    · have hkv_b : (k == v) = false := beq_false_of_ne hkv
      simp only [hkv_b, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true,
        hacc, hshift]
      constructor
      · rintro (⟨hlt, hmid, hlow⟩ | ⟨_, hlt, hmid, hlow⟩)
        · refine ⟨hlt, ?_, fun t ht => hlow t (by omega)⟩
          intro t ht1 ht2 htv; exact hmid t (by omega) ht2 htv
        · refine ⟨hlt, ?_, hlow⟩
          intro t ht1 ht2 htv; exact hmid t (by omega) ht2 htv
      · rintro ⟨hlt, hmid, hlow⟩
        by_cases hxk : x.testBit k = true
        · exact Or.inr ⟨hxk, hlt, fun t ht1 ht2 htv => hmid t (by omega) ht2 htv, hlow⟩
        · have hxk' : x.testBit k = false := by cases h : x.testBit k <;> simp_all
          refine Or.inl ⟨hlt, fun t ht1 ht2 htv => hmid t (by omega) ht2 htv, ?_⟩
          intro t ht
          by_cases htk : t = k
          · subst t; exact hxk'
          · exact hlow t (by omega)

lemma testBit_containingMask {n v m : Nat} (hv : v < n) (hn : 2 ≤ n)
    (hm : m < 2 ^ n) (hcard : 2 ≤ popcount n m) (hnotfull : m ≠ full n) (hbit : m.testBit v = true) :
    (containingMask n v).testBit m = true := by
  unfold containingMask
  have hhb : (hasBitAux v n 1).testBit m = true := by
    refine (testBit_hasBitAux n v hv n (le_refl n) 1 ?_ m).mpr ⟨hm, hbit⟩
    intro x
    rw [show (1 : Nat) = 1 <<< 0 from rfl, testBit_one_shiftLeft, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨Nat.two_pow_pos n, fun t ht1 ht2 => by omega, fun t _ => Nat.zero_testBit t⟩
    · rintro ⟨hlt, _, hlow⟩
      symm; apply Nat.eq_of_testBit_eq; intro t; rw [Nat.zero_testBit]
      by_cases ht : t < n
      · exact hlow t ht
      · exact (lt_two_pow_iff n x).mp hlt t (by omega)
  have hne1 : 1 <<< v ≠ m := by
    intro heq; subst heq; rw [popcount_one_shiftLeft hv] at hcard; omega
  have hne2 : full n ≠ m := Ne.symm hnotfull
  rw [Nat.testBit_xor, Nat.testBit_xor, hhb, testBit_one_shiftLeft, testBit_one_shiftLeft]
  simp [hne1, hne2]

/-! ### Soundness of checkBig -/

lemma submask_le_pred_and {m sub s : Nat} (hsub : sub &&& m = sub)
    (hs : s &&& m = s) (hlt : s < sub) : s ≤ (sub - 1) &&& m := by
  suffices ∀ a b c : Nat, a &&& c = a → b &&& c = b → a < b → a ≤ (b - 1) &&& c from
    this s sub m hs hsub hlt
  intro a b c
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    intro ha hb hab
    by_cases hc0 : c = 0
    · subst hc0; simp at ha hb; omega
    · have hdiv_a : (a / 2) &&& (c / 2) = a / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, ← Nat.testBit_and, ha]
      have hdiv_b : (b / 2) &&& (c / 2) = b / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, ← Nat.testBit_and, hb]
      have hmod_a : c % 2 = 0 → a % 2 = 0 := by
        intro hc
        have := congrArg (fun x => x.testBit 0) ha
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at this
        have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [hc, h1] at this <;> omega
      have hmod_b : c % 2 = 0 → b % 2 = 0 := by
        intro hc
        have := congrArg (fun x => x.testBit 0) hb
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at this
        have h1 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> simp [hc, h1] at this <;> omega
      have hand_div : ∀ x y, (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        intro x y; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two,
          Nat.testBit_div_two]
      have hand_mod : ∀ x y, (x &&& y) % 2 = if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
        intro x y
        have := Nat.testBit_and x y 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at this
        have h1 : (x &&& y) % 2 = 0 ∨ (x &&& y) % 2 = 1 := by omega
        have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have h3 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          simp [h1, h2, h3] at this ⊢ <;> omega
      by_cases hb1 : b % 2 = 1
      · -- (b - 1) / 2 = b / 2, (b - 1) % 2 = 0
        have hd : ((b - 1) &&& c) / 2 = b / 2 := by
          rw [hand_div, show (b - 1) / 2 = b / 2 by omega, hdiv_b]
        have hm : ((b - 1) &&& c) % 2 = 0 := by
          rw [hand_mod]; split_ifs <;> omega
        omega
      · -- b % 2 = 0, so (b - 1) / 2 = b / 2 - 1 and (b - 1) % 2 = 1
        have hb0 : b % 2 = 0 := by omega
        have hlt_div : a / 2 < b / 2 := by omega
        have hrec := ih (c / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hc0) (by omega))
          (a / 2) (b / 2) hdiv_a hdiv_b hlt_div
        have hd : ((b - 1) &&& c) / 2 = (b / 2 - 1) &&& (c / 2) := by
          rw [hand_div, show (b - 1) / 2 = b / 2 - 1 by omega]
        have hm : ((b - 1) &&& c) % 2 = c % 2 := by
          rw [hand_mod]; have : (b - 1) % 2 = 1 := by omega
          have : c % 2 = 0 ∨ c % 2 = 1 := by omega
          rcases this with hc | hc <;> simp [*]
        by_cases hc1 : c % 2 = 0
        · have := hmod_a hc1; omega
        · omega

lemma checkBigLoop_sound {n forbB m : Nat} :
    ∀ fuel sub, sub &&& m = sub → checkBigLoop n forbB m fuel sub = true →
      ∀ s, 0 < s → s ≤ sub → s &&& m = s → s < m ^^^ s →
        popcount n s < 2 ∨ popcount n (m ^^^ s) < 2 ∨
          forbB.testBit s = true ∨ forbB.testBit (m ^^^ s) = true := by
  intro fuel
  induction fuel with
  | zero => intro sub _ h; cases h
  | succ fuel ih =>
    intro sub hsub hchk s hs0 hsle hs hlt
    cases sub with
    | zero => omega
    | succ sub' =>
      simp only [checkBigLoop, Bool.and_eq_true] at hchk
      obtain ⟨hcur, hnext⟩ := hchk
      by_cases hseq : s = sub' + 1
      · subst hseq
        rw [if_pos hlt] at hcur
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcur
        tauto
      · have hslt : s < sub' + 1 := by omega
        have hle' : s ≤ ((sub' + 1) - 1) &&& m := submask_le_pred_and hsub hs hslt
        have hsub' : (((sub' + 1) - 1) &&& m) &&& m = ((sub' + 1) - 1) &&& m := by
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and]
        exact ih (((sub' + 1) - 1) &&& m) hsub' hnext s hs0 hle' hs hlt

lemma checkBig_sound {n r forbB m : Nat} {P : Nat → Prop} (hD : Diffuse n P) (hM : MaxAtom n r P)
    (hforb : ∀ z, forbB.testBit z = true → ¬ P z) (hchk : checkBig n r forbB m = true) : ¬ P m := by
  unfold checkBig at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hr, hmlt⟩, hloop⟩ := hchk
  intro hPm
  obtain ⟨a, ha0, ham, hand, hPa, hPxa⟩ := hM m hPm hr
  have hsub0 : ((m - 1) &&& m) &&& m = (m - 1) &&& m := by
    apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and]
  have hm_pos : 0 < m := by
    by_contra! hm0
    have : m = 0 := by omega
    subst this; rw [popcount_zero] at hr; omega
  have ha_lt_m : a < m := by
    have hle : a ≤ m := by
      have := maskSet_sub_of_and (n := n) hand
      by_contra! hgt
      have := Nat.and_le_right (n := a) (m := m)
      rw [hand] at this; omega
    omega
  have hxa_and : (m ^^^ a) &&& m = m ^^^ a := by
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun x => x.testBit k) hand
    rw [Nat.testBit_and] at this ⊢
    rw [Nat.testBit_xor]
    cases ha' : a.testBit k <;> cases hm' : m.testBit k <;> simp_all
  have hxa_pos : 0 < m ^^^ a := by
    by_contra! h0
    have : m ^^^ a = 0 := by omega
    have hEq : a = m := by
      apply Nat.eq_of_testBit_eq; intro k
      have := congrArg (fun x => x.testBit k) this
      rw [Nat.testBit_xor, Nat.zero_testBit] at this
      cases ha' : a.testBit k <;> cases hm' : m.testBit k <;> simp only [ha', hm'] at this ⊢ <;> first | rfl | cases this
    exact ham hEq
  have hxa_ne_a : a ≠ m ^^^ a := by
    intro heq
    have := congrArg (fun x => x &&& a) heq
    have hl : a &&& a = a := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; exact Bool.and_self _
    have hr' : (m ^^^ a) &&& a = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      have h1 := congrArg (fun x => x.testBit k) hand
      rw [Nat.testBit_and] at h1
      cases ha' : a.testBit k <;> cases hm' : m.testBit k <;> simp only [ha', hm'] at h1 ⊢ <;>
        first | rfl | exact absurd h1 (by decide)
    rw [hl, hr'] at this
    exact ha0 this
  have hca : 2 ≤ popcount n a := hD.card_ge_two a hPa
  have hcxa : 2 ≤ popcount n (m ^^^ a) := hD.card_ge_two (m ^^^ a) hPxa
  have hfa : forbB.testBit a = false := by
    cases h : forbB.testBit a with
    | false => rfl
    | true => exact absurd hPa (hforb a h)
  have hfxa : forbB.testBit (m ^^^ a) = false := by
    cases h : forbB.testBit (m ^^^ a) with
    | false => rfl
    | true => exact absurd hPxa (hforb (m ^^^ a) h)
  by_cases hcmp : a < m ^^^ a
  · have hle : a ≤ (m - 1) &&& m :=
      submask_le_pred_and (by apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; exact Bool.and_self _) hand ha_lt_m
    have res := checkBigLoop_sound (1 <<< popcount n m) ((m - 1) &&& m) hsub0 hloop
      a (Nat.pos_of_ne_zero ha0) hle hand hcmp
    rcases res with h | h | h | h
    · omega
    · omega
    · rw [hfa] at h; cases h
    · rw [hfxa] at h; cases h
  · have hcmp' : m ^^^ a < a := by omega
    have hle : m ^^^ a ≤ m := by
      have := Nat.and_le_right (n := m ^^^ a) (m := m)
      rw [hxa_and] at this; exact this
    have hne : m ^^^ a ≠ m := by
      intro heq
      have := congrArg (fun x => m ^^^ x) heq
      have h1 : m ^^^ (m ^^^ a) = a := by apply Nat.eq_of_testBit_eq; intro k; simp
      have h2 : m ^^^ m = 0 := by apply Nat.eq_of_testBit_eq; intro k; simp
      rw [h1, h2] at this; exact ha0 this
    have hxa_lt_m : m ^^^ a < m := by omega
    have hle' : m ^^^ a ≤ (m - 1) &&& m :=
      submask_le_pred_and (by apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; exact Bool.and_self _) hxa_and hxa_lt_m
    have hxor_inv : m ^^^ (m ^^^ a) = a := by apply Nat.eq_of_testBit_eq; intro k; simp
    have res := checkBigLoop_sound (1 <<< popcount n m) ((m - 1) &&& m) hsub0 hloop
      (m ^^^ a) hxa_pos hle' hxa_and (by rwa [hxor_inv])
    rw [hxor_inv] at res
    rcases res with h | h | h | h
    · omega
    · omega
    · rw [hfxa] at h; cases h
    · rw [hfa] at h; cases h

/-! ### Soundness of decodePerm and checkPermBlocks -/

lemma extractNth_spec : ∀ k l x l', extractNth k l = some (x, l') →
    l.Perm (x :: l') := by
  intro k
  induction k with
  | zero =>
    intro l x l' h
    cases l with
    | nil => cases h
    | cons a as => simp [extractNth] at h; rcases h with ⟨rfl, rfl⟩; exact List.Perm.refl _
  | succ k ih =>
    intro l x l' h
    cases l with
    | nil => cases h
    | cons a as =>
      simp only [extractNth] at h
      cases h' : extractNth k as with
      | none => rw [h'] at h; cases h
      | some p =>
        rw [h'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ((ih as p.1 p.2 h').cons a).trans (List.Perm.swap p.1 a p.2)

lemma applyDigits_perm : ∀ ds avail p, ds.length = avail.length →
    applyDigits ds avail = some p → p.Perm avail := by
  intro ds
  induction ds with
  | nil =>
    intro avail p hlen h
    cases avail with
    | nil => simp [applyDigits] at h; subst h; exact List.Perm.refl _
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    intro avail p hlen h
    simp only [applyDigits] at h
    cases h1 : extractNth d avail with
    | none => rw [h1] at h; cases h
    | some pr =>
      rcases pr with ⟨x, avail'⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : applyDigits ds avail' with
      | none => rw [h2] at h; cases h
      | some rest =>
        rw [h2] at h
        simp only [Option.some.injEq] at h
        subst h
        have hperm1 := extractNth_spec d avail x avail' h1
        have hlen' : ds.length = avail'.length := by
          have := hperm1.length_eq; simp at hlen this; omega
        exact ((ih avail' rest hlen' h2).cons x).trans hperm1.symm

lemma lehmerDigitsAux_len : ∀ k r code acc,
    (lehmerDigitsAux k r code acc).length = k + acc.length := by
  intro k
  induction k with
  | zero => intro r code acc; simp [lehmerDigitsAux]
  | succ k ih =>
    intro r code acc
    simp only [lehmerDigitsAux, ih, List.length_cons]; omega

lemma decodePerm_spec {n code : Nat} {p : List Nat} (h : decodePerm n code = some p) :
    p.length = n ∧ p.Nodup ∧ ∀ x ∈ p, x < n := by
  unfold decodePerm at h
  have hlen : (lehmerDigitsAux n 1 code []).length = (List.range n).length := by
    rw [lehmerDigitsAux_len, List.length_nil, List.length_range]; omega
  have hperm := applyDigits_perm _ _ p hlen h
  refine ⟨by rw [hperm.length_eq, List.length_range],
          hperm.nodup_iff.mpr List.nodup_range,
          fun x hx => List.mem_range.mp (hperm.subset hx)⟩

lemma checkPermBlocks_go_sound (n forbB pos : Nat) :
    ∀ (rem : List Nat) (cur len : Nat),
      checkPermBlocks.go n forbB pos rem cur len = true →
      ∀ k, 1 ≤ k → k ≤ rem.length →
        (pos = 0 → len + k ≠ n) →
        forbB.testBit (cur ||| listMask (rem.take k)) = true := by
  intro rem
  induction rem with
  | nil => intro cur len _ k hk hle; simp at hle; omega
  | cons y ys ih =>
    intro cur len hgo k hk hle hne
    simp only [checkPermBlocks.go, Bool.and_eq_true] at hgo
    obtain ⟨h1, h2⟩ := hgo
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        simp only [List.take_succ_cons, List.take_zero, listMask, Nat.or_zero]
        have hcond : ¬ ((pos == 0) = true ∧ (len + 1 == n) = true) := by
          simp only [beq_iff_eq]; rintro ⟨hp, hl⟩; exact hne hp hl
        rw [if_neg hcond] at h1
        exact h1
      | succ k'' =>
        simp only [List.take_succ_cons, listMask]
        have hor : cur ||| ((1 <<< y) ||| listMask (ys.take (k'' + 1))) =
            (cur ||| (1 <<< y)) ||| listMask (ys.take (k'' + 1)) := by
          apply Nat.eq_of_testBit_eq; intro t; simp [Nat.testBit_or, Bool.or_assoc]
        rw [hor]
        exact ih (cur ||| (1 <<< y)) (len + 1) h2 (k'' + 1) (by omega)
          (by simp at hle; omega) (fun hp => by have := hne hp; omega)

lemma checkPermBlocks_sound (n forbB : Nat) :
    ∀ (l : List Nat) (pos : Nat),
      checkPermBlocks n forbB l pos = true →
      ∀ i j, i < j → j ≤ l.length → 2 ≤ j - i → (pos + i = 0 → j - i ≠ n) →
        forbB.testBit (blockMask l i j) = true := by
  intro l
  induction l with
  | nil => intro pos _ i j hij hj; simp at hj; omega
  | cons x xs ih =>
    intro pos hchk i j hij hj hge2 hne
    simp only [checkPermBlocks, Bool.and_eq_true] at hchk
    obtain ⟨hgo, hrest⟩ := hchk
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [blockMask, List.drop_zero, Nat.sub_zero, List.take_succ_cons, listMask]
        exact checkPermBlocks_go_sound n forbB pos xs (1 <<< x) 1 hgo j' (by omega)
          (by simp at hj; omega) (fun hp => by have := hne (by omega); omega)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hbm : blockMask (x :: xs) (i' + 1) (j' + 1) = blockMask xs i' j' := by
          simp [blockMask]
        rw [hbm]
        exact ih (pos + 1) hrest i' j' (by omega) (by simp at hj; omega) (by omega)
          (fun hp => by omega)

/-! ## Part 6: Reduction lemmas (isolated vertex, full set, base cases, all atoms size 2) -/

lemma listMask_lt_two_pow {n : Nat} : ∀ (l : List Nat), (∀ x ∈ l, x < n) → listMask l < 2 ^ n := by
  intro l
  induction l with
  | nil => intro _; simp [listMask, Nat.two_pow_pos]
  | cons x xs ih =>
    intro hlt
    simp only [listMask]
    exact lt_two_pow_or (lt_two_pow_one_shiftLeft (hlt x (by simp)))
      (ih (fun y hy => hlt y (by simp [hy])))

lemma testBit_listMask (l : List Nat) (k : Nat) :
    (listMask l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [listMask]
  | cons x xs ih =>
    simp only [listMask, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    tauto

lemma popcount_listMask {n : Nat} : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) →
    popcount n (listMask l) = l.length := by
  intro l hnd hlt
  rw [← card_maskSet]
  have heq : maskSet n (listMask l) = (l.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hlt).toFinset := by
    ext ⟨k, hk⟩
    simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, testBit_listMask,
      List.mem_toFinset, List.mem_pmap]
    constructor
    · intro hmem; exact ⟨k, hmem, rfl⟩
    · rintro ⟨a, ha, hmk⟩; cases hmk; exact ha
  rw [heq, List.toFinset_card_of_nodup, List.length_pmap]
  exact hnd.pmap (fun a _ b _ h => congrArg Fin.val h)

lemma blockMask_singleton_popcount {n : Nat} {π : List Nat} (hnd : π.Nodup)
    (hlt : ∀ x ∈ π, x < n) (i : Nat) (hi : i < π.length) :
    popcount n (blockMask π i (i + 1)) = 1 := by
  unfold blockMask
  have hlen : ((π.drop i).take (i + 1 - i)).length = 1 := by simp; omega
  have hnd' : ((π.drop i).take (i + 1 - i)).Nodup := (hnd.drop).take
  have hlt' : ∀ x ∈ (π.drop i).take (i + 1 - i), x < n := fun x hx =>
    hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  rw [popcount_listMask _ hnd' hlt', hlen]

lemma admissible_of_perm_forb {n forbB : Nat} {P : Nat → Prop} (hD : Diffuse n P)
    (hforb : ∀ z, forbB.testBit z = true → ¬ P z)
    {p : List Nat} (hlen : p.length = n) (hnd : p.Nodup) (hlt : ∀ x ∈ p, x < n)
    (hchk : checkPermBlocks n forbB p 0 = true) : Admissible n P := by
  refine ⟨p, hlen, hnd, hlt, ?_⟩
  intro i j hij hj hne hP
  by_cases h1 : j - i = 1
  · have hj' : j = i + 1 := by omega
    subst hj'
    have hpc := blockMask_singleton_popcount (n := n) hnd hlt i (by omega)
    have hge := hD.card_ge_two _ hP
    omega
  · have hge2 : 2 ≤ j - i := by omega
    have hfb := checkPermBlocks_sound n forbB p 0 hchk i j hij (by omega) hge2
      (fun h0 => by have := hne (by omega); omega)
    exact hforb _ hfb hP

/-- If vertex `n` (the last vertex) is not in any element of `P`, reduce `n + 1` to `n` (for `n ≥ 2`). -/
lemma admissible_of_isolated_last {n : Nat} (hn : 2 ≤ n) {P : Nat → Prop}
    (hD : Diffuse (n + 1) P) (hiso : ∀ m, P m → m.testBit n = false)
    (hih : ∀ Q : Nat → Prop, Diffuse n Q → Admissible n Q) : Admissible (n + 1) P := by
  have hDn : Diffuse n (fun m => m < 2 ^ n ∧ P m) :=
    { lt_pow := fun m hm => hm.1
      card_ge_two := fun m hm => by
        have h := hD.card_ge_two m hm.2
        simp only [popcount, hiso m hm.2, Bool.false_eq_true, ↓reduceIte, zero_add] at h
        exact h
      disj_union := fun a b ha hb hdisj => ⟨lt_two_pow_or ha.1 hb.1, hD.disj_union a b ha.2 hb.2 hdisj⟩
      sub_diff := fun a b ha hb hsub hne => ⟨lt_two_pow_xor hb.1 ha.1, hD.sub_diff a b ha.2 hb.2 hsub hne⟩
      no_swap := fun m i j hm hi hj hmi hmj hP =>
        hD.no_swap m i j hm.2 (by omega) (by omega) hmi hmj hP.2 }
  obtain ⟨π', hlen', hnd', hlt', hblk'⟩ := hih _ hDn
  cases π' with
  | nil => simp at hlen'; omega
  | cons a tail =>
    have htail_len : tail.length = n - 1 := by simp at hlen'; omega
    have hnd_new : (a :: n :: tail).Nodup := by
      simp only [List.nodup_cons] at hnd' ⊢
      have ha_lt : a < n := hlt' a (by simp)
      have hn_not_tail : n ∉ tail := fun h => by have := hlt' n (by simp [h]); omega
      exact ⟨by intro h; simp only [List.mem_cons] at h; rcases h with rfl | h; omega; exact hnd'.1 h,
             hn_not_tail, hnd'.2⟩
    have hlt_new : ∀ x ∈ a :: n :: tail, x < n + 1 := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hxa | hxn | hx
      · have := hlt' a (by simp); omega
      · omega
      · have := hlt' x (by simp [hx]); omega
    refine ⟨a :: n :: tail, by simp at hlen' ⊢; omega, hnd_new, hlt_new, ?_⟩
    · intro i j hij hj hne hP
      have hnotn : n ∉ ((a :: n :: tail).drop i).take (j - i) := by
        intro hmem
        have htb : (blockMask (a :: n :: tail) i j).testBit n = true :=
          (testBit_listMask _ n).mpr hmem
        rw [hiso _ hP] at htb; cases htb
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero =>
            have hpc := blockMask_singleton_popcount (n := n + 1) hnd_new hlt_new 0 (by simp)
            have hge := hD.card_ge_two _ hP
            omega
          | succ j'' =>
            exfalso; apply hnotn; simp
      | succ i' =>
        cases i' with
        | zero =>
          exfalso; apply hnotn
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => omega
            | succ j'' => simp
        | succ i'' =>
          have hslice : ((a :: n :: tail).drop (i'' + 2)).take (j - (i'' + 2)) =
              ((a :: tail).drop (i'' + 1)).take ((j - 1) - (i'' + 1)) := by
            simp only [List.drop_succ_cons]
            congr 1; omega
          have hbm : blockMask (a :: n :: tail) (i'' + 2) j = blockMask (a :: tail) (i'' + 1) (j - 1) := by
            unfold blockMask; rw [hslice]
          rw [hbm] at hP
          have hlt_pow : blockMask (a :: tail) (i'' + 1) (j - 1) < 2 ^ n :=
            listMask_lt_two_pow _ (fun x hx => hlt' x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
          exact hblk' (i'' + 1) (j - 1) (by omega) (by omega) (by omega) ⟨hlt_pow, hP⟩

lemma admissible_of_isolated {n v : Nat} (hn : 3 ≤ n) (hv : v < n) {P : Nat → Prop}
    (hD : Diffuse n P) (hiso : ∀ m, P m → m.testBit v = false)
    (hih : ∀ Q : Nat → Prop, Diffuse (n - 1) Q → Admissible (n - 1) Q) : Admissible n P := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply admissible_of_swap hv (show k < k + 1 by omega)
  apply admissible_of_isolated_last (by omega) (diffuse_swap hv (by omega) hD)
  · intro m hm
    have := hiso _ hm
    rw [testBit_swapMask] at this
    by_cases hvk : v = k
    · subst hvk; simpa using this
    · simp only [↓reduceIte] at this; exact this
  · simpa using hih

/-- If `full n ∈ P`, reduce `n` to `n - 1` by deleting the last vertex and appending it at the end. -/
lemma admissible_of_full_mem {n : Nat} (hn : 1 ≤ n) {P : Nat → Prop}
    (hD : Diffuse n P) (hfull : P (full n))
    (hih : ∀ Q : Nat → Prop, Diffuse (n - 1) Q → Admissible (n - 1) Q) : Admissible n P := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hDk : Diffuse k (fun m => m < 2 ^ k ∧ P m) :=
    { lt_pow := fun m hm => hm.1
      card_ge_two := fun m hm => by
        have h := hD.card_ge_two m hm.2
        have hbit : m.testBit k = false := (lt_two_pow_iff k m).mp hm.1 k (le_refl k)
        simp only [popcount, hbit, Bool.false_eq_true, ↓reduceIte, zero_add] at h
        exact h
      disj_union := fun a b ha hb hdisj => ⟨lt_two_pow_or ha.1 hb.1, hD.disj_union a b ha.2 hb.2 hdisj⟩
      sub_diff := fun a b ha hb hsub hne => ⟨lt_two_pow_xor hb.1 ha.1, hD.sub_diff a b ha.2 hb.2 hsub hne⟩
      no_swap := fun m i j hm hi hj hmi hmj hP =>
        hD.no_swap m i j hm.2 (by omega) (by omega) hmi hmj hP.2 }
  obtain ⟨π', hlen', hnd', hlt', hblk'⟩ := hih _ hDk
  have hlt_k : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hlt_k] at hlen' hlt' hblk'
  have hfull_k_not : ¬ P (full k) := by
    intro hPk
    have hand : full k &&& full (k + 1) = full k := full_and_eq_self (lt_trans (full_lt_two_pow k) (Nat.pow_lt_pow_right (by omega) (by omega)))
    have hne : full k ≠ full (k + 1) := by
      intro heq
      have := congrArg (fun x => x.testBit k) heq
      rw [testBit_full, testBit_full] at this; simp at this
    have hd := hD.sub_diff _ _ hPk hfull hand hne
    have hxor : full (k + 1) ^^^ full k = 1 <<< k := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_xor, testBit_full, testBit_full, testBit_one_shiftLeft]
      by_cases ht : t < k
      · have h1 : t < k + 1 := by omega
        have h2 : k ≠ t := by omega
        simp [ht, h1, h2]
      · by_cases htk : t = k
        · subst htk; simp
        · have h1 : ¬ t < k + 1 := by omega
          have h2 : k ≠ t := Ne.symm htk
          simp [ht, h1, h2]
    rw [hxor] at hd
    have hpc := hD.card_ge_two _ hd
    rw [popcount_one_shiftLeft (by omega)] at hpc
    omega
  refine ⟨π' ++ [k], by simp [hlen'], ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd', List.nodup_singleton k, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; have := hlt' x hx; omega⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := hlt' x hx; omega
    · omega
  · intro i j hij hj hne hP
    by_cases hjk : j ≤ k
    · have hslice : ((π' ++ [k]).drop i).take (j - i) = (π'.drop i).take (j - i) := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      have hbm : blockMask (π' ++ [k]) i j = blockMask π' i j := by unfold blockMask; rw [hslice]
      rw [hbm] at hP
      by_cases hall : i = 0 ∧ j = k
      · rcases hall with ⟨hi0, hjk'⟩
        subst hi0; subst hjk'
        have hfull_eq : blockMask π' 0 j = full j := by
          apply maskSet_injective (listMask_lt_two_pow _ (fun x hx => hlt' x (List.mem_of_mem_take hx)))
            (full_lt_two_pow j)
          rw [maskSet_full]
          apply Finset.eq_univ_of_card
          rw [card_maskSet]
          change popcount j (listMask ((π'.drop 0).take (j - 0))) = Fintype.card (Fin j)
          rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by omega),
            popcount_listMask π' hnd' hlt', hlen', Fintype.card_fin]
        rw [hfull_eq] at hP
        exact hfull_k_not hP
      · have hlt_pow : blockMask π' i j < 2 ^ k :=
          listMask_lt_two_pow _ (fun x hx => hlt' x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        exact hblk' i j hij hjk (fun h0 => fun hjk' => hall ⟨h0, hjk'⟩) ⟨hlt_pow, hP⟩
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      have hi_pos : 0 < i := by
        by_contra! hi0
        have : i = 0 := by omega
        exact hne this rfl
      -- Complement of blockMask (π' ++ [k]) i (k+1) is blockMask π' 0 i!
      have hcompl : full (k + 1) ^^^ blockMask (π' ++ [k]) i (k + 1) = blockMask π' 0 i := by
        apply maskSet_injective
          (lt_two_pow_xor (full_lt_two_pow _) (hD.lt_pow _ hP))
          (lt_trans (listMask_lt_two_pow _ (fun x hx => hlt' x (List.mem_of_mem_take hx)))
            (Nat.pow_lt_pow_right (by omega) (by omega)))
        ext ⟨t, ht⟩
        simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor,
          testBit_full, ht, decide_true, Bool.true_xor]
        have hmem_all : t ∈ π' ++ [k] := by
          by_cases htk : t < k
          · exact List.mem_append_left _ (by
              have hsub : ∀ x ∈ π', x ∈ List.range k := fun x hx => List.mem_range.mpr (hlt' x hx)
              have hcard : π'.toFinset = (List.range k).toFinset :=
                Finset.eq_of_subset_of_card_le
                  (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
                  (by rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup List.nodup_range,
                          hlen', List.length_range])
              exact List.mem_toFinset.mp (hcard ▸ List.mem_toFinset.mpr (List.mem_range.mpr htk)))
          · have : t = k := by omega
            subst this; simp
        have hsplit : π' ++ [k] = π'.take i ++ ((π' ++ [k]).drop i).take (k + 1 - i) := by
          have h1 : ((π' ++ [k]).drop i).take (k + 1 - i) = (π' ++ [k]).drop i :=
            List.take_of_length_le (by simp [hlen'])
          have h2 : π'.take i = (π' ++ [k]).take i :=
            (List.take_append_of_le_length (by omega : i ≤ π'.length)).symm
          rw [h1, h2, List.take_append_drop]
        have hnd_all : (π' ++ [k]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd', List.nodup_singleton k, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; have := hlt' x hx; omega⟩
        rw [hsplit, List.nodup_append] at hnd_all
        have hdisj : ∀ x ∈ π'.take i, x ∉ ((π' ++ [k]).drop i).take (k + 1 - i) :=
          fun x hx hmem => hnd_all.2.2 x hx x hmem rfl
        have hunion : t ∈ π'.take i ∨ t ∈ ((π' ++ [k]).drop i).take (k + 1 - i) := by
          rw [hsplit, List.mem_append] at hmem_all; exact hmem_all
        simp only [blockMask, Nat.sub_zero]
        by_cases hmem1 : t ∈ π'.take i
        · have hnot2 : t ∉ ((π' ++ [k]).drop i).take (k + 1 - i) := hdisj t hmem1
          have hb1 : (listMask (π'.take i)).testBit t = true := (testBit_listMask _ t).mpr hmem1
          have hb2 : (listMask (((π' ++ [k]).drop i).take (k + 1 - i))).testBit t = false := by
            cases h : (listMask (((π' ++ [k]).drop i).take (k + 1 - i))).testBit t with
            | false => rfl
            | true => exact absurd ((testBit_listMask _ t).mp h) hnot2
          simp [hb1, hb2]
        · have hmem2 : t ∈ ((π' ++ [k]).drop i).take (k + 1 - i) := hunion.resolve_left hmem1
          have hb1 : (listMask (π'.take i)).testBit t = false := by
            cases h : (listMask (π'.take i)).testBit t with
            | false => rfl
            | true => exact absurd ((testBit_listMask _ t).mp h) hmem1
          have hb2 : (listMask (((π' ++ [k]).drop i).take (k + 1 - i))).testBit t = true :=
            (testBit_listMask _ t).mpr hmem2
          simp [hb1, hb2]
      have hne_full : blockMask (π' ++ [k]) i (k + 1) ≠ full (k + 1) := by
        intro heq
        rw [heq] at hcompl
        have h0 : full (k + 1) ^^^ full (k + 1) = 0 := by apply Nat.eq_of_testBit_eq; intro t; simp
        rw [h0] at hcompl
        have hpc := congrArg (popcount k) hcompl
        rw [popcount_zero, blockMask, List.drop_zero, Nat.sub_zero,
            popcount_listMask _ hnd'.take (fun x hx => hlt' x (List.mem_of_mem_take hx)),
            List.length_take, hlen'] at hpc
        omega
      have hP_pref : P (blockMask π' 0 i) := by
        rw [← hcompl]
        exact hD.sub_diff _ _ hP hfull (full_and_eq_self (hD.lt_pow _ hP)) hne_full
      have hlt_pow : blockMask π' 0 i < 2 ^ k :=
        listMask_lt_two_pow _ (fun x hx => hlt' x (List.mem_of_mem_take hx))
      have hi_le_k : i ≤ k := by omega
      have hi_ne_k : i ≠ k := by
        intro heq; subst heq
        have hfull_eq : blockMask π' 0 i = full i := by
          apply maskSet_injective hlt_pow (full_lt_two_pow i)
          rw [maskSet_full]
          apply Finset.eq_univ_of_card
          rw [card_maskSet, blockMask, List.drop_zero, Nat.sub_zero,
              List.take_of_length_le (by omega),
              popcount_listMask π' hnd' hlt', hlen', Fintype.card_fin]
        rw [hfull_eq] at hP_pref
        exact hfull_k_not hP_pref
      exact hblk' 0 i hi_pos hi_le_k (fun _ => hi_ne_k) ⟨hlt_pow, hP_pref⟩

/-! ### Soundness of checkCert -/

lemma checkBigList_sound {n r : Nat} {P : Nat → Prop} (hD : Diffuse n P) (hM : MaxAtom n r P) :
    ∀ ms forbB forbB',
      (∀ z, forbB.testBit z = true → ¬ P z) →
      checkBigList n r ms forbB = some forbB' →
      (∀ z, forbB'.testBit z = true → ¬ P z) := by
  intro ms
  induction ms with
  | nil => intro forbB forbB' hf h; simp [checkBigList] at h; subst h; exact hf
  | cons m ms ih =>
    intro forbB forbB' hf h
    simp only [checkBigList] at h
    split_ifs at h with hcb
    · apply ih (forbB ||| (1 <<< m)) forbB' _ h
      intro z hz
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hz
      rcases hz with hz | rfl
      · exact hf z hz
      · exact checkBig_sound hD hM hf hcb

lemma expandOnce_sound {n r inB forbB : Nat} (tw : List Nat)
    (htw : checkTwins n inB forbB tw = true) :
    ∀ (bs : Nat),
      (∀ Q : Nat → Prop, Diffuse n Q → ¬ Q (full n) → MaxAtom n r Q →
        (∀ m, inB.testBit m = true → Q m) →
        (∀ m, forbB.testBit m = true → ¬ Q m) →
        (∃ y, bs.testBit y = true ∧ Q y) → Admissible n Q) →
      ∀ P : Nat → Prop, Diffuse n P → ¬ P (full n) → MaxAtom n r P →
        (∀ m, inB.testBit m = true → P m) →
        (∀ m, forbB.testBit m = true → ¬ P m) →
        (∃ y, (expandOnce n tw bs).testBit y = true ∧ P y) → Admissible n P := by
  induction tw with
  | nil => intro bs hbase P hD hf hM hin hforb hex; exact hbase P hD hf hM hin hforb hex
  | cons p ps ih =>
    simp only [checkTwins, Bool.and_eq_true] at htw
    obtain ⟨ht1, htrest⟩ := htw
    obtain ⟨hij, hjn, hin_sw, hforb_sw⟩ := isTwin_sound ht1
    have hin_lt : p / 9 < n := by omega
    intro bs hbase
    apply ih htrest (applySwapBitset n (p / 9) (p % 9) bs)
    intro Q hDQ hfQ hMQ hinQ hforbQ ⟨y, hy, hQy⟩
    rcases testBit_applySwapBitset hij hjn hy with hy0 | ⟨hylt, hy1⟩
    · exact hbase Q hDQ hfQ hMQ hinQ hforbQ ⟨y, hy0, hQy⟩
    · apply admissible_of_swap hin_lt hjn
      apply hbase (fun m => Q (swapMask m (p / 9) (p % 9)))
        (diffuse_swap hin_lt hjn hDQ)
        (by rw [swapMask_full hin_lt hjn]; exact hfQ)
        (maxAtom_swap hin_lt hjn hMQ)
      · intro m hm
        have hlt : m < 2 ^ n := hDQ.lt_pow m (hinQ m hm)
        exact hinQ _ (by rw [hin_sw m hlt]; exact hm)
      · intro m hm hQ
        have hlt' : swapMask m (p / 9) (p % 9) < 2 ^ n := hDQ.lt_pow _ hQ
        have hlt : m < 2 ^ n := by
          have := swapMask_lt hlt' hin_lt hjn
          rwa [swapMask_involutive] at this
        exact hforbQ _ (by rw [hforb_sw m hlt]; exact hm) hQ
      · exact ⟨swapMask y (p / 9) (p % 9), hy1, by rwa [swapMask_involutive]⟩

lemma expandOrb_sound {n r inB forbB : Nat} (tw : List Nat)
    (htw : checkTwins n inB forbB tw = true) :
    ∀ (fuel bs : Nat),
      (∀ Q : Nat → Prop, Diffuse n Q → ¬ Q (full n) → MaxAtom n r Q →
        (∀ m, inB.testBit m = true → Q m) →
        (∀ m, forbB.testBit m = true → ¬ Q m) →
        (∃ y, bs.testBit y = true ∧ Q y) → Admissible n Q) →
      ∀ P : Nat → Prop, Diffuse n P → ¬ P (full n) → MaxAtom n r P →
        (∀ m, inB.testBit m = true → P m) →
        (∀ m, forbB.testBit m = true → ¬ P m) →
        (∃ y, (expandOrb n tw fuel bs).testBit y = true ∧ P y) → Admissible n P := by
  intro fuel
  induction fuel with
  | zero => intro bs hbase P hD hf hM hin hforb hex; exact hbase P hD hf hM hin hforb hex
  | succ fuel ih =>
    intro bs hbase P hD hf hM hin hforb hex
    simp only [expandOrb] at hex
    split_ifs at hex with heq
    · exact hbase P hD hf hM hin hforb hex
    · exact ih (expandOnce n tw bs) (expandOnce_sound tw htw bs hbase) P hD hf hM hin hforb hex

lemma checkCert_sound {n r : Nat} (hn : 3 ≤ n)
    (hih : ∀ Q : Nat → Prop, Diffuse (n - 1) Q → Admissible (n - 1) Q) :
    ∀ (c : Cert) (inB forbB : Nat),
      checkCert n r inB forbB c = true →
      ∀ P : Nat → Prop, Diffuse n P → ¬ P (full n) → MaxAtom n r P →
        (∀ m, inB.testBit m = true → P m) →
        (∀ m, forbB.testBit m = true → ¬ P m) →
        Admissible n P := by
  intro c
  induction c with
  | P code =>
    intro inB forbB hchk P hD _ _ _ hforb
    simp only [checkCert] at hchk
    cases hd : decodePerm n code with
    | none => rw [hd] at hchk; cases hchk
    | some p =>
      rw [hd] at hchk
      obtain ⟨hlen, hnd, hlt⟩ := decodePerm_spec hd
      exact admissible_of_perm_forb hD hforb hlen hnd hlt hchk
  | I v =>
    intro inB forbB hchk P hD hfull _ _ hforb
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨hv, hcm⟩ := hchk
    apply admissible_of_isolated hn hv hD _ hih
    intro m hPm
    by_contra hbit
    have hbit' : m.testBit v = true := by cases hc : m.testBit v <;> simp_all
    have hne_full : m ≠ full n := fun heq => hfull (heq ▸ hPm)
    have hcm_bit := testBit_containingMask hv (by omega) (hD.lt_pow m hPm)
      (hD.card_ge_two m hPm) hne_full hbit'
    have hfb : forbB.testBit m = true := by
      have := congrArg (fun x => x.testBit m) hcm
      rw [Nat.testBit_and, hcm_bit, Bool.true_and] at this
      exact this
    exact hforb m hfb hPm
  | B x cOut cIn ihOut ihIn =>
    intro inB forbB hchk P hD hfull hM hin hforb
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hOut : checkCert n r inB (forbB ||| 1 <<< x) cOut = true := hchk.1.2
    have hIn : checkCert n r (inB ||| 1 <<< x) (forbB ||| forbidBy n x) cIn = true := hchk.2
    by_cases hPx : P x
    · apply ihIn (inB ||| (1 <<< x)) (forbB ||| forbidBy n x) hIn P hD hfull hM
      · intro m hm
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hm
        rcases hm with hm | rfl
        · exact hin m hm
        · exact hPx
      · intro m hm
        rw [Nat.testBit_or, Bool.or_eq_true] at hm
        rcases hm with hm | hm
        · exact hforb m hm
        · exact forbidBy_sound hD hfull hPx hm
    · apply ihOut inB (forbB ||| (1 <<< x)) hOut P hD hfull hM hin
      intro m hm
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with hm | rfl
      · exact hforb m hm
      · exact hPx
  | O x tw cOut cIn ihOut ihIn =>
    intro inB forbB hchk P hD hfull hM hin hforb
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have htw : checkTwins n inB forbB tw = true := hchk.1.2
    have hOut : checkCert n r inB (forbB ||| expandOrb n tw 16 (1 <<< x)) cOut = true := hchk.2.1
    have hIn : checkCert n r (inB ||| 1 <<< x) (forbB ||| forbidBy n x) cIn = true := hchk.2.2
    let orbB := expandOrb n tw 16 (1 <<< x)
    by_cases hex : ∃ y, orbB.testBit y = true ∧ P y
    · apply expandOrb_sound tw htw 16 (1 <<< x) _ P hD hfull hM hin hforb hex
      intro Q hDQ hfQ hMQ hinQ hforbQ ⟨y, hy, hQy⟩
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at hy
      subst hy
      apply ihIn (inB ||| (1 <<< x)) (forbB ||| forbidBy n x) hIn Q hDQ hfQ hMQ
      · intro m hm
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hm
        rcases hm with hm | rfl
        · exact hinQ m hm
        · exact hQy
      · intro m hm
        rw [Nat.testBit_or, Bool.or_eq_true] at hm
        rcases hm with hm | hm
        · exact hforbQ m hm
        · exact forbidBy_sound hDQ hfQ hQy hm
    · push_neg at hex
      apply ihOut inB (forbB ||| orbB) hOut P hD hfull hM hin
      intro m hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · exact hforb m hm
      · exact hex m hm
  | U a b c ih =>
    intro inB forbB hchk P hD hfull hM hin hforb
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨ha, hb⟩, hdisj⟩, _⟩, hc⟩ := hchk
    have hPu : P (a ||| b) := hD.disj_union a b (hin a ha) (hin b hb) hdisj
    apply ih (inB ||| (1 <<< (a ||| b))) (forbB ||| forbidBy n (a ||| b)) hc P hD hfull hM
    · intro m hm
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with hm | rfl
      · exact hin m hm
      · exact hPu
    · intro m hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · exact hforb m hm
      · exact forbidBy_sound hD hfull hPu hm
  | D a b c ih =>
    intro inB forbB hchk P hD hfull hM hin hforb
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hsub⟩, hne⟩, _⟩, hc⟩ := hchk
    have hPd : P (b ^^^ a) := hD.sub_diff a b (hin a ha) (hin b hb) hsub hne
    apply ih (inB ||| (1 <<< (b ^^^ a))) (forbB ||| forbidBy n (b ^^^ a)) hc P hD hfull hM
    · intro m hm
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with hm | rfl
      · exact hin m hm
      · exact hPd
    · intro m hm
      rw [Nat.testBit_or, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · exact hforb m hm
      · exact forbidBy_sound hD hfull hPd hm
  | Ms ms c ih =>
    intro inB forbB hchk P hD hfull hM hin hforb
    simp only [checkCert] at hchk
    cases hbl : checkBigList n r ms forbB with
    | none => rw [hbl] at hchk; cases hchk
    | some forbB' =>
      rw [hbl] at hchk
      exact ih inB forbB' hchk P hD hfull hM hin (checkBigList_sound hD hM ms forbB forbB' hforb hbl)
  | u a b =>
    intro inB forbB hchk P hD hfull _ hin hforb
    simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨ha, hb⟩, hdisj⟩, hcon⟩ := hchk
    have hPu : P (a ||| b) := hD.disj_union a b (hin a ha) (hin b hb) hdisj
    rcases hcon with heq | hfb
    · exact absurd (heq ▸ hPu) hfull
    · exact absurd hPu (hforb _ hfb)
  | d a b =>
    intro inB forbB hchk P hD _ _ hin hforb
    simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨ha, hb⟩, hsub⟩, hne⟩, hcon⟩ := hchk
    have hPd : P (b ^^^ a) := hD.sub_diff a b (hin a ha) (hin b hb) hsub hne
    rcases hcon with hlt | hfb
    · have := hD.card_ge_two _ hPd; omega
    · exact absurd hPd (hforb _ hfb)
  | f m =>
    intro inB forbB hchk P _ _ _ hin hforb
    simp only [checkCert, Bool.and_eq_true] at hchk
    exact absurd (hin m hchk.1) (hforb m hchk.2)

lemma runCert_sound {n r : Nat} (hn : 3 ≤ n) (hr : r < n) (c : Cert)
    (hchk : runCert n r c = true)
    (hih : ∀ Q : Nat → Prop, Diffuse (n - 1) Q → Admissible (n - 1) Q)
    {P : Nat → Prop} (hD : Diffuse n P) (hfull : ¬ P (full n)) (hM : MaxAtom n r P)
    (hm0 : P ((1 <<< r) - 1))
    (hsub : ∀ s, 0 < s → s < (1 <<< r) - 1 → ¬ P s) : Admissible n P := by
  unfold runCert at hchk
  apply checkCert_sound hn hih c (1 <<< ((1 <<< r) - 1)) (initForb n r) hchk P hD hfull hM
  · intro m hm
    rw [testBit_one_shiftLeft, decide_eq_true_eq] at hm
    subst hm; exact hm0
  · intro m hm
    unfold initForb at hm
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
        show (1 : Nat) = 1 <<< 0 from rfl, testBit_one_shiftLeft] at hm
      by_cases h0 : m = 0
      · subst h0; intro hP0; have := hD.card_ge_two 0 hP0; rw [popcount_zero] at this; omega
      · have hne0 : ¬ (0 = m) := Ne.symm h0
        simp only [hne0, decide_false, Bool.xor_false, decide_eq_true_eq] at hm
        exact hsub m (Nat.pos_of_ne_zero h0) hm
    · exact forbidBy_sound hD hfull hm0 hm

/-! ## Part 7: Base cases n ≤ 3, all-atoms-size-2, and general relabeling -/

lemma admissible_le_two {n : Nat} (hn : n ≤ 2) {P : Nat → Prop} (hD : Diffuse n P) :
    Admissible n P := by
  refine ⟨List.range n, List.length_range, List.nodup_range,
    fun x hx => List.mem_range.mp hx, ?_⟩
  intro i j hij hj hne hP
  have hj' : j = i + 1 := by omega
  subst hj'
  have hpc := blockMask_singleton_popcount (n := n) List.nodup_range
    (fun x hx => List.mem_range.mp hx) i (by rw [List.length_range]; omega)
  have hge := hD.card_ge_two _ hP
  omega

lemma admissible_three {P : Nat → Prop} (hD : Diffuse 3 P) : Admissible 3 P := by
  by_cases hfull : P (full 3)
  · exact admissible_of_full_mem (by omega) hD hfull (fun Q hQ => admissible_le_two (by omega) hQ)
  · -- At most one 2-element set is in P; put the third element in the middle!
    have hno2 : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → a ≠ b → a ≠ c → b ≠ c →
        P ((1 <<< a) ||| (1 <<< b)) →
        ¬ P ((1 <<< a) ||| (1 <<< c)) ∧ ¬ P ((1 <<< b) ||| (1 <<< c)) := by
      intro a b c ha hb hc hab hac hbc hPab
      have h1 : ((1 <<< a) ||| (1 <<< b)).testBit b = true := by
        rw [Nat.testBit_or, testBit_one_shiftLeft]; simp
      have h2 : ((1 <<< a) ||| (1 <<< b)).testBit c = false := by
        rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
        simp [hac, hbc]
      have h3 : ((1 <<< a) ||| (1 <<< b)) ^^^ (1 <<< b) ^^^ (1 <<< c) = (1 <<< a) ||| (1 <<< c) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
          testBit_one_shiftLeft, testBit_one_shiftLeft, testBit_one_shiftLeft]
        by_cases hka : a = k
        · subst hka; simp [hab.symm, hac.symm]
        · by_cases hkb : b = k
          · subst hkb; simp [hka, hbc.symm]
          · by_cases hkc : c = k
            · subst hkc; simp [hka, hkb]
            · simp [hka, hkb, hkc]
      have h4 : ((1 <<< a) ||| (1 <<< b)).testBit a = true := by
        rw [Nat.testBit_or, testBit_one_shiftLeft]; simp
      have h5 : ((1 <<< a) ||| (1 <<< b)) ^^^ (1 <<< a) ^^^ (1 <<< c) = (1 <<< b) ||| (1 <<< c) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
          testBit_one_shiftLeft, testBit_one_shiftLeft, testBit_one_shiftLeft]
        by_cases hka : a = k
        · subst hka; simp [hab.symm, hac.symm]
        · by_cases hkb : b = k
          · subst hkb; simp [hka, hbc.symm]
          · by_cases hkc : c = k
            · subst hkc; simp [hka, hkb]
            · simp [hka, hkb, hkc]
      exact ⟨by rw [← h3]; exact hD.no_swap _ b c hPab hb hc h1 h2,
             by rw [← h5]; exact hD.no_swap _ a c hPab ha hc h4 h2⟩
    have mk_adm : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → a ≠ b → a ≠ c → b ≠ c →
        ¬ P ((1 <<< a) ||| (1 <<< b)) → ¬ P ((1 <<< b) ||| (1 <<< c)) → Admissible 3 P := by
      intro a b c ha hb hc hab hac hbc h1 h2
      have hlt3 : ∀ x ∈ [a, b, c], x < 3 := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      refine ⟨[a, b, c], rfl, by simp [hab, hac, hbc], hlt3, ?_⟩
      intro i j hij hj hne hP
      have hi3 : i < 3 := by omega
      interval_cases i <;> interval_cases j
      · have hpc := blockMask_singleton_popcount (n := 3) (π := [a, b, c])
          (by simp [hab, hac, hbc]) hlt3 0 (by simp)
        have hge := hD.card_ge_two _ hP; change popcount 3 (blockMask [a, b, c] 0 1) = 1 at hpc; omega
      · exact h1 (by simpa [blockMask, listMask] using hP)
      · exact hne rfl rfl
      · have hpc := blockMask_singleton_popcount (n := 3) (π := [a, b, c])
          (by simp [hab, hac, hbc]) hlt3 1 (by simp)
        have hge := hD.card_ge_two _ hP; change popcount 3 (blockMask [a, b, c] 1 2) = 1 at hpc; omega
      · exact h2 (by simpa [blockMask, listMask] using hP)
      · have hpc := blockMask_singleton_popcount (n := 3) (π := [a, b, c])
          (by simp [hab, hac, hbc]) hlt3 2 (by simp)
        have hge := hD.card_ge_two _ hP; change popcount 3 (blockMask [a, b, c] 2 3) = 1 at hpc; omega
    by_cases h01 : P ((1 <<< 0) ||| (1 <<< 1))
    · obtain ⟨h02, h12⟩ := hno2 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h01
      have h21 : ¬ P ((1 <<< 2) ||| (1 <<< 1)) := by rwa [Nat.or_comm]
      exact mk_adm 0 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h02 h21
    · by_cases h12 : P ((1 <<< 1) ||| (1 <<< 2))
      · obtain ⟨h10, h20⟩ := hno2 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h12
        have h02 : ¬ P ((1 <<< 0) ||| (1 <<< 2)) := by rwa [Nat.or_comm]
        exact mk_adm 1 0 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h10 h02
      · exact mk_adm 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h01 h12

/-- General permutation relabeling of `Admissible`. -/
def permMask (n : Nat) (σ : Equiv.Perm (Fin n)) (m : Nat) : Nat :=
  ∑ i ∈ maskSet n m, 2 ^ (σ i).val

lemma testBit_permMask (n : Nat) (σ : Equiv.Perm (Fin n)) (m k : Nat) :
    (permMask n σ m).testBit k =
      if hk : k < n then m.testBit (σ.symm ⟨k, hk⟩).val else false := by
  classical
  have hsum : ∀ (S : Finset (Fin n)) (k : Nat),
      (∑ i ∈ S, 2 ^ i.val).testBit k = if hk : k < n then decide (⟨k, hk⟩ ∈ S) else false := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k; simp
    | insert a s ha ih =>
      intro k
      rw [Finset.sum_insert ha]
      have hdisj : (2 ^ a.val) &&& (∑ i ∈ s, 2 ^ i.val) = 0 := by
        apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_and, Nat.testBit_two_pow, ih t, Nat.zero_testBit]
        by_cases hta : a.val = t
        · subst hta; simp [a.isLt, ha]
        · simp [hta]
      rw [add_eq_or_of_and_eq_zero _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih k]
      by_cases hk : k < n
      · simp only [hk, ↓reduceDIte, Finset.mem_insert]
        by_cases hak : a.val = k
        · have : (⟨k, hk⟩ : Fin n) = a := Fin.ext hak.symm
          simp [hak, this]
        · have : (⟨k, hk⟩ : Fin n) ≠ a := fun h => hak (congrArg Fin.val h).symm
          simp [hak, this]
      · have hak : a.val ≠ k := by have := a.isLt; omega
        simp [hk, hak]
  have heq : permMask n σ m = ∑ j ∈ (maskSet n m).image σ, 2 ^ j.val := by
    unfold permMask
    rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
  rw [heq, hsum]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte, Finset.mem_image, maskSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases htb : m.testBit (σ.symm ⟨k, hk⟩).val = true
    · simp only [htb, decide_eq_true_iff]
      exact ⟨σ.symm ⟨k, hk⟩, htb, σ.apply_symm_apply _⟩
    · have htb' : m.testBit (σ.symm ⟨k, hk⟩).val = false := by cases h : m.testBit _ <;> simp_all
      simp only [htb', decide_eq_false_iff_not]
      rintro ⟨a, ha, hσa⟩
      have : a = σ.symm ⟨k, hk⟩ := by rw [← hσa, σ.symm_apply_apply]
      subst this; rw [htb'] at ha; cases ha
  · simp [hk]

/-! ## Part 8: General relabeling, all-atoms-size-2, inductive step, and Sequenceable bridge -/

lemma permMask_lt (n : Nat) (σ : Equiv.Perm (Fin n)) (m : Nat) : permMask n σ m < 2 ^ n := by
  rw [lt_two_pow_iff]; intro k hk; rw [testBit_permMask, dif_neg (by omega)]

lemma permMask_symm_cancel {n m : Nat} (σ : Equiv.Perm (Fin n)) (hm : m < 2 ^ n) :
    permMask n σ.symm (permMask n σ m) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_permMask]
  by_cases hk : k < n
  · rw [dif_pos hk, testBit_permMask]
    have hlt' : (σ.symm.symm ⟨k, hk⟩).val < n := (σ.symm.symm ⟨k, hk⟩).isLt
    rw [dif_pos hlt']
    simp [Fin.eta]
  · rw [dif_neg hk, (lt_two_pow_iff n m).mp hm k (by omega)]

lemma permMask_or (n : Nat) (σ : Equiv.Perm (Fin n)) (a b : Nat) :
    permMask n σ (a ||| b) = permMask n σ a ||| permMask n σ b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, testBit_permMask, testBit_permMask, testBit_permMask]
  by_cases hk : k < n <;> simp [hk, Nat.testBit_or]

lemma permMask_and (n : Nat) (σ : Equiv.Perm (Fin n)) (a b : Nat) :
    permMask n σ (a &&& b) = permMask n σ a &&& permMask n σ b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, testBit_permMask, testBit_permMask, testBit_permMask]
  by_cases hk : k < n <;> simp [hk, Nat.testBit_and]

lemma permMask_xor (n : Nat) (σ : Equiv.Perm (Fin n)) (a b : Nat) :
    permMask n σ (a ^^^ b) = permMask n σ a ^^^ permMask n σ b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, testBit_permMask, testBit_permMask, testBit_permMask]
  by_cases hk : k < n <;> simp [hk, Nat.testBit_xor]

lemma permMask_zero (n : Nat) (σ : Equiv.Perm (Fin n)) : permMask n σ 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_permMask, Nat.zero_testBit]; split_ifs <;> simp

lemma permMask_full (n : Nat) (σ : Equiv.Perm (Fin n)) : permMask n σ (full n) = full n := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_permMask, testBit_full]
  by_cases hk : k < n <;> simp [hk, testBit_full]

lemma permMask_one_shiftLeft {n i : Nat} (σ : Equiv.Perm (Fin n)) (hi : i < n) :
    permMask n σ (1 <<< i) = 1 <<< (σ ⟨i, hi⟩).val := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_permMask, testBit_one_shiftLeft]
  by_cases hk : k < n
  · rw [dif_pos hk, testBit_one_shiftLeft]
    by_cases heq : (σ ⟨i, hi⟩).val = k
    · have hfin : σ ⟨i, hi⟩ = ⟨k, hk⟩ := Fin.ext heq
      have hsym : σ.symm ⟨k, hk⟩ = ⟨i, hi⟩ := by rw [← hfin, σ.symm_apply_apply]
      simp [heq, hsym]
    · have hne : i ≠ (σ.symm ⟨k, hk⟩).val := by
        intro h
        have hfin : (⟨i, hi⟩ : Fin n) = σ.symm ⟨k, hk⟩ := Fin.ext h
        have : σ ⟨i, hi⟩ = ⟨k, hk⟩ := by rw [hfin, σ.apply_symm_apply]
        exact heq (congrArg Fin.val this)
      simp [heq, hne]
  · rw [dif_neg hk]
    have : (σ ⟨i, hi⟩).val ≠ k := by have := (σ ⟨i, hi⟩).isLt; omega
    simp [this]

lemma popcount_permMask (n : Nat) (σ : Equiv.Perm (Fin n)) (m : Nat) :
    popcount n (permMask n σ m) = popcount n m := by
  rw [← card_maskSet, ← card_maskSet]
  apply Finset.card_nbij (fun x => σ.symm x)
  · intro x hx
    simp only [Finset.mem_coe, maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_permMask, x.isLt, ↓reduceDIte] at hx ⊢
    exact hx
  · intro a _ b _ hab; exact σ.symm.injective hab
  · intro y hy
    refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
    simp only [Finset.mem_coe, maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_permMask, (σ y).isLt, ↓reduceDIte] at hy ⊢
    simpa [Fin.eta] using hy

lemma diffuse_perm {n : Nat} (σ : Equiv.Perm (Fin n)) {P : Nat → Prop} (hD : Diffuse n P) :
    Diffuse n (fun m => m < 2 ^ n ∧ P (permMask n σ m)) where
  lt_pow _ hm := hm.1
  card_ge_two m hm := by
    have := hD.card_ge_two _ hm.2
    rwa [popcount_permMask] at this
  disj_union a b ha hb hdisj :=
    ⟨lt_two_pow_or ha.1 hb.1, by
      rw [permMask_or]
      exact hD.disj_union _ _ ha.2 hb.2 (by rw [← permMask_and, hdisj, permMask_zero])⟩
  sub_diff a b ha hb hsub hne :=
    ⟨lt_two_pow_xor hb.1 ha.1, by
      rw [permMask_xor]
      refine hD.sub_diff _ _ ha.2 hb.2 (by rw [← permMask_and, hsub]) ?_
      intro heq
      have := congrArg (permMask n σ.symm) heq
      rw [permMask_symm_cancel σ ha.1, permMask_symm_cancel σ hb.1] at this
      exact hne this⟩
  no_swap m i j hm hi hj hmi hmj hP := by
    have hPm := hP.2
    rw [permMask_xor, permMask_xor, permMask_one_shiftLeft σ hi, permMask_one_shiftLeft σ hj] at hPm
    have hmi' : (permMask n σ m).testBit (σ ⟨i, hi⟩).val = true := by
      rw [testBit_permMask, dif_pos (σ ⟨i, hi⟩).isLt, σ.symm_apply_apply]; exact hmi
    have hmj' : (permMask n σ m).testBit (σ ⟨j, hj⟩).val = false := by
      rw [testBit_permMask, dif_pos (σ ⟨j, hj⟩).isLt, σ.symm_apply_apply]; exact hmj
    exact hD.no_swap (permMask n σ m) (σ ⟨i, hi⟩).val (σ ⟨j, hj⟩).val hm.2
      (σ ⟨i, hi⟩).isLt (σ ⟨j, hj⟩).isLt hmi' hmj' hPm

lemma maxAtom_perm {n r : Nat} (σ : Equiv.Perm (Fin n)) {P : Nat → Prop}
    (hD : Diffuse n P) (hM : MaxAtom n r P) :
    MaxAtom n r (fun m => m < 2 ^ n ∧ P (permMask n σ m)) := by
  intro m hm hpc
  rw [← popcount_permMask n σ m] at hpc
  obtain ⟨a, ha0, ham, hand, hPa, hPxa⟩ := hM (permMask n σ m) hm.2 hpc
  have ha_lt : a < 2 ^ n := hD.lt_pow a hPa
  refine ⟨permMask n σ.symm a, ?_, ?_, ?_, ⟨permMask_lt n σ.symm a, ?_⟩,
          ⟨lt_two_pow_xor hm.1 (permMask_lt n σ.symm a), ?_⟩⟩
  · intro h0
    have := congrArg (permMask n σ) h0
    rw [permMask_zero] at this
    have hcan : permMask n σ (permMask n σ.symm a) = a := by
      simpa using permMask_symm_cancel σ.symm ha_lt
    rw [hcan] at this; exact ha0 this
  · intro heq
    have := congrArg (permMask n σ) heq
    have hcan : permMask n σ (permMask n σ.symm a) = a := by
      simpa using permMask_symm_cancel σ.symm ha_lt
    rw [hcan] at this; exact ham this
  · have := congrArg (permMask n σ.symm) hand
    rw [permMask_and, permMask_symm_cancel σ hm.1] at this; exact this
  · have hcan : permMask n σ (permMask n σ.symm a) = a := by
      simpa using permMask_symm_cancel σ.symm ha_lt
    rwa [hcan]
  · rw [permMask_xor]
    have hcan : permMask n σ (permMask n σ.symm a) = a := by
      simpa using permMask_symm_cancel σ.symm ha_lt
    rw [hcan]; exact hPxa

lemma listMask_map_perm {n : Nat} (σ : Equiv.Perm (Fin n)) :
    ∀ (l : List Nat), (∀ x ∈ l, x < n) →
      listMask (l.map (fun x => if hx : x < n then (σ ⟨x, hx⟩).val else 0)) =
        permMask n σ (listMask l) := by
  intro l
  induction l with
  | nil => intro _; simp [listMask, permMask_zero]
  | cons x xs ih =>
    intro hlt
    have hx : x < n := hlt x (by simp)
    simp only [List.map_cons, listMask, hx, ↓reduceDIte,
      ih (fun y hy => hlt y (by simp [hy])), permMask_or, permMask_one_shiftLeft σ hx]

lemma admissible_of_perm {n : Nat} (σ : Equiv.Perm (Fin n)) {P : Nat → Prop}
    (h : Admissible n (fun m => m < 2 ^ n ∧ P (permMask n σ m))) : Admissible n P := by
  obtain ⟨π, hlen, hnd, hlt, hblk⟩ := h
  let f : Nat → Nat := fun x => if hx : x < n then (σ ⟨x, hx⟩).val else 0
  refine ⟨π.map f, by simp [hlen], ?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on hnd]
    intro x hx y hy hxy
    have hxn : x < n := hlt x hx
    have hyn : y < n := hlt y hy
    simp only [f, hxn, hyn, ↓reduceDIte] at hxy
    exact congrArg Fin.val (σ.injective (Fin.ext hxy))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simp only [f, hlt y hy, ↓reduceDIte]; exact (σ ⟨y, hlt y hy⟩).isLt
  · intro i j hij hj hne hP
    apply hblk i j hij hj hne
    have hlt_sub : ∀ x ∈ (π.drop i).take (j - i), x < n := fun x hx =>
      hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hbm : blockMask (π.map f) i j = permMask n σ (blockMask π i j) := by
      simp only [blockMask, ← List.map_drop, ← List.map_take]
      exact listMask_map_perm σ _ hlt_sub
    rw [hbm] at hP
    exact ⟨listMask_lt_two_pow _ hlt_sub, hP⟩

/-! ### All-atoms-size-2 lemma (Alspach-Liversidge Lemma 4.1) -/

lemma admissible_of_all_atoms_two {n : Nat} {P : Nat → Prop}
    (hD : Diffuse n P) (hfull : ¬ P (full n))
    (hatom2 : ∀ m, P m → ∃ a, a &&& m = a ∧ P a ∧ popcount n a = 2) : Admissible n P := by
  classical
  let pair (x y : Fin n) : Prop := x ≠ y ∧ P ((1 <<< x.val) ||| (1 <<< y.val))
  have pair_symm : ∀ x y, pair x y → pair y x := fun x y ⟨hne, hP⟩ =>
    ⟨hne.symm, by rwa [Nat.or_comm]⟩
  have pair_uniq : ∀ x y z, pair x y → pair x z → y = z := by
    intro x y z ⟨hxy, hPxy⟩ ⟨hxz, hPxz⟩
    by_contra hyz
    have h1 : ((1 <<< x.val) ||| (1 <<< y.val)).testBit y.val = true := by
      rw [Nat.testBit_or, testBit_one_shiftLeft]; simp
    have h2 : ((1 <<< x.val) ||| (1 <<< y.val)).testBit z.val = false := by
      rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
      have h1' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
      have h2' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
      simp [h1', h2']
    have h3 : ((1 <<< x.val) ||| (1 <<< y.val)) ^^^ (1 <<< y.val) ^^^ (1 <<< z.val) =
        (1 <<< x.val) ||| (1 <<< z.val) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
        testBit_one_shiftLeft, testBit_one_shiftLeft, testBit_one_shiftLeft]
      have h1' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have h2' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
      have h3' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
      by_cases hkx : x.val = k
      · subst hkx; simp [h1'.symm, h2'.symm]
      · by_cases hky : y.val = k
        · subst hky; simp [hkx, h3'.symm]
        · by_cases hkz : z.val = k
          · subst hkz; simp [hkx, hky]
          · simp [hkx, hky, hkz]
    exact hD.no_swap _ y.val z.val hPxy y.isLt z.isLt h1 h2 (h3 ▸ hPxz)
  -- Every element of P is a union of pairs!
  have mem_has_mate : ∀ m, P m → ∀ x ∈ maskSet n m, ∃ y ∈ maskSet n m, pair x y := by
    intro m
    induction hk : popcount n m using Nat.strong_induction_on generalizing m with
    | h k ih =>
      intro hPm
      obtain ⟨a, hand, hPa, hca⟩ := hatom2 m hPm
      rw [← card_maskSet] at hca
      obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hca
      have ha_eq : a = (1 <<< u.val) ||| (1 <<< v.val) := by
        apply maskSet_injective (hD.lt_pow a hPa)
          (lt_two_pow_or (lt_two_pow_one_shiftLeft u.isLt) (lt_two_pow_one_shiftLeft v.isLt))
        rw [hset]; ext z
        simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or,
          testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        tauto
      have hpair_uv : pair u v := ⟨huv, ha_eq ▸ hPa⟩
      have hsub := maskSet_sub_of_and (n := n) hand
      intro x hx
      by_cases hxu : x = u
      · subst hxu; exact ⟨v, hsub (hset ▸ by simp), hpair_uv⟩
      · by_cases hxv : x = v
        · subst hxv; exact ⟨u, hsub (hset ▸ by simp), pair_symm u x hpair_uv⟩
        · have hne : a ≠ m := by
            intro heq; subst heq; rw [hset] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> contradiction
          have hPdiff := hD.sub_diff a m hPa hPm hand hne
          have hdiff_set : maskSet n (m ^^^ a) = maskSet n m \ maskSet n a :=
            maskSet_xor_of_and hand
          have hx_diff : x ∈ maskSet n (m ^^^ a) := by
            rw [hdiff_set, Finset.mem_sdiff, hset]
            exact ⟨hx, by simp [hxu, hxv]⟩
          have hcard_lt : popcount n (m ^^^ a) < k := by
            rw [← hk, ← card_maskSet, ← card_maskSet, hdiff_set, Finset.card_sdiff_of_subset hsub]
            have : (maskSet n a).card = 2 := by rw [hset]; exact Finset.card_pair huv
            have hle : (maskSet n a).card ≤ (maskSet n m).card := Finset.card_le_card hsub
            omega
          obtain ⟨y, hy, hpxy⟩ := ih (popcount n (m ^^^ a)) hcard_lt (m ^^^ a) rfl hPdiff x hx_diff
          rw [hdiff_set, Finset.mem_sdiff] at hy
          exact ⟨y, hy.1, hpxy⟩
  -- Partition Fin n into A (smaller of pair), B (larger of pair), C (unpaired)
  let A : Finset (Fin n) := Finset.univ.filter (fun x => ∃ y, pair x y ∧ x.val < y.val)
  let C : Finset (Fin n) := Finset.univ.filter (fun x => ¬ ∃ y, pair x y)
  let mate : Fin n → Fin n := fun x => if h : ∃ y, pair x y then Classical.choose h else x
  have mate_spec : ∀ x, (∃ y, pair x y) → pair x (mate x) := fun x h => by
    simp only [mate, dif_pos h]; exact Classical.choose_spec h
  have mate_eq : ∀ x y, pair x y → mate x = y := fun x y h =>
    pair_uniq x (mate x) y (mate_spec x ⟨y, h⟩) h
  let A_list := A.toList
  let C_list := C.toList
  let B_list := A_list.map mate
  let π_fin : List (Fin n) := A_list ++ C_list ++ B_list
  have hmem_all : ∀ x : Fin n, x ∈ π_fin := by
    intro x
    simp only [π_fin, List.mem_append, A_list, C_list, B_list, Finset.mem_toList, List.mem_map]
    by_cases hex : ∃ y, pair x y
    · obtain ⟨y, hxy⟩ := hex
      have hne : x.val ≠ y.val := fun h => hxy.1 (Fin.ext h)
      by_cases hlt : x.val < y.val
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hxy, hlt⟩⟩))
      · refine Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, pair_symm x y hxy, by omega⟩⟩,
          mate_eq y x (pair_symm x y hxy)⟩
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
  have hdisj_AC : ∀ x ∈ A_list, x ∉ C_list := by
    intro x hx hc
    simp only [A_list, C_list, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      A, C] at hx hc
    obtain ⟨y, hy, _⟩ := hx; exact hc ⟨y, hy⟩
  have hdisj_AB : ∀ x ∈ A_list, x ∉ B_list := by
    intro x hx hb
    simp only [A_list, B_list, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, A] at hx hb
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hb
    obtain ⟨w, hw, hzw⟩ := hz
    have hmw : mate z = w := mate_eq z w hw
    rw [hmw] at hxy hy
    have hzy : z = y := pair_uniq w z y (pair_symm z w hw) hy
    subst hzy; omega
  have hdisj_CB : ∀ x ∈ C_list, x ∉ B_list := by
    intro x hx hb
    simp only [C_list, B_list, A_list, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_map, C, A] at hx hb
    obtain ⟨z, ⟨w, hw, _⟩, rfl⟩ := hb
    exact hx ⟨z, pair_symm z (mate z) (mate_spec z ⟨w, hw⟩)⟩
  have hnd_B : B_list.Nodup := by
    rw [List.nodup_map_iff_inj_on A.nodup_toList]
    intro x hx y hy hxy
    simp only [A_list, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, A] at hx hy
    obtain ⟨wx, hwx, _⟩ := hx
    obtain ⟨wy, hwy, _⟩ := hy
    have h1 := mate_spec x ⟨wx, hwx⟩
    have h2 := mate_spec y ⟨wy, hwy⟩
    rw [hxy] at h1
    exact pair_uniq (mate y) x y (pair_symm x (mate y) h1) (pair_symm y (mate y) h2)
  have hnd_fin : π_fin.Nodup := by
    simp only [π_fin, List.nodup_append]
    refine ⟨⟨A.nodup_toList, C.nodup_toList, fun x hx y hy heq => hdisj_AC x hx (heq ▸ hy)⟩,
      hnd_B, fun x hx y hy heq => ?_⟩
    subst heq
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hdisj_AB x hx hy
    · exact hdisj_CB x hx hy
  have hlen_fin : π_fin.length = n := by
    have hfinset : π_fin.toFinset = Finset.univ := by
      ext x; simp [hmem_all x]
    have := congrArg Finset.card hfinset
    rw [List.toFinset_card_of_nodup hnd_fin, Finset.card_univ, Fintype.card_fin] at this
    exact this
  let π : List Nat := π_fin.map Fin.val
  have hlen : π.length = n := by simp [π, hlen_fin]
  have hnd : π.Nodup := hnd_fin.map Fin.val_injective
  have hlt : ∀ x ∈ π, x < n := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.isLt
  refine ⟨π, hlen, hnd, hlt, ?_⟩
  intro i j hij hj hne hP
  have hnonempty : (maskSet n (blockMask π i j)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := hD.card_ge_two _ hP
    rw [← card_maskSet, hemp, Finset.card_empty] at this; omega
  obtain ⟨x0, hx0⟩ := hnonempty
  obtain ⟨y0, hy0, hpx0y0⟩ := mem_has_mate _ hP x0 hx0
  have hmem_slice : ∀ z : Fin n, z ∈ maskSet n (blockMask π i j) ↔
      ∃ idx, i ≤ idx ∧ idx < j ∧ π_fin[idx]? = some z := by
    intro z
    simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, blockMask, testBit_listMask,
      π, ← List.map_drop, ← List.map_take, List.mem_map]
    constructor
    · rintro ⟨w, hw, hval⟩
      have : w = z := Fin.ext hval; subst this
      obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hw
      simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop] at ht hget
      refine ⟨i + t, by omega, by omega, ?_⟩
      rw [List.getElem?_eq_getElem (by omega), hget]
    · rintro ⟨idx, hi, hj', hget⟩
      refine ⟨z, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨idx - i, by simp [hlen_fin]; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]
      have hidx_eq : i + (idx - i) = idx := by omega
      simp only [hidx_eq]
      rw [List.getElem?_eq_getElem (by omega)] at hget
      exact Option.some.inj hget
  -- One of x0, y0 is in A_list (index < A_list.length) and its mate is in B_list (index >= A_list.length + C_list.length)
  have hAB : ∃ t < A_list.length,
      (i ≤ t ∧ t < j) ∧ (i ≤ A_list.length + C_list.length + t ∧ A_list.length + C_list.length + t < j) := by
    have hlt_or : x0.val < y0.val ∨ y0.val < x0.val := by
      have : x0.val ≠ y0.val := fun h => hpx0y0.1 (Fin.ext h); omega
    have pick : ∀ u v, pair u v → u.val < v.val →
        u ∈ maskSet n (blockMask π i j) → v ∈ maskSet n (blockMask π i j) →
        ∃ t < A_list.length,
          (i ≤ t ∧ t < j) ∧ (i ≤ A_list.length + C_list.length + t ∧ A_list.length + C_list.length + t < j) := by
      intro u v huv hltuv hu hv
      have huA : u ∈ A_list := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, huv, hltuv⟩⟩)
      obtain ⟨t, ht, hgt⟩ := List.mem_iff_getElem.mp huA
      have hv_eq : mate u = v := mate_eq u v huv
      obtain ⟨iu, hiu1, hiu2, hgu⟩ := (hmem_slice u).mp hu
      obtain ⟨iv, hiv1, hiv2, hgv⟩ := (hmem_slice v).mp hv
      have hgu_t : π_fin[t]? = some u := by
        simp only [π_fin, List.append_assoc]
        rw [List.getElem?_append_left ht, List.getElem?_eq_getElem ht, hgt]
      have hgv_t : π_fin[A_list.length + C_list.length + t]? = some v := by
        simp only [π_fin]
        rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem (by simp [B_list, ht])]
        simp [B_list, hgt, hv_eq]
      have hlen_pi : π_fin.length = A_list.length + C_list.length + A_list.length := by
        simp [π_fin, B_list]; omega
      have hiu_eq : iu = t := by
        rw [List.getElem?_eq_getElem (by omega)] at hgu
        rw [List.getElem?_eq_getElem (by omega)] at hgu_t
        exact (List.Nodup.getElem_inj_iff hnd_fin).mp (Option.some.inj (hgu.trans hgu_t.symm))
      have hiv_eq : iv = A_list.length + C_list.length + t := by
        rw [List.getElem?_eq_getElem (by omega)] at hgv
        rw [List.getElem?_eq_getElem (by omega)] at hgv_t
        exact (List.Nodup.getElem_inj_iff hnd_fin).mp (Option.some.inj (hgv.trans hgv_t.symm))
      exact ⟨t, ht, ⟨hiu_eq ▸ hiu1, hiu_eq ▸ hiu2⟩, ⟨hiv_eq ▸ hiv1, hiv_eq ▸ hiv2⟩⟩
    rcases hlt_or with h | h
    · exact pick x0 y0 hpx0y0 h hx0 hy0
    · exact pick y0 x0 (pair_symm x0 y0 hpx0y0) h hy0 hx0
  obtain ⟨t, ht, ⟨hi_t, ht_j⟩, ⟨hi_bt, hbt_j⟩⟩ := hAB
  -- C_list must be empty!
  have hC_empty : C_list.length = 0 := by
    by_contra hCpos
    have hidx_C : A_list.length < A_list.length + C_list.length := by omega
    let c0 : Fin n := C_list[0]'(by omega)
    have hc0_in : c0 ∈ maskSet n (blockMask π i j) := by
      rw [hmem_slice]
      refine ⟨A_list.length, by omega, by omega, ?_⟩
      simp only [π_fin]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_eq_getElem (by omega)]
    obtain ⟨w, _, hpc0w⟩ := mem_has_mate _ hP c0 hc0_in
    have hc0_mem : c0 ∈ C_list := List.getElem_mem (by omega)
    have hc0_C := (Finset.mem_filter.mp (Finset.mem_toList.mp hc0_mem)).2
    exact hc0_C ⟨w, hpc0w⟩
  -- Now π_fin = A_list ++ B_list, n = 2 * A_list.length
  have hn_eq : n = A_list.length + A_list.length := by
    have := hlen_fin; simp only [π_fin, List.length_append, hC_empty, B_list, List.length_map] at this
    omega
  -- Show i = 0 (since index A_list.length is in [i, j), so B_list[0] = mate A_list[0] is in block, so A_list[0] is in block!)
  have hi0 : i = 0 := by
    let a0 : Fin n := A_list[0]'(by omega)
    have hb0_in : mate a0 ∈ maskSet n (blockMask π i j) := by
      rw [hmem_slice]
      refine ⟨A_list.length, by omega, by omega, ?_⟩
      simp only [π_fin]
      rw [List.getElem?_append_right (by simp [hC_empty]), List.length_append, hC_empty,
        Nat.add_zero, Nat.sub_self, List.getElem?_eq_getElem (by simp [B_list]; omega)]
      simp [B_list, a0]
    obtain ⟨w, hw_in, hpmw⟩ := mem_has_mate _ hP (mate a0) hb0_in
    have ha0_mem : a0 ∈ A_list := List.getElem_mem (l := A_list) (by omega)
    have ha0_A := (Finset.mem_filter.mp (Finset.mem_toList.mp ha0_mem)).2
    obtain ⟨y, hy, _⟩ := ha0_A
    have hpm_a0 : pair (mate a0) a0 := pair_symm a0 (mate a0) (mate_spec a0 ⟨y, hy⟩)
    have hwa0 : w = a0 := pair_uniq (mate a0) w a0 hpmw hpm_a0
    subst hwa0
    obtain ⟨ia, hia1, _, hga⟩ := (hmem_slice a0).mp hw_in
    have hg0 : π_fin[0]? = some a0 := by
      simp only [π_fin, List.append_assoc]
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hga
    rw [List.getElem?_eq_getElem (by omega)] at hg0
    have : ia = 0 := (List.Nodup.getElem_inj_iff hnd_fin).mp (Option.some.inj (hga.trans hg0.symm))
    omega
  -- Show j = n (since index A_list.length - 1 is in [i, j), so A_list[k-1] is in block, so B_list[k-1] is in block!)
  have hj_n : j = n := by
    let ak : Fin n := A_list[A_list.length - 1]'(by omega)
    have hak_in : ak ∈ maskSet n (blockMask π i j) := by
      rw [hmem_slice]
      refine ⟨A_list.length - 1, by omega, by omega, ?_⟩
      simp only [π_fin, List.append_assoc]
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    obtain ⟨w, hw_in, hpakw⟩ := mem_has_mate _ hP ak hak_in
    have hak_A := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem (l := A_list) (by omega)))).2
    obtain ⟨y, hy, _⟩ := hak_A
    have hwm : w = mate ak := (mate_eq ak w hpakw).symm
    subst hwm
    obtain ⟨ib, _, hib2, hgb⟩ := (hmem_slice (mate ak)).mp hw_in
    have hgk : π_fin[n - 1]? = some (mate ak) := by
      simp only [π_fin]
      rw [List.getElem?_append_right (by simp [hC_empty]; omega), List.length_append, hC_empty,
        Nat.add_zero, List.getElem?_eq_getElem (by simp [B_list]; omega)]
      simp only [B_list, List.getElem_map, Option.some.injEq]
      congr 2; omega
    rw [List.getElem?_eq_getElem (by omega)] at hgb
    rw [List.getElem?_eq_getElem (by omega)] at hgk
    have : ib = n - 1 := (List.Nodup.getElem_inj_iff hnd_fin).mp (Option.some.inj (hgb.trans hgk.symm))
    omega
  exact hne hi0 hj_n

/-! ### Step theorem: from certificates for `r ∈ [3, n-1]` to `Admissible n P` -/

lemma diffuse_admissible_step {n : Nat} (hn : 4 ≤ n)
    (hih : ∀ Q : Nat → Prop, Diffuse (n - 1) Q → Admissible (n - 1) Q)
    (hcerts : ∀ r, 3 ≤ r → r < n → ∃ c, runCert n r c = true) :
    ∀ P : Nat → Prop, Diffuse n P → Admissible n P := by
  classical
  intro P hD
  by_cases hfull : P (full n)
  · exact admissible_of_full_mem (by omega) hD hfull hih
  -- Define atoms of P: minimal elements of P under submask order
  let isAtom (m : Nat) : Prop := P m ∧ ∀ a, a ≠ 0 → a ≠ m → a &&& m = a → ¬ P a
  have exists_atom_sub : ∀ m, P m → ∃ a, a &&& m = a ∧ isAtom a := by
    intro m
    induction hk : popcount n m using Nat.strong_induction_on generalizing m with
    | h k ih =>
      intro hPm
      by_cases hmin : ∀ a, a ≠ 0 → a ≠ m → a &&& m = a → ¬ P a
      · exact ⟨m, by apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_and]; exact Bool.and_self _,
          ⟨hPm, hmin⟩⟩
      · push Not at hmin
        obtain ⟨a, ha0, ham, hand, hPa⟩ := hmin
        have hlt_pc : popcount n a < k := by
          rw [← hk, ← card_maskSet, ← card_maskSet]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨maskSet_sub_of_and hand, ?_⟩
          intro heq
          exact ham (maskSet_injective (hD.lt_pow a hPa) (hD.lt_pow m hPm) heq)
        obtain ⟨b, hba, hbatom⟩ := ih (popcount n a) hlt_pc a rfl hPa
        refine ⟨b, ?_, hbatom⟩
        apply Nat.eq_of_testBit_eq; intro t
        have h1 := congrArg (fun x => x.testBit t) hba
        have h2 := congrArg (fun x => x.testBit t) hand
        rw [Nat.testBit_and] at h1 h2 ⊢
        cases hb' : b.testBit t <;> cases ha' : a.testBit t <;> cases hm' : m.testBit t <;>
          simp_all
  by_cases hbig : ∃ m, isAtom m ∧ 3 ≤ popcount n m
  · -- Pick a largest atom A0 of size r ∈ [3, n-1]
    let atoms : Finset Nat := (Finset.range (2 ^ n)).filter (fun m => isAtom m ∧ 3 ≤ popcount n m)
    have hatoms_ne : atoms.Nonempty := by
      obtain ⟨m, hm, h3⟩ := hbig
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.lt_pow m hm.1), hm, h3⟩⟩
    obtain ⟨m0, hm0_mem, hm0_max⟩ := Finset.exists_max_image atoms (popcount n) hatoms_ne
    obtain ⟨_, hm0_atom, hr3⟩ := Finset.mem_filter.mp hm0_mem
    let r := popcount n m0
    have hr_lt : r < n := by
      have hle : r ≤ n := by
        dsimp [r]; rw [← card_maskSet]; exact (Finset.card_le_univ _).trans (by simp)
      by_contra! hge
      have hreq : r = n := by omega
      have heq_full : m0 = full n := by
        apply maskSet_injective (hD.lt_pow m0 hm0_atom.1) (full_lt_two_pow n)
        rw [maskSet_full]; apply Finset.eq_univ_of_card
        rw [card_maskSet, Fintype.card_fin]; exact hreq
      exact hfull (heq_full ▸ hm0_atom.1)
    -- Construct a permutation σ mapping {0..r-1} to maskSet n m0!
    let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < r)
    have hcard_S0 : S0.card = (maskSet n m0).card := by
      rw [card_maskSet]
      have : S0.card = (Finset.range r).card := by
        apply Finset.card_nbij (fun i : Fin n => i.val)
        · intro i hi; simp [S0] at hi; exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
        · intro a _ b _ h; exact Fin.ext h
        · intro x hx
          have hxr : x < r := Finset.mem_range.mp (Finset.mem_coe.mp hx)
          exact ⟨⟨x, by omega⟩, by simp [S0, hxr], rfl⟩
      rw [this, Finset.card_range]
    have hcard_compl : S0ᶜ.card = (maskSet n m0)ᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hcard_S0]
    let e1 : {i : Fin n // i ∈ S0} ≃ {i : Fin n // i ∈ maskSet n m0} :=
      Fintype.equivOfCardEq (by simp [hcard_S0])
    let e2 : {i : Fin n // i ∈ S0ᶜ} ≃ {i : Fin n // i ∈ (maskSet n m0)ᶜ} :=
      Fintype.equivOfCardEq (by simp [hcard_S0])
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => if h : i ∈ S0 then (e1 ⟨i, h⟩).val else (e2 ⟨i, Finset.mem_compl.mpr h⟩).val
        invFun := fun j => if h : j ∈ maskSet n m0 then (e1.symm ⟨j, h⟩).val else (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).val
        left_inv := fun i => by
          by_cases h : i ∈ S0
          · have h1 : (e1 ⟨i, h⟩).val ∈ maskSet n m0 := (e1 ⟨i, h⟩).property
            simp only [h, h1, ↓reduceDIte]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, h⟩)
          · have hnot : (e2 ⟨i, Finset.mem_compl.mpr h⟩).val ∉ maskSet n m0 :=
              Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h⟩).property
            simp only [h, hnot, ↓reduceDIte]
            exact congrArg Subtype.val (e2.symm_apply_apply ⟨i, Finset.mem_compl.mpr h⟩)
        right_inv := fun j => by
          by_cases h : j ∈ maskSet n m0
          · have h1 : (e1.symm ⟨j, h⟩).val ∈ S0 := (e1.symm ⟨j, h⟩).property
            simp only [h, h1, ↓reduceDIte]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨j, h⟩)
          · have hnot : (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).val ∉ S0 :=
              Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).property
            simp only [h, hnot, ↓reduceDIte]
            exact congrArg Subtype.val (e2.apply_symm_apply ⟨j, Finset.mem_compl.mpr h⟩) }
    have hσ_m0 : permMask n σ ((1 <<< r) - 1) = m0 := by
      apply maskSet_injective (permMask_lt n σ _) (hD.lt_pow m0 hm0_atom.1)
      ext j
      simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, testBit_permMask,
        j.isLt, ↓reduceDIte, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq]
      by_cases hj : j ∈ maskSet n m0
      · have hj' : m0.testBit j.val = true := (Finset.mem_filter.mp hj).2
        have hsym : σ.symm j ∈ S0 := by
          change (if h : j ∈ maskSet n m0 then (e1.symm ⟨j, h⟩).val else _) ∈ S0
          simp only [hj, ↓reduceDIte]
          exact (e1.symm ⟨j, hj⟩).property
        have hlt_r : (σ.symm j).val < r := (Finset.mem_filter.mp hsym).2
        simp [hj', Fin.eta, hlt_r]
      · have hj' : m0.testBit j.val = false := by
          cases hc : m0.testBit j.val with
          | false => rfl
          | true =>
            have hmem : j ∈ maskSet n m0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩
            exact absurd hmem hj
        have hsym : σ.symm j ∉ S0 := by
          change (if h : j ∈ maskSet n m0 then (e1.symm ⟨j, h⟩).val else _) ∉ S0
          simp only [hj, ↓reduceDIte]
          exact Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).property
        have hge : ¬ (σ.symm j).val < r := fun h => hsym (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hj', Fin.eta, hge]
    have hM : MaxAtom n r P := by
      intro m hPm hpc
      have hnot_atom : ¬ isAtom m := by
        intro hat
        have hmem : m ∈ atoms :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.lt_pow m hPm), hat, by omega⟩
        have := hm0_max m hmem
        omega
      unfold isAtom at hnot_atom
      push Not at hnot_atom
      obtain ⟨a, ha0, ham, hand, hPa⟩ := hnot_atom hPm
      exact ⟨a, ha0, ham, hand, hPa, hD.sub_diff a m hPa hPm hand ham⟩
    obtain ⟨c, hchk⟩ := hcerts r hr3 hr_lt
    apply admissible_of_perm σ
    refine runCert_sound (by omega) hr_lt c hchk hih (diffuse_perm σ hD)
      (fun h => hfull (permMask_full n σ ▸ h.2))
      (maxAtom_perm σ hD hM)
      ⟨?_, hσ_m0.symm ▸ hm0_atom.1⟩ ?_
    · rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos r) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))
    · intro s hs0 hslt ⟨hs_lt, hPs⟩
      have hsand : s &&& ((1 <<< r) - 1) = s := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        by_cases hk : k < r
        · simp [hk]
        · have hs_lt2 : s < 2 ^ r := by rw [Nat.shiftLeft_eq, one_mul] at hslt; omega
          rw [(lt_two_pow_iff r s).mp hs_lt2 k (by omega)]; simp
      have hpa_ne0 : permMask n σ s ≠ 0 := by
        intro h0
        have := congrArg (permMask n σ.symm) h0
        rw [permMask_symm_cancel σ hs_lt, permMask_zero] at this
        omega
      have hpa_nem0 : permMask n σ s ≠ m0 := by
        intro heq
        rw [← hσ_m0] at heq
        have := congrArg (permMask n σ.symm) heq
        have hr_lt2 : (1 <<< r) - 1 < 2 ^ n := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos r) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega))
        rw [permMask_symm_cancel σ hs_lt, permMask_symm_cancel σ hr_lt2] at this
        omega
      have hpa_and : permMask n σ s &&& m0 = permMask n σ s := by
        rw [← hσ_m0, ← permMask_and, hsand]
      exact hm0_atom.2 (permMask n σ s) hpa_ne0 hpa_nem0 hpa_and hPs
  · push Not at hbig
    apply admissible_of_all_atoms_two hD hfull
    intro m hPm
    obtain ⟨a, hand, hatom⟩ := exists_atom_sub m hPm
    have h2 : 2 ≤ popcount n a := hD.card_ge_two a hatom.1
    have hlt3 : popcount n a < 3 := hbig a hatom
    exact ⟨a, hand, hatom.1, by omega⟩

/-! ### Bridge from `(G, S)` to `Diffuse` and `Admissible` -/

def P_of {G : Type} [AddCommGroup G] {n : Nat} (f : Fin n ↪ G) (m : Nat) : Prop :=
  m < 2 ^ n ∧ m ≠ 0 ∧ (maskSet n m).sum f = 0

lemma diffuse_P_of {G : Type} [AddCommGroup G] {n : Nat} (f : Fin n ↪ G)
    (h0 : ∀ i : Fin n, f i ≠ 0) : Diffuse n (P_of f) where
  lt_pow _ hm := hm.1
  card_ge_two m hm := by
    by_contra! hlt
    have hne0 : (maskSet n m).card ≠ 0 := by
      rw [card_maskSet]; intro h; exact hm.2.1 ((popcount_eq_zero_iff hm.1).mp h)
    have h1 : (maskSet n m).card = 1 := by rw [card_maskSet] at hne0 ⊢; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hsum := hm.2.2
    rw [hi, Finset.sum_singleton] at hsum
    exact h0 i hsum
  disj_union a b ha hb hdisj := by
    refine ⟨lt_two_pow_or ha.1 hb.1, ?_, ?_⟩
    · intro h0'; have : a = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have := congrArg (fun x => x.testBit k) h0'
        rw [Nat.testBit_or, Nat.zero_testBit] at this
        rw [Nat.zero_testBit]
        cases ha' : a.testBit k <;> simp_all
      exact ha.2.1 this
    · rw [maskSet_or, Finset.sum_union (disjoint_maskSet_of_and hdisj), ha.2.2, hb.2.2, add_zero]
  sub_diff a b ha hb hsub hne := by
    refine ⟨lt_two_pow_xor hb.1 ha.1, ?_, ?_⟩
    · intro h0'
      apply hne; apply Nat.eq_of_testBit_eq; intro k
      have := congrArg (fun x => x.testBit k) h0'
      rw [Nat.testBit_xor, Nat.zero_testBit] at this
      cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
    · rw [maskSet_xor_of_and hsub]
      have hsum := Finset.sum_sdiff (maskSet_sub_of_and hsub) (f := f)
      rw [ha.2.2, hb.2.2, add_zero] at hsum
      exact hsum
  no_swap m i j hm hi hj hmi hmj hP := by
    have hij : i ≠ j := by intro heq; subst heq; rw [hmi] at hmj; cases hmj
    have hset : maskSet n (m ^^^ (1 <<< i) ^^^ (1 <<< j)) =
        insert ⟨j, hj⟩ ((maskSet n m).erase ⟨i, hi⟩) := by
      ext ⟨k, hk⟩
      simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor,
        testBit_one_shiftLeft, Finset.mem_insert, Finset.mem_erase, Fin.mk.injEq]
      by_cases hkj : k = j
      · subst hkj; simp [hij, hij.symm, hmj]
      · by_cases hki : k = i
        · subst hki; simp [hkj, hij, hij.symm, hmi]
        · have h1 : i ≠ k := Ne.symm hki
          have h2 : j ≠ k := Ne.symm hkj
          simp [hkj, hki, h1, h2]
    have hmem_i : (⟨i, hi⟩ : Fin n) ∈ maskSet n m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩
    have hnotmem_j : (⟨j, hj⟩ : Fin n) ∉ (maskSet n m).erase ⟨i, hi⟩ := by
      simp only [Finset.mem_erase, maskSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _; rw [hmj]; decide
    have hsum1 := hP.2.2
    rw [hset, Finset.sum_insert hnotmem_j] at hsum1
    have hsum2 : f ⟨i, hi⟩ + ∑ x ∈ (maskSet n m).erase ⟨i, hi⟩, f x = 0 := by
      rw [Finset.add_sum_erase _ _ hmem_i]; exact hm.2.2
    have hfeq : f ⟨j, hj⟩ = f ⟨i, hi⟩ := by
      have : f ⟨j, hj⟩ + ∑ x ∈ (maskSet n m).erase ⟨i, hi⟩, f x =
          f ⟨i, hi⟩ + ∑ x ∈ (maskSet n m).erase ⟨i, hi⟩, f x := hsum1.trans hsum2.symm
      exact add_right_cancel this
    exact hij (congrArg Fin.val (f.injective hfeq)).symm

lemma sequenceable_of_admissible {G : Type} [AddCommGroup G] {S : Finset G} {n : Nat}
    (f : Fin n ↪ G) (hfS : ∀ x, x ∈ S ↔ ∃ i : Fin n, f i = x)
    (hadm : Admissible n (P_of f)) : Sequenceable S := by
  obtain ⟨π, hlen, hnd, hlt, hblk⟩ := hadm
  let l : List G := π.pmap (fun x hx => f ⟨x, hx⟩) hlt
  have hl_len : l.length = n := by simp [l, hlen]
  have hl_nd : l.Nodup := hnd.pmap (fun a _ b _ h => congrArg Fin.val (f.injective h))
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := by
    intro x
    rw [hfS]
    simp only [l, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hlt a ha⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      have hcard : π.toFinset = (List.range n).toFinset :=
        Finset.eq_of_subset_of_card_le
          (fun y hy => List.mem_toFinset.mpr (List.mem_range.mpr (hlt y (List.mem_toFinset.mp hy))))
          (by rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
                  hlen, List.length_range])
      have hamem : a ∈ π :=
        List.mem_toFinset.mp (hcard ▸ List.mem_toFinset.mpr (List.mem_range.mpr ha))
      exact ⟨a, hamem, rfl⟩
  refine ⟨l, hl_nd, hl_mem, ?_⟩
  intro i j hij hj hsum
  have htake : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    have : l.take j = (l.take j).take i ++ (l.take j).drop i := (List.take_append_drop i _).symm
    rw [this, List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  rw [htake, List.sum_append] at hsum
  have hslice_zero : ((l.drop i).take (j - i)).sum = 0 := by
    have := eq_sub_of_add_eq' hsum.symm
    simpa using this
  have hslice_eq : ((l.drop i).take (j - i)).sum = (maskSet n (blockMask π i j)).sum f := by
    let sub : List Nat := (π.drop i).take (j - i)
    have hsub_nd : sub.Nodup := (hnd.drop).take
    have hsub_lt : ∀ x ∈ sub, x < n := fun x hx =>
      hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hpmap : (l.drop i).take (j - i) = (sub.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hsub_lt).map f := by
      apply List.ext_getElem
      · simp [l, sub, hlen]
      · intro k hk1 hk2
        simp only [l, sub, List.getElem_take, List.getElem_drop, List.getElem_pmap, List.getElem_map]
    rw [hpmap]
    have hfinset : maskSet n (blockMask π i j) =
        (sub.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hsub_lt).toFinset := by
      ext ⟨k, hk⟩
      simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, blockMask,
        testBit_listMask, List.mem_toFinset, List.mem_pmap]
      constructor
      · intro hmem; exact ⟨k, hmem, rfl⟩
      · rintro ⟨a, ha, hmk⟩; cases hmk; exact ha
    rw [hfinset, List.sum_toFinset _ (hsub_nd.pmap (fun a _ b _ h => congrArg Fin.val h))]
  have hP : P_of f (blockMask π i j) := by
    refine ⟨listMask_lt_two_pow _ (fun x hx => hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))),
            ?_, hslice_eq.symm.trans hslice_zero⟩
    intro h0
    have hpc := congrArg (popcount n) h0
    rw [popcount_zero, blockMask,
        popcount_listMask _ (hnd.drop).take
          (fun x hx => hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))),
        List.length_take, List.length_drop, hlen] at hpc
    omega
  by_contra hnot
  have hne : i = 0 → j ≠ n := by
    intro hi0 hjn; exact hnot ⟨hi0, by rw [hl_len]; exact hjn⟩
  exact hblk i j hij (by omega) hne hP


/-! ## Part 9: Verified certificates for n = 4..9 -/

open Cert

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_4_3 : Cert := (O 10 [1,2] (I 3) (P 5))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_5_3 : Cert := (O 9 [1,2,31] (Ms [30] (P 12)) (Ms [30] (O 18 [11] (P 18) (U 18 9 (P 20)))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_5_4 : Cert := (O 22 [1,2,3] (O 20 [1,2,3] (I 4) (P 5)) (O 24 [3] (P 3) (P 19)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_6_3 : Cert := (O 9 [1,2,31,32] (Ms [27,29,30,43,45,46,51,53,54,57,58,60,59,61,62] (O 52 [1,2,31,32] (O 31 [31,32] (P 50) (D 7 31 (I 5))) (Ms [55] (P 76)))) (Ms [30,46,51,53,58,60,31,47] (O 18 [11,41] (Ms [27,29,43,45,62] (O 44 [11,41] (P 12) (Ms [61] (P 39)))) (U 18 9 (B 62 (P 102) (D 18 62 (P 139)))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_6_4 : Cert := (O 19 [1,2,3,41] (Ms [55,59,61,62] (O 17 [1,2,3,41] (P 72) (P 200))) (O 40 [21] (Ms [55,59] (O 42 [1,21] (O 33 [1] (Ms [62] (P 104)) (P 344)) (B 61 (P 224) (B 24 (P 4) (D 24 61 (P 110)))))) (U 40 19 (B 28 (P 32) (O 54 [1] (P 40) (P 84))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_6_5 : Cert := (O 44 [1,2,3,4] (O 46 [1,2,3,4] (O 40 [1,2,3,4] (I 5) (P 5)) (O 40 [11,12] (P 13) (d 40 46))) (O 54 [1,4,21] (O 48 [1,4] (P 3) (P 28)) (O 48 [13] (P 9) (d 48 54))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_7_3 : Cert := (O 9 [1,2,31,32,33] (Ms [27,29,30,43,45,46,51,53,54,57,58,60,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,59,61,62,91,93,94,107,109,110,115,117,118] (O 25 [1,2,31,32,33] (Ms [121,122,124,123,125,126] (O 48 [31,32,33] (P 291) (U 48 7 (P 30)))) (Ms [31,63,95] (O 84 [11,31,51] (Ms [126] (P 488)) (Ms [125] (P 1026)))))) (Ms [30,46,51,53,58,60,78,83,85,90,92,99,101,106,108,113,31,47,79] (O 34 [11,41,42] (Ms [27,29,43,45,54,75,77,86,102,114,116,62,94,110,115,117] (O 63 [41,42] (O 100 [11,41,42] (Ms [59,61,91,93,107,109,126] (O 26 [11,41,42] (P 368) (P 532))) (U 100 9 (B 126 (P 360) (D 100 126 (P 768))))) (d 9 63))) (U 34 9 (Ms [86,116,55,103] (B 122 (O 63 [42] (O 104 [42] (B 123 (O 26 [42] (P 1488) (P 1537)) (D 9 123 (D 34 123 (D 43 123 (U 80 7 (O 26 [42] (P 169) (D 26 123 (Ms [62] (P 600))))))))) (u 104 7)) (D 7 63 (D 34 63 (D 43 63 (Ms [124] (B 100 (Ms [109] (P 213)) (U 100 9 (P 455)))))))) (D 34 122 (U 88 7 (d 9 95)))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_7_4 : Cert := (O 19 [1,2,3,41,42] (Ms [55,59,61,62,87,91,93,94,103,107,109,110] (O 17 [1,2,3,41,42] (Ms [115,117,118,121,122,124,119,123,125,126] (O 108 [1,2,3,41,42] (O 63 [41,42] (P 2892) (D 15 63 (P 602))) (B 96 (Ms [111] (O 63 [51] (P 384) (D 15 63 (P 385)))) (d 96 108)))) (Ms [63,95] (O 72 [11,12,51] (Ms [118,122,124,126] (O 92 [11,12,51] (O 88 [11,12,51] (P 72) (P 78)) (P 504))) (U 72 17 (Ms [111] (O 125 [11] (P 1104) (D 17 125 (D 72 125 (D 89 125 (P 480))))))))))) (O 41 [1,21,51] (Ms [103,107] (O 33 [1,51] (Ms [61,62,93,94,109,110] (O 72 [21,51] (Ms [55,59,87,91] (O 63 [51] (O 76 [51] (B 111 (P 2952) (D 15 111 (U 96 19 (O 58 [1,21,51] (P 156) (P 162))))) (u 76 19)) (D 15 63 (D 19 63 (Ms [115,117,118,121,122,124] (O 106 [1,21] (P 385) (P 22))))))) (U 72 19 (Ms [111] (O 106 [1] (P 1519) (d 72 106)))))) (Ms [55,59,62,93,115,111] (O 123 [21] (O 68 [21] (Ms [87,91] (O 58 [21] (P 2047) (P 2767))) (U 68 19 (U 68 33 (P 1722)))) (D 19 123 (D 33 123 (Ms [109,110] (P 1234)))))))) (Ms [59] (B 63 (B 123 (B 96 (Ms [115] (B 121 (B 24 (B 113 (P 1590) (B 125 (B 61 (P 846) (D 41 61 (B 100 (P 753) (U 100 19 (d 20 119))))) (d 113 125))) (Ms [61] (B 34 (B 113 (P 1716) (B 125 (B 55 (P 848) (D 19 55 (U 36 24 (B 126 (P 359) (D 36 126 (D 60 126 (U 66 41 (P 1174)))))))) (d 24 125))) (U 34 24 (B 124 (B 126 (P 113) (D 24 126 (D 34 126 (D 58 126 (U 68 19 (U 68 41 (P 889))))))) (D 24 124 (U 100 19 (D 34 119 (P 130))))))))) (D 41 121 (U 80 15 (D 19 95 (Ms [62] (B 60 (P 6) (P 33)))))))) (U 96 15 (U 96 19 (D 41 111 (Ms [62] (B 58 (P 156) (P 276))))))) (d 19 123)) (d 19 63)))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_7_5 : Cert := (O 35 [1,2,3,4,51] (O 39 [1,2,3,4,51] (Ms [111,119,123,125,126] (O 33 [1,2,3,4,51] (P 480) (P 1232))) (O 33 [1,2] (O 80 [31] (Ms [111,119] (O 92 [1,2] (O 126 [1,2] (P 486) (P 1206)) (O 126 [1] (P 510) (d 92 126)))) (U 80 39 (O 92 [1,2] (P 492) (d 80 92)))) (d 33 39))) (O 90 [1,21,22] (O 80 [21,22] (O 73 [1,21,22] (O 76 [21,22] (O 123 [21,22] (P 2090) (d 35 123)) (U 76 35 (P 2114))) (O 123 [22] (P 2096) (d 35 123))) (U 80 35 (O 106 [1,21] (O 74 [1,21] (P 1498) (P 1618)) (P 1858)))) (B 68 (O 84 [31] (O 40 [31] (B 126 (P 530) (D 90 126 (O 72 [31] (P 2094) (d 72 90)))) (B 126 (P 554) (d 40 126))) (U 84 35 (B 124 (P 155) (D 84 124 (P 125))))) (U 68 35 (Ms [126] (P 274))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_7_6 : Cert := (O 92 [1,2,3,4,5] (O 88 [1,2,3,4,5] (O 94 [1,2,3,4,5] (O 80 [1,2,3,4,5] (I 6) (P 5)) (O 80 [11,12,13] (P 13) (d 80 94))) (O 124 [1,2,5] (O 96 [1,2,5] (P 25) (P 39)) (d 88 124))) (O 72 [21,22] (O 104 [1,5,21,22] (O 110 [1,5,21,22] (P 13) (P 15)) (O 118 [1] (P 15) (P 27))) (d 72 92)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_8_3 : Cert := (O 9 [1,2,31,32,33,34] (Ms [27,29,30,43,45,46,51,53,54,57,58,60,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,195,197,198,201,202,204,209,210,212,225,226,228,59,61,62,91,93,94,107,109,110,115,117,118,155,157,158,171,173,174,179,181,182,203,205,206,211,213,214,227,229,230,251,253,254] (O 24 [31,32,33,34] (Ms [120,184,216,232,240,31,47,55,79,87,103,121,122,124,143,151,167,185,186,188,199,217,218,220,233,234,236,241,242,244,127,191,223,239,247] (O 52 [1,2,31,32,33,34] (Ms [123,126,246] (P 1688)) (Ms [63,119,183] (O 95 [33,34,41] (O 246 [1,33,34] (P 1452) (D 52 246 (P 122))) (D 7 95 (Ms [252] (P 128))))))) (U 24 7 (Ms [232,240,239,247] (O 126 [1,2,51,52] (O 196 [1,2,51,52] (Ms [121,122,124,185,186,188,217,218,220,235,237,238,243,245,246] (O 192 [51,52] (Ms [120,184,216,103,167,199,233,234,236,241,242,244,127,191,223] (O 138 [1,2,31,51,52] (Ms [252] (P 174)) (P 2088))) (U 192 7 (U 192 24 (U 192 31 (O 73 [1,2,31,61] (P 1968) (d 73 223))))))) (U 196 24 (Ms [199,207,215,223] (O 50 [1,31] (P 4254) (U 50 196 (P 4278)))))) (d 24 126)))))) (Ms [30,46,51,53,58,60,78,83,85,90,92,99,101,106,108,113,120,142,147,149,154,156,163,165,170,172,177,184,195,197,202,204,209,216,225,232,31,47,79,143] (O 127 [41,42,43] (O 34 [11,41,42,43] (Ms [27,29,43,45,54,75,77,86,102,114,116,139,141,150,166,178,180,198,210,212,226,228,62,94,110,115,117,118,158,174,179,181,182,206,211,213,214,227,229,230,254] (O 63 [41,42,43] (O 200 [41,42,43] (O 192 [41,42,43] (Ms [57,89,105,153,169,201,240,55,87,103,122,124,151,167,186,188,199,218,220,234,236,241,242,244,249,247,251,253] (O 44 [11,41,42,43] (Ms [126,238] (P 2166)) (Ms [61,109,173,221] (O 238 [42,43] (P 2172) (D 44 238 (P 242)))))) (U 192 7 (U 192 9 (O 238 [41] (O 76 [11,61] (Ms [122,124,186,188,219,221,235,237,250,252] (O 236 [11,41] (P 2173) (D 192 236 (P 2293)))) (Ms [236] (P 2179))) (d 192 238))))) (u 200 7)) (d 9 63))) (U 34 9 (Ms [86,116,150,180,198,210,228,240,55,103,167,211] (O 95 [42,43] (O 238 [42,43] (O 81 [42,43] (Ms [115,179,213,227,219,247] (O 140 [42,43] (Ms [62,110,174,125,189,237] (O 168 [42,43] (O 87 [42,43] (O 206 [42,43] (P 20641) (P 28496)) (D 7 87 (U 80 9 (U 80 34 (U 80 43 (Ms [158,220,236,254] (P 2178))))))) (U 168 7 (D 34 175 (D 43 175 (Ms [94,233] (P 21037))))))) (U 140 34 (Ms [157,205,125] (O 104 [42] (Ms [124] (O 151 [42] (P 20761) (D 7 151 (U 144 9 (U 144 34 (U 144 43 (Ms [94,220,254] (P 2166)))))))) (U 104 7 (D 9 111 (D 34 111 (D 43 111 (Ms [122,124,220,252,254] (P 241))))))))))) (U 81 34 (Ms [93,217,215,251] (B 219 (O 155 [42] (O 144 [42] (P 11659) (U 144 7 (U 144 9 (U 144 34 (U 144 43 (P 11662)))))) (D 9 155 (P 26714))) (d 9 219))))) (d 34 238)) (d 9 95))))) (d 7 127))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_8_4 : Cert := (O 19 [1,2,3,41,42,43] (Ms [55,59,61,62,87,91,93,94,103,107,109,110,151,155,157,158,167,171,173,174,199,203,205,206] (O 104 [1,2,3,41,42,43] (Ms [115,117,118,121,122,124,179,181,182,185,186,188,211,213,214,217,218,220,227,229,230,233,234,236,247,251,253,254] (O 108 [1,2,3,41,42,43] (Ms [119,123,125,126,183,187,189,190,215,219,221,222,231,235,237,238] (O 17 [1,2,3,41,42,43] (Ms [241,242,244,248,243,245,246,249,250,252] (O 127 [41,42,43] (P 2210) (D 15 127 (P 2212)))) (Ms [63,95,159] (O 127 [51,52] (O 72 [11,12,51,52] (P 2930) (u 72 17)) (d 17 127))))) (O 224 [43] (Ms [127,239] (B 96 (Ms [111] (O 72 [21,51] (Ms [244,248] (O 192 [43,51] (Ms [63,95,175,207] (O 65 [1,51] (Ms [241,242] (O 136 [21,43] (Ms [235] (P 21606)) (Ms [231] (P 22326)))) (Ms [125,237] (O 238 [43] (P 20292) (D 108 238 (U 130 65 (P 5139))))))) (U 192 15 (Ms [252] (P 99))))) (D 72 108 (Ms [241,242,63,95,175,207] (O 226 [1,43] (O 235 [43] (P 21630) (D 72 235 (P 949))) (Ms [235] (P 21750))))))) (d 96 108))) (U 224 15 (d 108 239))))) (Ms [111,127,239] (O 238 [1,2,43] (O 17 [1,2,43] (Ms [121,122,124,233,234,236] (O 192 [43,51] (Ms [63,95,175,207] (O 36 [1,2,51] (Ms [115,117,118,179,181,182,211,213,214,227,229,230,241,242,244,119,183,215,231] (O 228 [1,2,43] (O 254 [1,2] (P 2184) (P 7224)) (O 254 [1] (P 2304) (d 228 254)))) (Ms [179] (O 228 [43] (O 254 [1] (P 2186) (P 7226)) (d 36 228))))) (U 192 15 (Ms [211,213,214,217,218,220,227,229,230,248] (O 254 [1,2] (O 228 [1,2] (P 2186) (D 192 228 (P 2306))) (d 192 254)))))) (U 17 104 (Ms [63,95,159] (O 192 [51] (Ms [175,207] (O 253 [11] (B 225 (P 7344) (Ms [231,243,245] (O 36 [11,51] (P 7440) (U 36 17 (P 7442))))) (D 17 253 (D 121 253 (B 116 (P 4347) (d 116 253)))))) (U 192 15 (U 192 17 (Ms [214,218,220,227,229,230,234,236] (O 253 [11] (P 7333) (d 17 253))))))))) (d 104 238))))) (O 192 [51,52] (Ms [115,179,211] (O 41 [1,21,51,52] (Ms [103,107,167,171,199,203,111,175,207] (O 33 [1,51,52] (Ms [61,62,93,94,109,110,157,158,173,174,205,206,227] (O 72 [21,51,52] (Ms [55,59,87,91,151,155,229,230,233,234,231,235] (O 76 [51,52] (Ms [237,238] (O 63 [51,52] (O 127 [51,52] (O 204 [51,52] (O 200 [21,51,52] (Ms [124,188,220] (B 239 (P 20520) (D 15 239 (U 224 19 (Ms [117,118,121,122,181,182,185,186,213,214,217,218] (O 210 [1,51,52] (O 144 [51,52] (P 13202) (u 144 15)) (d 210 243))))))) (U 200 19 (Ms [239] (P 20526)))) (u 204 19)) (D 15 127 (D 19 127 (Ms [122] (P 4477))))) (d 19 63))) (U 76 19 (D 15 95 (Ms [117,118,121,122,124,181,182,185,186,188,213,214,217,218,220,189,190] (O 254 [1] (O 216 [21,52] (O 54 [1,21,52] (P 2886) (P 2910)) (d 80 216)) (d 80 254))))))) (U 72 19 (Ms [185,186] (O 105 [1,52] (B 239 (O 132 [52] (Ms [55,151,229,230,231] (O 127 [52] (O 166 [1] (P 23820) (U 166 72 (P 23940))) (d 72 127))) (U 132 19 (U 132 72 (U 132 91 (D 15 223 (Ms [117,118,241,242,244,248] (O 238 [1] (B 44 (P 3043) (U 44 19 (U 44 208 (D 15 63 (D 72 252 (D 132 252 (P 13716))))))) (d 132 238)))))))) (d 72 239)) (d 72 105)))))) (Ms [55,59,62,93,157,205] (O 72 [21,61] (Ms [87,91,151,155] (O 76 [61] (Ms [109,173,206] (B 239 (O 200 [21] (Ms [220,229,233] (O 119 [21,61] (O 127 [61] (B 204 (P 23162) (U 204 19 (U 204 33 (D 15 223 (U 208 33 (Ms [214,218] (O 99 [61] (P 13093) (D 33 99 (d 66 223))))))))) (D 15 127 (D 19 127 (P 23164)))) (D 19 119 (D 33 119 (B 204 (P 23168) (U 204 19 (d 86 223))))))) (U 200 19 (U 200 33 (Ms [213] (O 127 [61] (P 23168) (D 15 127 (D 19 127 (P 23170)))))))) (d 33 239))) (U 76 19 (U 76 33 (D 15 95 (U 80 33 (Ms [118,122,158,174,188,213,214,217,218,220,230,234] (B 253 (O 216 [21] (P 8046) (d 80 216)) (d 33 253))))))))) (U 72 19 (U 72 33 (Ms [110,206] (B 127 (B 140 (B 119 (B 223 (P 28152) (D 15 223 (D 19 223 (D 72 223 (D 91 223 (U 204 33 (U 132 33 (P 17426)))))))) (D 19 119 (D 33 119 (Ms [239] (P 23240))))) (U 140 19 (U 140 33 (D 15 159 (U 144 72 (U 144 105 (P 8064))))))) (d 19 127))))))))) (Ms [59,233] (O 95 [61] (O 127 [61] (O 121 [61] (O 123 [61] (B 63 (O 134 [61] (Ms [111,175] (O 132 [61] (Ms [87,109,151,173] (O 94 [61] (O 177 [61] (B 24 (P 31830) (Ms [61,91,155] (O 76 [61] (Ms [205,206] (B 34 (Ms [234] (O 110 [61] (P 31956) (P 33194))) (U 34 24 (Ms [55,107,110,171,174,199,244] (O 176 [61] (Ms [241] (B 251 (O 74 [61] (P 13824) (P 14544)) (D 19 251 (D 24 251 (D 34 251 (D 41 251 (D 58 251 (Ms [215,246,252] (P 93))))))))) (u 176 15)))))) (u 76 19)))) (B 24 (P 33924) (Ms [61] (B 140 (B 34 (B 174 (P 33194) (B 65 (B 58 (P 30794) (d 24 58)) (U 65 174 (D 15 239 (U 224 19 (d 177 243)))))) (U 34 24 (Ms [55,199] (B 189 (B 119 (P 31088) (D 19 119 (D 34 119 (U 100 24 (P 18462))))) (d 24 189))))) (u 140 19))))) (B 24 (B 113 (P 33924) (B 249 (B 224 (B 251 (P 10945) (D 19 251 (D 41 251 (D 113 251 (B 55 (P 25327) (D 19 55 (U 36 138 (U 36 210 (P 17308))))))))) (U 224 15 (U 224 19 (D 113 243 (d 130 239))))) (D 41 249 (D 113 249 (U 208 15 (d 94 223)))))) (d 24 94)))) (U 132 19 (U 132 41 (B 24 (B 94 (B 177 (P 31830) (B 66 (P 31086) (U 66 41 (U 66 173 (U 66 177 (D 15 239 (P 6865))))))) (B 66 (Ms [94] (f 94)) (D 66 94 (U 66 132 (U 66 173 (D 15 239 (U 224 19 (U 224 28 (D 132 252 (P 760)))))))))) (U 24 132 (B 207 (B 239 (P 23496) (D 15 239 (D 41 239 (D 173 239 (U 224 19 (U 224 24 (U 198 24 (U 66 24 (D 66 243 (P 1484)))))))))) (d 15 207)))))))) (U 134 41 (d 15 175))) (d 19 63)) (d 19 123)) (D 41 121 (u 80 15))) (D 15 127 (D 19 127 (D 41 127 (B 252 (B 237 (B 173 (B 248 (B 242 (B 250 (P 911) (D 112 250 (Ms [175] (B 36 (B 216 (P 5093) (D 216 250 (B 230 (P 2156) (D 34 230 (u 196 41))))) (D 36 108 (D 36 127 (U 36 138 (D 72 250 (P 1672))))))))) (D 112 242 (U 130 41 (U 130 108 (Ms [151] (B 133 (P 10720) (U 133 112 (B 20 (P 47) (d 20 86))))))))) (D 112 248 (U 136 19 (U 136 86 (B 133 (P 10690) (U 133 112 (B 36 (P 1481) (d 36 108)))))))) (D 41 173 (U 132 19 (U 132 112 (B 187 (B 184 (P 5678) (P 6938)) (d 19 187)))))) (D 41 237 (D 108 237 (U 196 19 (U 129 112 (Ms [93,206] (B 138 (P 9642) (U 138 112 (B 72 (B 184 (P 77) (D 184 250 (U 66 41 (D 66 86 (D 66 127 (D 66 215 (U 20 138 (P 172)))))))) (D 72 108 (D 72 127 (U 72 129 (D 72 237 (D 72 250 (U 36 138 (P 88)))))))))))))))) (D 108 252 (u 144 15))))))) (D 15 95 (D 19 95 (U 80 41 (Ms [62,103] (B 206 (B 198 (B 254 (B 58 (P 3288) (B 194 (P 3294) (U 194 41 (Ms [242] (B 110 (P 900) (D 76 110 (d 34 58))))))) (D 76 254 (B 106 (P 10154) (D 106 254 (U 148 41 (P 5835)))))) (U 198 41 (D 15 239 (D 76 239 (U 224 19 (Ms [244] (B 101 (P 16034) (D 101 239 (U 138 80 (B 184 (P 1211) (Ms [252] (B 132 (P 152) (u 132 80))))))))))))) (D 76 206 (U 130 41 (U 130 80 (U 130 121 (D 19 251 (Ms [237] (P 21042)))))))))))))))) (U 192 15 (U 192 19 (O 73 [1,21,61] (Ms [93,94,103,107,157,158,167,171] (O 250 [1,21] (O 90 [1,21,61] (O 176 [61] (O 251 [21] (O 178 [1,61] (P 10273) (P 10297)) (D 19 251 (D 192 251 (D 211 251 (Ms [109,110,173,174] (O 126 [1,61] (P 1200) (d 40 126))))))) (U 176 15 (D 19 191 (Ms [186] (P 10609))))) (B 251 (B 112 (P 10297) (U 112 15 (D 19 127 (D 90 127 (Ms [118] (P 2050)))))) (D 19 251 (D 90 251 (D 192 251 (D 211 251 (Ms [110,174] (P 20646)))))))) (D 192 250 (O 176 [61] (P 13705) (d 176 250))))) (D 73 207 (Ms [94,103,157] (B 174 (B 172 (B 254 (B 90 (P 2647) (B 168 (P 2641) (U 168 19 (Ms [248] (B 158 (P 763) (D 134 158 (d 24 90))))))) (D 134 254 (D 192 254 (B 154 (P 10297) (D 154 254 (U 100 19 (P 13400))))))) (U 172 19 (D 15 191 (D 134 191 (U 176 73 (B 149 (P 6697) (D 149 191 (U 42 192 (B 114 (P 1367) (B 100 (P 85) (U 100 19 (d 114 119)))))))))))) (D 134 174 (U 40 19 (U 40 192 (U 40 211 (D 73 251 (Ms [183] (P 24492)))))))))))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_8_5 : Cert := (O 216 [1,2,3,4,51,52] (O 35 [1,2,3,4,51,52] (O 39 [1,2,3,4,51,52] (Ms [111,119,123,125,126,175,183,187,189,190,207,215,219,221,222,231,235,237,238,243,245,246,249,250,252] (O 220 [1,2,3,4,51,52] (Ms [239,247,251,253,254] (O 34 [1,2,3,4,51,52] (O 127 [51,52] (P 2892) (D 31 127 (P 602))) (Ms [127,191] (O 144 [2,3,4,61] (P 3012) (u 144 34))))) (O 80 [21,22,61] (B 223 (O 208 [21,22] (O 33 [1] (Ms [253,254] (O 127 [61] (P 25322) (D 31 127 (P 49)))) (U 33 220 (P 26042))) (d 208 220)) (d 220 223)) (d 80 220)))) (O 34 [1,2] (O 127 [61] (O 144 [31,61] (Ms [111,119,175,183] (O 150 [1,2,31,61] (Ms [207,215,235,237,238,243,245,246] (O 132 [1,2,61] (Ms [123,125,126,187,189,190,219,221,222] (O 107 [1,2,31,61] (P 30492) (O 182 [1] (P 30516) (P 30612)))) (Ms [187,231,223] (O 109 [1,31] (O 179 [31] (P 31932) (P 32052)) (B 179 (P 31956) (P 32052)))))) (O 132 [11] (Ms [222] (B 223 (O 220 [11] (B 208 (P 25228) (U 208 39 (D 150 247 (B 190 (P 2929) (D 150 190 (U 40 208 (Ms [235,237] (O 139 [11] (P 217) (P 937))))))))) (B 208 (P 25348) (d 208 220))) (d 150 223))) (d 132 150)))) (U 144 39 (Ms [223] (O 244 [1,2] (O 254 [1,2] (O 126 [1,2] (O 118 [1,2] (P 1488) (P 6528)) (O 117 [11] (P 6528) (P 11568))) (D 144 254 (O 125 [11] (O 117 [11] (P 6528) (P 11568)) (B 115 (P 11568) (B 57 (B 196 (P 6535) (D 196 254 (P 6655))) (D 57 125 (d 68 110))))))) (D 144 244 (Ms [235,237,238,249,250] (O 57 [1] (P 15408) (P 16128)))))))) (d 39 127)) (d 34 39))) (O 88 [21,22,61] (O 80 [21,22,61] (O 123 [21,22,61] (O 251 [21,22] (O 179 [21,22,61] (O 77 [1,21,22,61] (O 73 [1,21,22,61] (Ms [207,215,219] (O 127 [61] (O 160 [61] (P 13926) (u 160 31)) (D 31 127 (D 35 127 (Ms [189,190] (O 130 [1] (Ms [221,222] (O 186 [1,21,22] (P 13711) (P 1354))) (U 130 92 (U 130 96 (O 185 [21,22] (P 13064) (P 8058)))))))))) (B 160 (B 127 (P 13950) (D 31 127 (D 35 127 (D 73 127 (Ms [245] (O 164 [22] (Ms [249] (B 181 (P 14892) (B 190 (P 5984) (d 54 190)))) (U 164 73 (d 96 237)))))))) (U 160 31 (U 160 73 (D 35 191 (P 11234)))))) (B 127 (B 160 (B 81 (P 14046) (Ms [221] (O 90 [21] (P 14070) (B 70 (P 18990) (B 176 (B 48 (P 13944) (U 48 70 (U 48 77 (D 81 125 (Ms [250] (P 10250)))))) (U 176 77 (d 81 253))))))) (U 160 31 (U 160 77 (D 35 191 (B 208 (O 217 [21] (P 8040) (P 8160)) (U 208 35 (D 160 243 (O 117 [21] (P 8472) (P 8474))))))))) (d 35 127))) (d 35 179)) (d 35 251)) (d 35 123)) (U 80 35 (B 127 (O 136 [21] (O 254 [1] (O 126 [1] (B 156 (O 54 [1,21] (O 190 [1] (P 4082) (P 9122)) (B 190 (P 4088) (d 54 190))) (U 156 35 (D 31 191 (U 160 80 (Ms [111,221,222] (O 54 [1,21] (O 100 [21] (P 4106) (P 4130)) (D 54 191 (U 137 80 (B 250 (P 3472) (d 80 250)))))))))) (D 80 126 (O 200 [21] (B 191 (B 206 (P 3241) (O 36 [21] (O 154 [21] (P 3007) (P 3127)) (d 36 46))) (D 31 191 (D 35 191 (D 46 191 (U 160 80 (Ms [221] (O 234 [21] (P 969) (D 160 234 (D 74 126 (U 74 145 (P 61))))))))))) (U 200 35 (B 52 (P 6060) (d 52 126)))))) (D 80 254 (O 134 [21] (B 111 (O 150 [21] (P 24750) (D 150 254 (P 24870))) (d 35 111)) (d 134 254)))) (u 136 80)) (d 31 127)))) (U 88 35 (O 254 [1] (O 242 [1,31] (B 192 (O 46 [1,31] (O 48 [31] (O 58 [1] (O 240 [31] (P 846) (P 750)) (D 58 123 (O 240 [31] (P 5886) (P 5790)))) (D 48 123 (B 240 (O 110 [1] (P 848) (P 5888)) (d 48 240)))) (B 40 (B 232 (P 966) (B 66 (B 194 (P 990) (Ms [238] (B 160 (P 2316) (u 160 88)))) (D 66 123 (B 160 (P 9955) (u 160 66))))) (d 40 46))) (U 192 31 (U 192 35 (D 88 223 (O 232 [31] (P 4909) (D 192 232 (D 40 123 (U 40 135 (D 83 223 (P 1410)))))))))) (B 96 (B 136 (B 54 (B 232 (P 968) (B 117 (B 138 (B 85 (P 1044) (B 137 (P 6084) (B 247 (P 16718) (d 35 247)))) (B 86 (P 6084) (B 221 (B 141 (P 8472) (Ms [222] (B 65 (P 8412) (D 65 123 (U 65 138 (Ms [223] (P 1006))))))) (D 88 221 (B 144 (P 1459) (u 144 35)))))) (B 144 (B 45 (P 5888) (B 40 (B 110 (P 728) (B 66 (B 86 (P 1034) (B 48 (P 806) (D 48 242 (U 194 45 (d 35 239))))) (u 66 45))) (d 40 45))) (u 144 35)))) (B 48 (B 192 (B 40 (P 726) (B 124 (B 252 (P 126) (d 40 252)) (d 40 124))) (u 192 35)) (d 48 54))) (U 136 35 (B 232 (P 9949) (d 136 232)))) (u 96 31))) (d 88 254))))) (B 223 (O 222 [1,2] (O 84 [1,2,31,61] (O 78 [1,2,31,61] (O 80 [31,61] (Ms [207,215] (O 244 [1,2,31] (O 254 [1,2] (O 252 [1,2] (O 68 [1,2,61] (O 176 [31,61] (O 160 [61] (P 133) (U 160 31 (P 139))) (P 199)) (O 112 [31] (P 139) (P 259))) (D 216 252 (O 176 [31,61] (O 66 [1,61] (P 853) (P 859)) (d 176 252)))) (D 216 254 (O 176 [31,61] (O 160 [61] (O 68 [11,61] (P 5173) (P 5179)) (u 160 31)) (d 176 254)))) (O 254 [1] (O 160 [61] (O 68 [61] (O 168 [61] (P 253) (P 259)) (D 68 244 (P 1927))) (d 160 244)) (d 244 254)))) (D 80 216 (O 254 [1,2] (O 252 [1,2] (O 244 [1,2] (O 180 [1,2] (B 176 (P 193) (Ms [183] (O 188 [1,2] (O 67 [1,2] (P 511) (U 67 136 (U 67 176 (D 80 243 (P 883))))) (d 136 188)))) (P 913)) (D 80 244 (B 67 (P 505) (U 67 136 (U 67 164 (P 17)))))) (D 80 252 (D 136 252 (D 216 252 (O 182 [1] (P 3847) (d 36 182)))))) (D 136 254 (D 216 254 (Ms [111] (P 26430))))))) (B 144 (O 34 [11] (B 127 (B 111 (B 38 (B 80 (B 65 (P 26066) (Ms [207] (B 126 (B 118 (P 26126) (O 98 [11] (P 26424) (d 98 118))) (D 78 126 (U 48 65 (B 136 (P 26124) (u 136 48))))))) (D 80 216 (Ms [126,207] (B 103 (O 69 [11] (P 26112) (U 69 136 (P 26832))) (U 103 136 (D 78 239 (U 161 80 (Ms [183] (O 69 [11] (P 6241) (d 69 103)))))))))) (U 38 216 (D 78 254 (O 68 [11] (Ms [119] (B 80 (O 43 [11] (P 25946) (P 26666)) (U 80 38 (D 80 216 (D 80 254 (Ms [207] (O 67 [11] (P 5551) (U 67 136 (U 67 176 (D 80 243 (P 5695))))))))))) (d 68 78))))) (D 78 111 (U 33 216 (O 66 [11] (B 169 (P 8815) (D 33 169 (D 169 249 (D 136 249 (O 98 [11] (P 8408) (d 98 111)))))) (d 66 78))))) (D 31 127 (D 78 127 (Ms [249] (B 241 (P 5893) (d 49 241)))))) (U 34 216 (B 226 (B 136 (B 194 (P 2323) (D 194 250 (B 191 (B 188 (P 18) (D 56 188 (U 132 34 (P 1447)))) (d 31 191)))) (U 136 34 (D 136 216 (D 136 250 (B 69 (P 3751) (U 69 136 (U 69 170 (D 78 239 (U 161 80 (P 3247)))))))))) (d 226 250)))) (u 144 78))) (O 254 [1] (B 244 (B 96 (B 252 (B 144 (B 228 (B 132 (P 163) (O 214 [1] (O 246 [1] (O 146 [1] (P 1486) (P 6526)) (D 84 246 (D 132 246 (B 142 (P 859) (d 132 142))))) (d 84 214))) (B 132 (O 142 [1] (B 140 (P 139) (O 246 [1] (O 214 [1] (O 150 [1] (P 1459) (P 6499)) (D 84 214 (B 98 (P 1607) (U 98 140 (d 130 238))))) (d 228 246))) (P 5179)) (d 132 228))) (D 144 216 (B 236 (B 228 (B 140 (P 283) (O 250 [1] (O 186 [1] (B 71 (P 1207) (U 71 144 (D 84 215 (U 131 72 (P 1462))))) (D 144 186 (U 42 84 (D 72 126 (P 4009))))) (D 72 250 (D 144 250 (D 216 250 (U 34 84 (P 1480))))))) (O 214 [1] (O 246 [1] (O 134 [1] (P 1753) (P 6793)) (d 144 246)) (d 84 214))) (D 72 236 (O 142 [1] (B 207 (P 142) (D 72 207 (O 138 [1] (P 2419) (u 138 84)))) (Ms [207] (P 5182))))))) (D 84 252 (D 216 252 (B 228 (O 206 [1] (O 142 [1] (P 2203) (P 7243)) (B 66 (P 1693) (u 66 168))) (d 228 252))))) (U 96 31 (D 84 127 (O 50 [1] (B 132 (B 140 (O 190 [1] (P 2935) (P 7975)) (U 140 96 (Ms [175] (O 250 [1] (P 731) (d 96 250))))) (U 132 43 (U 132 96 (O 54 [1] (P 2929) (D 54 127 (U 73 132 (P 4280))))))) (D 50 127 (Ms [250] (B 186 (B 144 (B 190 (P 727) (D 50 190 (U 140 96 (P 155)))) (u 144 77)) (D 50 186 (u 136 84))))))))) (D 84 244 (U 160 31 (B 140 (P 283) (D 140 191 (Ms [119] (O 250 [1] (P 753) (d 160 250)))))))) (D 84 254 (D 216 254 (B 187 (B 144 (B 132 (P 25954) (D 132 254 (B 48 (B 176 (P 10207) (D 176 254 (P 26604))) (D 48 122 (D 48 254 (P 10237)))))) (U 144 38 (D 144 216 (D 144 254 (P 27272))))) (d 170 187)))))) (d 216 222)) (d 216 223)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_8_6 : Cert := (O 71 [1,2,3,4,5,61] (O 79 [1,2,3,4,5,61] (Ms [223,239,247,251,253,254] (O 67 [1,2,3,4,5,61] (O 65 [1,2,3,4,5,61] (P 3600) (P 8792)) (O 176 [21,22,23] (O 160 [21,22,23] (P 14690) (U 160 67 (P 4080))) (U 176 67 (O 68 [21] (P 1206) (U 68 176 (P 842))))))) (O 65 [1,2,3] (O 67 [1,2,3] (O 168 [1,2,3,41] (O 188 [1,2,3] (O 160 [41] (Ms [223,239] (O 254 [1,2,3] (P 3606) (P 8646))) (U 160 79 (P 3612))) (O 254 [1] (O 160 [41] (P 3726) (d 160 188)) (d 188 254))) (Ms [239] (O 254 [1,2] (O 188 [1,2] (P 3630) (d 168 188)) (d 168 254)))) (d 67 79)) (d 65 79))) (O 65 [1,2] (O 180 [1,2,31,32] (O 94 [1,2,31,32] (O 74 [1,2,31,32] (O 160 [31,32] (O 176 [31,32] (O 188 [1,2] (O 254 [1,2] (P 3624) (P 8664)) (O 254 [1] (P 3744) (d 188 254))) (U 176 71 (O 188 [1,2] (P 3648) (d 176 188)))) (U 160 71 (O 254 [1,2] (O 188 [1,2] (P 3626) (d 160 188)) (d 160 254)))) (O 254 [2] (O 160 [41] (O 168 [41] (O 188 [2] (P 3648) (P 13848)) (U 168 71 (D 74 239 (O 188 [2] (P 3654) (d 168 188))))) (U 160 71 (U 160 74 (P 2547)))) (d 74 254))) (O 74 [11,31] (O 144 [31] (O 176 [31] (B 254 (O 188 [11] (P 3626) (P 3746)) (D 94 254 (U 160 71 (O 196 [11] (P 27410) (d 196 231))))) (U 176 71 (O 188 [11] (P 3650) (d 176 188)))) (U 144 71 (O 196 [11] (P 28130) (d 196 215)))) (d 74 94))) (O 160 [41] (O 94 [1,41] (O 82 [1,41] (O 168 [41] (O 254 [1] (P 3648) (D 180 254 (P 8688))) (U 168 71 (P 3672))) (B 254 (B 152 (P 3672) (U 152 71 (D 82 223 (P 8688)))) (d 82 254))) (B 82 (B 254 (B 132 (P 3656) (d 132 180)) (d 94 254)) (d 82 94))) (d 160 180))) (d 65 71)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_8_7 : Cert := (O 188 [1,2,3,4,5,6] (O 184 [1,2,3,4,5,6] (O 176 [1,2,3,4,5,6] (O 190 [1,2,3,4,5,6] (O 160 [1,2,3,4,5,6] (I 7) (P 5)) (O 160 [11,12,13,14] (P 13) (d 160 190))) (O 252 [1,2,3,6] (O 192 [1,2,3,6] (P 25) (P 39)) (d 176 252))) (O 144 [31,32] (O 252 [1,2,6] (O 208 [1,2,6,31,32] (O 222 [1,2,6,31,32] (P 13) (P 15)) (P 121)) (d 184 252)) (d 144 184))) (O 152 [21,22,23] (O 144 [21,22,23] (O 216 [1,6,21,22,23] (O 222 [1,6,21,22,23] (P 73) (P 75)) (O 238 [1,31] (P 75) (P 81))) (d 144 188)) (d 152 188)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_9_3 : Cert := (O 9 [1,2,31,32,33,34,35] (Ms [27,29,30,43,45,46,51,53,54,57,58,60,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,195,197,198,201,202,204,209,210,212,225,226,228,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,323,325,326,329,330,332,337,338,340,353,354,356,387,389,390,393,394,396,401,402,404,417,418,420,449,450,452,59,61,62,91,93,94,107,109,110,115,117,118,155,157,158,171,173,174,179,181,182,203,205,206,211,213,214,227,229,230,283,285,286,299,301,302,307,309,310,331,333,334,339,341,342,355,357,358,395,397,398,403,405,406,419,421,422,451,453,454,251,253,254,379,381,382,443,445,446,475,477,478,491,493,494,499,501,502] (O 24 [31,32,33,34,35] (Ms [120,184,216,232,240,312,344,360,368,408,424,432,456,464,480,31,47,55,79,87,103,121,122,124,143,151,167,185,186,188,199,217,218,220,233,234,236,241,242,244,248,271,279,295,313,314,316,327,345,346,348,361,362,364,369,370,372,376,391,409,410,412,425,426,428,433,434,436,440,457,458,460,465,466,468,472,481,482,484,488,496,127,191,223,239,247,319,351,367,375,415,431,439,463,471,487,505,506,508,255,383,447,479,495,503,507,509,510] (O 52 [1,2,31,32,33,34,35] (Ms [123,126,246,486] (P 11550)) (Ms [63,119,183,311] (O 416 [33,34,35,41] (Ms [95,111,159,175,215,231,249,250,287,303,343,359,377,378,407,423,441,442,476,492,497,498] (O 126 [1,33,34,35] (O 500 [33,34,35] (P 726) (D 52 500 (P 1494))) (D 52 126 (P 1448)))) (U 416 7 (Ms [500] (P 121458))))))) (U 24 7 (Ms [232,240,360,368,424,432,456,464,239,247,367,375,431,439,463,471] (O 126 [1,2,51,52,53] (O 192 [51,52,53] (Ms [120,184,216,312,344,408,103,167,199,233,234,236,241,242,244,295,327,361,362,364,369,370,372,391,425,426,428,433,434,436,457,458,460,465,466,468,481,482,484,488,496,127,191,223,319,351,415,505,506,508,495,503] (O 112 [31,51,52,53] (Ms [111,119,175,183,207,215,249,250,252,303,311,335,343,377,378,380,399,407,441,442,444,473,474,476] (O 100 [1,2,51,52,53] (Ms [121,122,124,185,186,188,217,218,220,313,314,316,345,346,348,409,410,412,235,237,238,243,245,246,363,365,366,371,373,374,427,429,430,435,437,438,459,461,462,467,469,470,483,485,486,507,509,510] (O 41 [1,2,31,51,52,53] (Ms [492,500] (P 1011)) (P 13323))) (U 100 24 (Ms [231,359,492,500,255,383] (O 510 [1] (P 756) (D 24 510 (D 124 510 (P 41066)))))))) (U 112 7 (Ms [121,122,124,248,376,255,383] (O 510 [1,2] (O 448 [51] (Ms [440,472,423,455,447,479] (O 500 [1,2] (P 10106) (D 112 500 (P 10826)))) (U 448 24 (U 448 31 (Ms [500] (P 10130))))) (d 112 510)))))) (U 192 7 (U 192 24 (U 192 31 (Ms [361,362,364,369,370,372,425,426,428,433,434,436] (O 510 [1,2] (O 470 [1,2,31,53] (O 324 [1,2,53,61] (Ms [121,122,124,185,186,188,345,346,348,409,410,412,483,485,486] (O 82 [1,2,31,61] (Ms [249,250,252,363,365,366,371,373,374,427,429,430,435,437,438,473,474,476,489,490,492,497,498,500] (O 416 [61] (P 13200) (U 416 7 (U 416 24 (U 416 31 (Ms [484,508] (P 3346))))))) (d 82 223))) (U 324 24 (Ms [484,335,343,359,508,383] (O 41 [1,31] (Ms [374] (P 12241)) (U 41 192 (U 41 324 (P 15145))))))) (d 192 470)) (d 192 510))))))) (d 24 126)))))) (Ms [30,46,51,53,58,60,78,83,85,90,92,99,101,106,108,113,120,142,147,149,154,156,163,165,170,172,177,184,195,197,202,204,209,216,225,232,270,275,277,282,284,291,293,298,300,305,312,323,325,330,332,337,344,353,360,387,389,394,396,401,408,417,424,449,456,31,47,79,143,271] (O 127 [41,42,43,44] (O 18 [11,41,42,43,44] (Ms [27,29,43,45,54,75,77,86,102,114,116,139,141,150,166,178,180,198,210,212,226,228,267,269,278,294,306,308,326,338,340,354,356,390,402,404,418,420,450,452,62,94,110,115,117,118,158,174,179,181,182,206,211,213,214,227,229,230,286,302,307,309,310,334,339,341,342,355,357,358,398,403,405,406,419,421,422,451,453,454,254,382,446,478,494,499,501] (O 56 [41,42,43,44] (Ms [248,376,440,472,488,63,95,111,159,175,207,287,303,335,399] (O 255 [41,42,43,44] (O 192 [41,42,43,44] (Ms [57,89,105,153,169,201,240,281,297,329,368,393,432,464,480,55,87,103,122,124,151,167,186,188,199,218,220,234,236,241,242,244,279,295,314,316,327,346,348,362,364,369,370,372,391,410,412,426,428,433,434,436,458,460,465,466,468,481,482,484,496,249,377,441,473,489,247,251,253,375,379,381,439,443,445,471,475,477,487,491,493,505,506,508,503,510] (O 448 [41,42,43,44] (Ms [121,185,217,233,313,345,361,409,425,457,119,183,215,231,250,252,311,343,359,378,380,407,423,442,444,455,474,476,490,492,497,498,500,507,509] (O 386 [11,41,42,43,44] (Ms [126] (P 1470)) (U 386 9 (P 82156)))) (U 448 7 (U 448 9 (O 145 [41,61,62] (Ms [243] (P 139452)) (Ms [497] (P 127085))))))) (U 192 7 (U 192 9 (Ms [368,432,377,441,375,439] (O 238 [41,44] (O 492 [11,41,44] (O 288 [41,44] (Ms [57,240,281,297,464,480,55,122,124,186,188,279,295,314,316,346,348,362,364,369,370,372,410,412,426,428,433,434,436,249,473,489,247,379,381,443,445,471,487,506,508] (O 44 [11,41,44] (Ms [218,220,234,236,458,460,315,317,318,510] (O 126 [41,44,61] (P 15145) (P 15218))) (U 44 192 (Ms [61,301,221,349,413,461,253,493] (O 416 [44,61] (P 161643) (U 416 7 (U 416 9 (Ms [482,496,503] (P 132497))))))))) (U 288 7 (U 288 9 (U 288 192 (U 288 199 (U 288 201 (Ms [122,124,186,188,346,348,410,412] (B 510 (O 76 [11,61] (Ms [362,364,426,428,219,221] (O 236 [11,53] (O 126 [53,61] (P 15168) (P 15173)) (D 192 236 (P 161645)))) (U 76 288 (P 20227))) (d 288 510))))))))) (d 192 492)) (d 192 238)))))) (d 7 255))) (U 56 7 (d 9 63)))) (U 18 9 (Ms [102,116,166,180,198,212,226,240,294,308,326,340,354,368,390,404,418,432,450,464,55,87,151,227,279,355,419,451] (O 111 [51,52,53] (O 126 [51,52,53] (O 208 [51,52,53] (Ms [121,185,217,313,345,409,496,119,183,215,311,343,407,505] (O 384 [51,52,53] (Ms [105,114,169,178,201,210,228,297,306,329,338,356,393,402,420,452,480,103,167,199,234,241,244,248,295,327,362,369,372,376,391,426,433,436,440,458,465,468,472,481,482,488,498,253,381,445,477,487,491,494,499,501,506,508] (O 122 [51,52,53] (O 255 [51,52,53] (O 250 [51,52,53] (O 98 [51,52,53] (Ms [107,171,203,230,299,331,358,395,422,454,243,246,371,374,435,438,467,470,483,486] (O 42 [51,52,53] (Ms [110,174,206,302,334,398,123,187,219,235,238,315,347,363,366,411,427,430,459,462,490,495] (O 200 [51,52,53] (Ms [489,507] (P 82851)) (u 200 7))) (Ms [62,206,334,398,219,347,411,459,462] (O 254 [61,62] (O 242 [61,62] (B 510 (P 5820) (d 42 510)) (U 242 9 (d 42 251))) (d 42 254))))) (U 98 9 (Ms [118,242,370,231,359,251,379] (B 507 (O 88 [51] (P 84290) (U 88 7 (D 27 95 (P 84314)))) (d 9 507))))) (d 18 250)) (d 7 255)) (D 18 122 (u 104 7)))) (U 384 7 (U 384 9 (U 384 18 (U 384 27 (Ms [228,356,439,471] (O 186 [51,71] (B 510 (B 506 (O 162 [51,71] (Ms [171,203,230,299,331,358,483,486] (O 42 [51] (Ms [110,426,458,494] (O 447 [51] (O 446 [51] (B 498 (O 174 [51,71] (P 5797) (P 5803)) (U 498 9 (D 18 498 (D 384 498 (D 402 498 (D 402 507 (U 480 7 (U 96 7 (Ms [206] (P 202448)))))))))) (D 18 446 (D 384 446 (D 402 446 (Ms [181,309,221,238,252,349,366,380] (O 148 [71] (P 225666) (d 148 446))))))) (D 7 447 (D 18 447 (D 391 447 (D 393 447 (D 411 447 (Ms [378] (P 84313))))))))) (U 42 384 (Ms [62,446] (B 447 (B 498 (P 5839) (U 498 9 (D 18 498 (D 402 498 (D 42 507 (D 384 507 (D 426 507 (U 480 7 (U 96 7 (P 132132)))))))))) (d 7 447)))))) (U 162 9 (Ms [206,242] (B 479 (B 498 (B 478 (P 5845) (D 384 478 (D 402 478 (U 76 162 (B 255 (P 5820) (d 9 255)))))) (d 162 498)) (D 402 479 (u 77 162)))))) (D 402 506 (u 104 7))) (d 384 510)) (D 18 186 (u 168 7)))))))))) (U 208 7 (d 18 215))) (d 18 126)) (d 9 111))))) (d 7 127))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def cert_9_4 : Cert := (O 124 [1,2,3,41,42,43,44] (O 22 [1,2,3,41,42,43,44] (Ms [55,59,61,62,87,91,93,94,103,107,109,110,151,155,157,158,167,171,173,174,199,203,205,206,279,283,285,286,295,299,301,302,327,331,333,334,391,395,397,398] (O 60 [1,2,3,41,42,43,44] (Ms [119,123,125,126,183,187,189,190,215,219,221,222,231,235,237,238,311,315,317,318,343,347,349,350,359,363,365,366,407,411,413,414,423,427,429,430,455,459,461,462,247,251,253,254,375,379,381,382,439,443,445,446,471,475,477,478,487,491,493,494] (O 50 [1,2,3,41,42,43,44] (O 17 [1,2,3,41,42,43,44] (Ms [241,242,244,248,369,370,372,376,433,434,436,440,465,466,468,472,481,482,484,488,243,245,246,249,250,252,371,373,374,377,378,380,435,437,438,441,442,444,467,469,470,473,474,476,483,485,486,489,490,492,499,501,502,505,506,508,503,507,509,510] (O 114 [1,2,3,41,42,43,44] (Ms [497,498,500,504] (O 192 [41,42,43,44] (P 15411) (P 15371))) (Ms [127] (O 96 [41,42] (Ms [63,95,111,255] (P 16130)) (d 96 114))))) (Ms [481,63,95,159,287] (O 127 [51,52,53] (O 72 [11,12,51,52,53] (Ms [242,244,248,370,372,376,434,436,440,466,468,472,482,484,488,246,250,252,374,378,380,438,442,444,470,474,476,483,485,486,489,490,492,499,501,502,505,506,508,503,507,509,510] (O 255 [51,52,53] (P 204530) (d 17 255))) (u 72 17)) (d 17 127)))) (Ms [63,127,191,319] (O 255 [61,62] (O 136 [2,3,61,62] (O 510 [2,3] (O 384 [61,62] (Ms [242,370,434,207,335,399] (O 200 [2,3,61,62] (O 288 [41,61,62] (Ms [95,111,159,175,287,303] (O 223 [41,61,62] (O 479 [41] (P 28945) (P 28947)) (D 15 223 (P 29665)))) (U 288 15 (Ms [481,484,488,485,489,492,509] (O 305 [2,3] (P 22920) (D 288 305 (P 78144)))))) (U 200 50 (Ms [223,239,463] (O 17 [2,41] (P 16081) (u 17 200)))))) (U 384 15 (U 384 50 (O 479 [41] (O 196 [2,3,71] (P 26428) (P 26548)) (D 384 479 (D 399 479 (P 244236))))))) (d 50 510)) (u 136 50)) (d 50 255))))) (O 176 [61,62] (Ms [127,191,319] (B 48 (Ms [63] (O 416 [41,61,62] (Ms [223,239,351,367,415,431] (O 160 [41,61,62] (Ms [244,248,372,376,436,440,95,111,159,175,287,303] (O 254 [1,61,62] (O 65 [1,61,62] (O 190 [1,61,62] (O 222 [1,41,61,62] (O 152 [21,41,61,62] (O 24 [21,41] (Ms [468,472,484,488] (O 432 [61,62] (Ms [500,504] (O 255 [61,62] (O 444 [61,62] (O 510 [1] (P 25202) (P 65522)) (D 60 444 (U 384 15 (Ms [241,242,369,370] (O 510 [1] (P 480) (d 384 510)))))) (d 15 255))) (U 432 15 (D 60 447 (Ms [407,411,423,427] (O 380 [71] (P 30242) (D 60 380 (U 320 15 (P 35282))))))))) (D 24 60 (Ms [468,488,215,235,343,363,407,427,455,459,461,462] (O 255 [61,62] (O 207 [61,62] (O 444 [61,62] (P 241994) (D 60 444 (u 384 15))) (D 15 207 (U 192 24 (U 192 60 (P 242018))))) (D 15 255 (D 24 255 (D 36 255 (D 60 255 (Ms [500,504] (O 444 [61] (P 25210) (D 36 444 (D 60 444 (U 384 15 (P 25938)))))))))))))) (O 510 [1] (O 432 [62] (O 444 [62] (B 383 (P 25204) (D 15 383 (D 60 383 (U 323 152 (Ms [504] (O 384 [62] (P 25205) (u 384 60))))))) (D 60 444 (D 152 444 (U 384 15 (B 383 (P 600) (d 292 383)))))) (U 432 15 (d 152 447))) (d 152 510))) (O 88 [21,61] (B 510 (O 24 [21] (O 383 [61] (B 240 (P 35282) (U 240 15 (D 60 255 (D 222 255 (Ms [369,433,231,235] (O 280 [21] (Ms [468,472] (O 444 [61] (P 25204) (D 60 444 (U 384 15 (P 30244))))) (u 280 33))))))) (D 15 383 (D 60 383 (P 35284)))) (D 24 60 (D 24 222 (Ms [231,235,343,363,407,427,455,459,461] (B 240 (O 383 [61] (P 35402) (D 15 383 (D 36 383 (D 60 383 (P 35404))))) (U 240 15 (d 24 255))))))) (d 222 510)) (d 88 222))) (d 60 190)) (U 65 60 (Ms [241,242,369,370,465,481,207,335] (O 88 [21,41] (O 130 [71] (O 255 [71] (O 24 [21,41] (P 282312) (D 24 60 (U 24 65 (D 24 125 (P 282314))))) (d 125 255)) (U 130 60 (U 130 65 (U 130 125 (D 15 255 (Ms [433,434,466,482,399] (B 508 (O 24 [21,41] (Ms [468,472,484,488] (O 504 [21] (P 361) (D 240 504 (U 264 65 (U 264 195 (P 1081)))))) (D 24 60 (U 24 65 (D 24 125 (U 24 130 (D 24 255 (Ms [504] (P 367)))))))) (d 240 508)))))))) (d 88 125))))) (D 60 254 (Ms [241,242,466,482,207,463] (O 68 [21,61] (O 219 [21,41] (O 216 [21,41] (O 507 [21] (O 152 [21,41,61] (Ms [468,472,484,488] (O 432 [61] (O 504 [21] (P 81012) (P 121332)) (U 432 15 (D 60 447 (Ms [504] (P 81132)))))) (D 152 254 (B 504 (B 432 (P 81014) (U 432 15 (d 152 447))) (d 152 504)))) (d 194 507)) (d 216 254)) (d 194 219)) (d 68 254)))))) (U 160 15 (O 24 [21] (O 254 [1,62] (O 126 [1,62] (B 320 (Ms [335] (O 255 [62] (O 386 [1,62] (O 510 [1] (O 258 [1,62] (O 197 [1,21,62] (P 245640) (P 245760)) (u 258 60)) (D 60 510 (D 160 510 (Ms [465,463] (O 152 [21] (Ms [252,444] (O 200 [21,62] (Ms [468,472] (O 216 [21,62] (P 201626) (D 216 510 (P 201627)))) (d 200 510))) (d 152 510)))))) (u 386 60)) (D 15 255 (D 60 255 (D 160 255 (D 175 255 (O 382 [1] (O 440 [21] (O 442 [1,21] (P 25927) (P 26647)) (D 160 440 (U 280 195 (d 80 475)))) (d 80 382)))))))) (U 320 15 (U 320 60 (U 320 160 (U 320 175 (O 296 [21,62] (O 440 [21,62] (P 366) (D 160 440 (d 280 380))) (d 296 495))))))) (D 60 126 (U 66 160 (Ms [370,466,335] (B 510 (B 368 (B 447 (O 376 [21] (P 30961) (P 31681)) (D 15 447 (D 60 447 (D 160 447 (D 175 447 (U 432 66 (U 272 66 (Ms [221,365,455,459,461] (O 154 [21] (P 8762) (D 154 447 (U 293 66 (P 13802)))))))))))) (U 368 15 (D 60 383 (D 66 383 (D 126 383 (U 323 160 (U 257 160 (Ms [465,468,472,221,414,500,504] (O 84 [21] (P 229980) (d 84 126)))))))))) (d 60 510)))))) (d 160 254)) (d 24 60))))) (U 416 15 (O 36 [21] (Ms [444] (O 190 [1,71] (O 136 [21,71] (O 510 [1] (B 492 (O 320 [71] (Ms [207,335] (O 17 [1] (Ms [433,434] (O 488 [21] (O 456 [21] (P 15147) (P 15267)) (D 416 488 (B 452 (P 15267) (Ms [462] (P 25277)))))) (U 17 416 (Ms [468,472,125,159,287,414] (O 255 [71] (P 241994) (D 15 255 (D 60 255 (P 242018)))))))) (U 320 15 (U 320 60 (Ms [481,482,484,488] (O 440 [21] (B 255 (P 241994) (D 15 255 (D 60 255 (B 144 (P 25210) (d 144 240))))) (D 416 440 (d 24 60))))))) (d 416 492)) (d 416 510)) (d 136 431)) (D 60 190 (d 130 431)))) (d 36 431))))) (d 48 60))) (U 176 15 (d 60 191))))) (O 255 [51,52,53] (O 192 [51,52,53] (O 126 [3,51,52,53] (O 224 [51,52,53] (Ms [481,482,484,488] (O 510 [3] (O 254 [3,51,52,53] (O 127 [51,52,53] (O 100 [11,51,52,53] (O 36 [11,51,52,53] (Ms [103,110,167,174,199,206,242,244,295,302,327,334,370,372,391,398,434,436,466,468,486] (O 24 [3] (Ms [59,61,91,93,155,157,283,285] (O 228 [11,51,52,53] (Ms [483,485,490,492,498,500] (O 60 [3,11,51,52,53] (O 252 [3,11,51,52,53] (O 63 [51,52,53] (O 116 [11,51,52,53] (O 62 [3,51,52,53] (O 508 [3,11] (B 480 (P 840) (U 480 15 (U 480 22 (O 48 [51,52,53] (O 56 [3,51,52,53] (P 864) (P 888)) (u 48 15))))) (B 480 (P 5880) (u 480 22))) (D 22 62 (Ms [462] (O 35 [11] (P 201744) (P 202464))))) (O 508 [3] (B 480 (O 62 [3,51] (P 842) (D 22 62 (P 848))) (U 480 22 (d 116 502))) (D 116 508 (u 392 22)))) (D 15 63 (D 22 63 (Ms [107,109,171,173,299,301] (O 508 [3,11] (O 108 [3,11,61,62] (Ms [235,237,363,365,427,429] (O 120 [3,61,62] (P 1590) (D 48 120 (P 1596)))) (P 6630)) (d 48 508)))))) (O 116 [51,52] (B 502 (B 25 (P 122552) (Ms [123,187,219,315,317,347,349,411,413] (O 63 [51,52] (O 62 [51,52] (B 480 (P 841) (u 480 22)) (D 22 62 (d 40 252))) (d 22 63)))) (D 22 502 (U 480 15 (O 56 [51,52] (O 48 [51,52] (O 63 [51,52] (O 62 [51,52] (P 865) (D 22 62 (d 40 252))) (d 15 63)) (d 48 502)) (d 56 252))))) (D 116 252 (U 136 22 (B 502 (P 121152) (d 116 502)))))) (B 48 (B 63 (O 246 [61,62] (B 502 (P 10224) (D 22 502 (U 480 15 (O 112 [61,62] (O 252 [61,62] (O 123 [61,62] (P 870) (P 876)) (d 60 252)) (u 112 15))))) (d 22 246)) (d 15 63)) (d 48 60)))) (Ms [231,238,246] (O 63 [51,52] (O 62 [3,51,52] (O 494 [3] (B 25 (P 16680) (U 25 228 (O 60 [3,51,52] (B 500 (O 380 [3,51,52] (P 841) (P 843)) (D 228 500 (U 272 15 (d 22 287)))) (D 60 253 (u 193 22))))) (D 228 494 (Ms [286] (B 25 (P 136200) (U 25 228 (O 60 [51,52] (B 500 (O 380 [51,52] (P 841) (P 843)) (D 228 500 (U 272 15 (d 22 287)))) (D 60 253 (u 193 22)))))))) (D 22 62 (Ms [462,492] (B 494 (O 76 [61] (P 15249) (P 15255)) (d 40 494))))) (D 15 63 (D 22 63 (Ms [107,109,171,173,299,301,237,245,252,500] (O 494 [3] (O 94 [3,61] (P 16686) (D 22 94 (Ms [430] (P 16573)))) (D 228 494 (u 266 48)))))))))) (Ms [62,94,158,248,286,376,440,472,238,246,366,374,430,438,462,470,490,492,498,500] (O 63 [51,52,53] (O 44 [11,51,52,53] (Ms [107,109,171,173,203,205,299,301,331,333,395,397,111,175,207,303,335,399] (O 228 [11,51,52,53] (Ms [250,252,378,380,442,444,474,476,483,485] (O 108 [11,51,52,53] (B 480 (B 494 (P 15240) (O 58 [11,51,52,53] (O 59 [11,51,52,53] (O 51 [11,51,52,53] (P 1704) (P 1824)) (D 24 59 (Ms [459] (O 83 [61,62] (P 1824) (P 1944))))) (d 24 58))) (U 480 15 (U 480 22 (U 480 24 (O 59 [11,51,52,53] (O 58 [11,51,52,53] (P 15264) (d 24 58)) (D 24 59 (d 35 495))))))) (Ms [125] (B 494 (B 480 (P 15242) (U 480 15 (U 480 22 (U 480 24 (D 108 495 (U 387 24 (O 154 [71] (P 15312) (d 24 154)))))))) (d 108 494))))) (U 228 24 (B 494 (P 15241) (d 228 494))))) (Ms [61,205,333,397] (O 228 [61,62] (B 480 (B 494 (P 15246) (D 44 494 (U 450 24 (Ms [455,485] (O 92 [61,62] (O 93 [61,62] (P 10970) (D 24 93 (P 10994))) (d 24 92)))))) (U 480 15 (d 44 495))) (U 228 24 (D 44 252 (u 208 15)))))) (d 15 63))))) (Ms [55,62,468] (B 500 (O 95 [61,62] (O 94 [3,61,62] (O 24 [3] (Ms [59,93,157,285] (O 92 [3,61,62] (B 480 (O 508 [3] (O 212 [61,62] (O 476 [3] (B 452 (P 849) (Ms [455,462,470,485,486,492] (O 244 [61,62] (O 252 [3,61,62] (P 848) (D 36 252 (P 850))) (D 36 244 (u 208 15))))) (B 452 (P 126129) (d 452 476))) (O 252 [3] (P 846) (d 36 252))) (D 36 508 (O 212 [61,62] (B 452 (B 469 (P 126129) (O 244 [61,62] (O 228 [61,62] (P 126128) (d 36 228)) (D 36 244 (u 208 15)))) (D 452 508 (Ms [61,91,155,242,283,370,434,63,462,470,485,486] (O 238 [61,62] (O 206 [61,62] (P 16568) (P 16570)) (D 36 238 (P 6600)))))) (D 212 508 (u 296 22))))) (U 480 15 (U 480 22 (D 36 495 (D 36 502 (Ms [485,492] (O 35 [3] (Ms [111,175,303] (B 63 (O 212 [61,62] (O 476 [3] (P 201744) (P 217464)) (d 212 502)) (d 15 63))) (d 35 495)))))))) (B 476 (B 508 (B 480 (B 452 (P 855) (Ms [455,462,470,485,486,492] (O 252 [71] (O 244 [71] (P 854) (D 36 244 (u 208 15))) (d 36 252)))) (U 480 15 (U 480 22 (D 36 502 (B 35 (B 63 (P 201746) (d 15 63)) (u 35 92)))))) (d 92 508)) (d 92 476)))) (U 24 36 (Ms [248,376,440,472] (O 244 [61,62] (O 228 [61,62] (O 245 [61,62] (B 480 (O 85 [61,62] (B 501 (P 126126) (D 36 501 (O 91 [61,62] (O 74 [61,62] (P 257786) (P 271032)) (u 91 36)))) (B 501 (P 126132) (d 85 501))) (U 480 15 (U 480 22 (U 480 24 (D 36 495 (D 36 502 (Ms [485] (O 74 [61,62] (Ms [110,174,302] (O 76 [61,62] (Ms [205,206,333,334,397,398] (O 176 [61,62] (P 1080) (u 176 15))) (d 76 495))) (d 74 495))))))))) (D 36 245 (B 480 (P 126127) (U 480 15 (U 480 22 (U 480 24 (D 36 502 (B 296 (P 42137) (u 296 22))))))))) (d 36 228)) (D 36 244 (u 208 15)))))) (D 22 94 (U 72 36 (O 180 [71] (O 252 [71] (O 244 [71] (B 508 (B 480 (O 156 [71] (P 852) (P 858)) (U 480 15 (U 480 22 (D 36 495 (D 72 495 (D 108 495 (D 36 502 (Ms [492] (O 130 [71] (Ms [466] (f 466)) (d 130 502)))))))))) (D 108 508 (u 400 15))) (D 36 244 (u 208 15))) (d 72 252)) (D 36 180 (u 144 15)))))) (D 15 95 (D 22 95 (U 80 36 (U 73 36 (Ms [59,155,157,199,206,242,283,285,327,334,370,466] (O 154 [3,71] (O 246 [71] (B 502 (O 158 [3,71] (P 10274) (D 22 158 (U 136 36 (U 136 116 (P 10298))))) (d 36 502)) (d 22 246)) (u 154 36)))))))) (D 36 500 (u 464 15))))) (Ms [61,93,103,109,110,111] (O 24 [3] (O 492 [3] (O 252 [3,71] (O 172 [3,51,71] (O 63 [51] (O 62 [3,51] (O 508 [3] (B 480 (O 60 [3,51] (P 1562) (P 1568)) (U 480 15 (U 480 22 (D 100 495 (D 100 502 (O 287 [71] (O 266 [3,71] (O 264 [3,71] (Ms [151,158,279,286] (O 85 [3,51] (P 235692) (P 235742))) (u 264 100)) (d 266 495)) (D 15 287 (d 272 502)))))))) (D 100 508 (B 480 (O 53 [51] (P 127442) (P 127448)) (u 480 22)))) (D 22 62 (B 480 (B 508 (B 92 (P 1568) (B 501 (B 53 (P 127442) (B 87 (P 127448) (u 87 40))) (D 100 501 (U 401 40 (B 25 (P 41882) (d 25 441)))))) (D 40 508 (D 100 508 (B 53 (P 127442) (B 87 (P 55503) (u 87 40)))))) (U 480 15 (U 480 22 (D 40 495 (D 100 495 (D 100 502 (U 402 40 (B 35 (Ms [167,295,175,303] (B 51 (P 137040) (Ms [123] (O 253 [71] (B 125 (P 52080) (D 40 125 (D 100 125 (U 25 480 (D 40 505 (O 144 [71] (P 100803) (d 144 502))))))) (d 40 253))))) (d 35 495))))))))))) (D 15 63 (D 22 63 (Ms [91,155,157,167,174,244,283,285,295,302,372,237,365] (O 508 [3] (B 480 (O 94 [3] (O 92 [3] (P 1568) (P 127448)) (D 22 94 (U 72 48 (Ms [107] (B 85 (P 127448) (Ms [221,349] (O 132 [71] (B 452 (P 1596) (U 452 41 (d 72 493))) (u 132 72)))))))) (U 480 15 (d 41 495))) (d 48 508)))))) (B 508 (B 480 (B 63 (B 62 (P 1564) (D 22 62 (D 40 172 (B 95 (B 92 (P 1568) (B 287 (B 268 (P 1578) (B 372 (B 500 (P 860) (D 100 500 (u 400 15))) (D 100 372 (u 272 15)))) (D 15 287 (D 22 287 (U 272 40 (U 272 100 (U 272 132 (U 272 172 (U 265 100 (D 40 365 (Ms [91] (P 1626)))))))))))) (D 15 95 (u 80 172)))))) (D 15 63 (D 22 63 (B 94 (B 92 (P 1568) (B 158 (B 132 (P 1574) (u 132 41)) (D 22 158 (u 136 48)))) (D 22 94 (B 132 (P 1574) (u 132 41))))))) (U 480 15 (U 480 22 (D 172 495 (D 100 502 (B 144 (B 176 (B 65 (P 127974) (D 65 323 (u 258 100))) (u 176 15)) (d 144 502))))))) (D 172 508 (u 336 15)))) (D 100 252 (Ms [59,91,155,157,158,283,285,440,472,159] (O 172 [51] (B 132 (Ms [174,206] (O 420 [51] (B 480 (P 1573) (U 480 15 (U 480 22 (D 100 495 (D 100 502 (O 430 [51] (P 15313) (D 430 495 (u 65 152)))))))) (Ms [468] (P 857)))) (D 132 252 (Ms [151,175,207] (O 63 [51] (O 62 [51] (O 420 [51] (B 480 (P 1563) (U 480 15 (U 480 22 (D 100 495 (D 132 495 (D 100 502 (D 132 502 (O 34 [51] (P 284664) (u 34 152))))))))) (d 132 420)) (D 22 62 (u 40 132))) (D 15 63 (d 48 252)))))) (D 172 252 (U 80 15 (D 22 95 (Ms [372] (B 480 (B 62 (P 1564) (D 22 62 (U 40 80 (D 40 172 (D 40 252 (B 284 (P 860) (P 1626))))))) (U 480 15 (d 73 495))))))))))) (D 100 492 (u 392 22))) (u 24 100)))) (D 15 127 (D 22 127 (O 131 [3,11,71] (Ms [391,398,175,207,303,335] (O 380 [3,11,71] (O 130 [11,71] (Ms [155,157,167,174,199,206,242,244,283,285,295,302,327,334,370,372,395,397] (O 129 [3,71] (Ms [151,158,241,248,279,286,369,376] (O 60 [3,11,51] (O 62 [3,51] (O 308 [11,51,71] (O 159 [71] (P 30361) (D 15 159 (U 144 105 (P 35401)))) (B 159 (P 30363) (D 15 159 (D 22 159 (U 137 308 (D 144 445 (Ms [301] (f 301)))))))) (D 22 62 (D 62 127 (D 40 127 (Ms [171,173,203,205,299,301,331,333] (O 161 [71] (Ms [433] (O 210 [11,71] (P 24314) (u 210 40))) (u 161 22))))))) (D 60 127 (Ms [87,203,331,465,466] (O 144 [71] (P 28640) (u 144 67)))))) (U 129 22 (U 129 112 (O 338 [11,51] (B 272 (Ms [374] (O 282 [11] (B 286 (P 23714) (D 22 286 (U 286 129 (U 264 112 (U 264 129 (U 264 241 (D 15 415 (Ms [438,470,498,500] (O 60 [11,51] (O 200 [51] (P 4350) (u 200 22)) (D 60 127 (U 67 400 (d 129 467)))))))))))) (U 282 129 (P 23720)))) (U 272 15 (U 272 105 (U 272 129 (D 22 287 (Ms [59,61,91,93,499,501] (O 83 [11,51] (P 240554) (D 83 127 (u 44 272))))))))) (U 338 129 (B 40 (P 21732) (d 40 105)))))))) (U 130 105 (U 130 112 (Ms [151,157,158,283] (B 159 (O 62 [3,51] (O 58 [3,51] (O 306 [51] (P 31081) (P 31083)) (D 58 127 (U 69 130 (P 152641)))) (D 22 62 (D 62 127 (D 40 127 (U 40 130 (D 40 235 (B 212 (B 156 (P 23600) (U 156 65 (P 149604))) (u 212 40)))))))) (d 15 159)))))) (d 112 380))) (U 131 112 (Ms [151] (B 159 (B 480 (O 178 [51] (O 418 [51] (B 17 (O 434 [51] (P 131173) (P 131175)) (D 17 127 (D 17 243 (Ms [55,87,155,279,369,433,465] (O 61 [51] (O 60 [51] (O 462 [51] (B 158 (P 22586) (D 22 158 (U 136 17 (U 136 112 (B 390 (B 258 (P 22589) (U 258 105 (U 258 112 (U 258 136 (U 258 153 (U 258 248 (D 131 411 (P 36847)))))))) (u 390 17)))))) (u 462 17)) (d 60 127)) (D 61 127 (d 66 226))))))) (B 17 (B 466 (P 131175) (B 438 (B 502 (B 132 (P 122161) (U 132 112 (Ms [158] (B 506 (B 442 (B 154 (P 6241) (B 157 (B 34 (P 10992) (d 34 127)) (D 132 157 (U 25 418 (D 154 443 (u 289 22)))))) (D 418 442 (U 24 131 (U 24 132 (Ms [376] (B 328 (P 5550) (u 328 22))))))) (d 112 506))))) (d 22 502)) (d 22 438))) (d 17 243))) (D 178 243 (U 65 22 (D 65 105 (D 65 127 (U 40 131 (P 132483))))))) (U 480 15 (d 131 495))) (d 22 159)))))))) (D 22 254 (B 24 (O 62 [51,52] (O 36 [11,51,52] (Ms [103,110,167,174,199,206] (O 63 [51,52] (O 44 [11,51,52] (Ms [59,61,91,93,155,157,302,334,398,111,175,207] (O 100 [11,51,52] (Ms [242,244,486] (O 60 [11,51,52] (O 356 [11,51,52] (O 380 [11,51,52] (O 492 [11] (P 1561) (D 232 492 (P 6601))) (P 1563)) (Ms [366] (B 492 (O 444 [51] (P 1563) (P 1569)) (D 232 492 (d 260 356))))) (d 60 254))) (D 100 254 (Ms [109] (B 492 (O 444 [51] (O 420 [51] (P 1573) (P 1575)) (B 452 (P 1575) (Ms [470] (B 80 (P 10467) (u 80 15))))) (D 100 492 (u 392 22))))))) (D 44 254 (Ms [59,93,157] (O 74 [61] (Ms [91,155,207] (B 474 (B 490 (P 6609) (D 232 490 (U 258 44 (Ms [285,335,399] (O 351 [61] (P 5891) (d 258 351)))))) (D 210 474 (U 264 22 (Ms [107,171,203,205,295,327,391,335,399,492] (B 17 (P 15969) (U 17 44 (U 17 232 (U 17 264 (Ms [87,151,244,369,370,372,433,434,436,465,468,374,438] (O 92 [61] (O 396 [61] (P 1803) (d 264 396)) (D 92 254 (u 162 17))))))))))))) (D 74 254 (B 492 (B 444 (P 1573) (D 44 444 (D 180 444 (U 400 15 (U 264 22 (D 264 415 (D 286 415 (U 129 44 (P 15253))))))))) (d 44 492))))))) (D 15 63 (d 48 254)))) (d 36 254)) (d 62 254)) (d 24 254)))) (d 22 510))) (U 224 15 (U 224 22 (O 36 [11,51,52] (Ms [103,110,167,174,199,206] (O 62 [3,51,52] (O 44 [3,11,51,52] (Ms [59,61,91,93,107,109,155,157,171,173,203,205,295,302,327,334,391,398,303,335,399] (O 108 [3,11,51,52] (O 72 [3,51,52] (Ms [123,125,187,189,219,221] (O 144 [51,52] (Ms [369,370,372,376,433,434,436,440,465,466,468,472] (O 478 [3,51,52] (O 156 [3,11,51,52] (O 400 [51,52] (O 404 [11,51,52] (O 510 [3] (P 23064) (D 22 510 (D 246 510 (P 144120)))) (O 510 [3] (P 23184) (d 404 510))) (U 400 15 (D 22 415 (Ms [427,429,459,461,497,504] (O 63 [51] (P 168483) (d 15 63)))))) (B 400 (B 503 (P 144120) (D 246 503 (U 257 156 (P 20328)))) (U 400 15 (D 22 415 (D 156 415 (U 259 224 (Ms [429] (P 167917)))))))) (D 22 478 (O 116 [11,61] (O 212 [11] (O 400 [61] (P 966) (u 400 15)) (d 212 246)) (d 116 246))))) (U 144 15 (D 144 246 (D 22 159 (Ms [241,248,283,285,299,301,331,333,369,370,372,376,423,430,455,462] (O 492 [3,11] (O 456 [3,51] (O 488 [3] (P 161307) (U 488 22 (D 224 488 (D 224 510 (P 177267))))) (U 456 22 (d 144 478))) (D 224 492 (u 268 144))))))))) (u 72 22)) (d 108 239))) (D 44 239 (O 136 [61] (Ms [205,492] (B 17 (Ms [61,91,155,241] (O 424 [61] (B 510 (B 204 (P 15492) (D 204 239 (Ms [107,171,303] (O 80 [61] (Ms [466,468,472] (B 508 (O 444 [61] (P 3132) (D 44 444 (U 400 15 (U 400 35 (P 3842))))) (D 44 508 (u 464 15)))) (u 80 35))))) (D 22 510 (D 44 510 (D 224 510 (D 246 510 (U 264 195 (Ms [59,93,157,295,301,327,391] (O 101 [61] (O 109 [61] (O 125 [61] (O 88 [61] (O 144 [61] (Ms [466] (f 466)) (u 144 44)) (d 88 510)) (D 44 125 (u 81 264))) (d 109 239)) (D 101 239 (D 138 459 (u 321 22))))))))))) (U 424 22 (D 44 446 (B 204 (P 15612) (D 204 239 (B 144 (B 380 (P 3852) (D 44 380 (U 336 15 (U 336 35 (D 22 351 (P 12890)))))) (u 144 35)))))))) (U 17 44 (U 17 224 (Ms [107,171,279,370,372,376,434,436,440,466,468,472,219] (B 503 (O 69 [61] (B 455 (B 58 (P 138384) (B 452 (B 35 (P 138240) (D 35 239 (U 204 17 (B 471 (P 219902) (d 17 471))))) (U 452 58 (d 44 510)))) (D 195 455 (U 260 17 (U 260 224 (U 260 241 (Ms [286,299,302,331,395] (O 95 [61] (B 221 (P 57009) (D 17 221 (D 204 239 (P 219902)))) (d 15 95)))))))) (D 69 239 (U 170 17 (Ms [485] (B 165 (P 137066) (B 455 (P 138386) (D 69 455 (u 386 17)))))))) (d 17 503))))))) (u 136 22)))) (D 22 62 (d 40 239)))) (D 36 239 (D 36 246 (Ms [55,62,484] (O 88 [3,61] (O 420 [61] (O 24 [3] (Ms [59,93,157,241,248,285] (O 94 [3,61] (O 80 [61] (Ms [468] (O 95 [61] (O 510 [3] (O 508 [3] (O 92 [3,61] (P 890) (P 914)) (D 36 508 (D 224 508 (O 85 [61] (P 126170) (P 126194))))) (D 22 510 (D 36 510 (D 210 510 (D 224 510 (D 246 510 (O 432 [61] (O 69 [61] (Ms [333,397] (O 76 [61] (O 92 [61] (Ms [221] (O 184 [61] (P 40682) (P 40802))) (B 221 (P 40802) (D 92 221 (u 129 22)))) (D 76 239 (U 163 264 (B 85 (B 221 (P 42132) (d 76 221)) (U 85 264 (D 76 349 (u 273 36)))))))) (D 69 239 (U 69 264 (D 170 510 (Ms [351] (P 234558)))))) (u 432 15)))))))) (d 15 95))) (U 80 15 (U 80 36 (D 80 210 (D 80 246 (D 22 95 (D 130 239 (Ms [283,327,334,433,440,482] (O 508 [3] (O 510 [3] (O 156 [3] (P 914) (P 126194)) (D 22 510 (D 130 510 (D 210 510 (D 246 510 (B 149 (P 126194) (U 149 264 (P 41234)))))))) (d 80 508)))))))))) (D 22 94 (U 72 36 (D 72 203 (D 72 239 (B 25 (Ms [61] (B 503 (P 136130) (D 22 503 (D 36 503 (D 131 503 (D 167 503 (D 210 503 (D 246 503 (U 336 15 (U 293 72 (U 257 72 (B 354 (P 10951) (D 354 503 (U 149 72 (Ms [434] (P 11191)))))))))))))))) (U 25 36 (U 25 224 (D 72 249 (B 509 (B 429 (B 140 (P 58346) (D 140 239 (P 262832))) (D 36 429 (U 393 22 (D 15 415 (U 400 72 (U 400 108 (P 5430))))))) (d 25 509)))))))))))) (U 24 36 (U 24 224 (Ms [94,158,286,468] (O 95 [61] (B 510 (B 508 (O 74 [61] (Ms [110,174] (O 436 [61] (P 1106) (D 36 436 (U 400 15 (D 22 415 (P 1226)))))) (U 74 36 (D 74 203 (D 74 239 (U 129 22 (U 129 24 (U 129 60 (B 372 (P 1226) (D 36 372 (U 372 129 (U 336 15 (D 22 351 (D 24 351 (U 329 36 (P 1974))))))))))))))) (d 24 508)) (d 22 510)) (d 15 95)))))) (d 36 420)) (u 88 36))))))))) (D 22 126 (Ms [107,109,488] (B 17 (O 509 [11] (O 448 [51] (Ms [481,482,484] (O 191 [51,71] (O 189 [11,51,71] (O 172 [11,51,71] (O 253 [11,71] (O 60 [11,51] (O 492 [11] (O 508 [11] (B 480 (O 61 [11,51] (P 41762) (P 41768)) (U 480 15 (U 480 22 (D 104 495 (O 68 [11,51] (Ms [103,174,206,302,334] (O 132 [11,71] (Ms [391] (f 391)) (u 132 104))) (d 68 126)))))) (D 104 508 (B 480 (O 59 [51] (P 82082) (P 82088)) (u 480 22)))) (D 104 492 (Ms [157,285,391,397,398,399] (O 59 [51] (B 480 (B 506 (P 82082) (D 104 506 (O 171 [51,71] (O 235 [71] (P 95762) (D 104 235 (P 95764))) (P 95768)))) (d 480 492)) (u 59 388))))) (D 60 126 (Ms [87] (B 508 (B 492 (B 480 (B 93 (P 41768) (O 159 [71] (O 136 [71] (Ms [158,286,472] (O 140 [71] (P 41772) (P 41778))) (u 136 66)) (D 15 159 (D 22 159 (Ms [93] (f 93)))))) (U 480 15 (U 480 22 (D 66 495 (D 104 495 (D 66 502 (O 287 [71] (O 275 [71] (P 276170) (u 275 104)) (D 15 287 (d 272 502))))))))) (D 104 492 (u 388 66))) (d 60 508))))) (D 104 253 (O 61 [51] (O 60 [51] (B 480 (B 492 (P 41764) (D 104 492 (Ms [285,391,397,398,399] (B 24 (Ms [283] (B 376 (O 312 [51] (P 40444) (P 40443)) (D 104 376 (U 272 15 (D 22 287 (Ms [436] (P 41173))))))) (d 24 253))))) (U 480 15 (D 104 495 (B 159 (B 131 (B 130 (P 240900) (u 130 104)) (d 131 495)) (d 149 159))))) (D 60 126 (D 60 253 (U 66 149 (P 240900))))) (d 61 253)))) (B 508 (B 492 (B 480 (B 381 (B 61 (P 41764) (B 253 (B 92 (P 41768) (D 92 126 (B 159 (B 136 (P 41774) (u 136 34)) (D 15 159 (D 22 159 (Ms [61] (f 61))))))) (d 61 253))) (D 104 381 (B 61 (B 444 (P 41765) (D 172 444 (d 272 277))) (d 61 381)))) (U 480 15 (U 480 22 (D 172 495 (B 144 (B 176 (B 66 (B 490 (B 149 (P 7014) (U 149 104 (D 172 253 (Ms [87,215] (B 68 (P 302472) (d 68 253)))))) (d 480 490)) (d 66 126)) (u 176 15)) (d 144 502)))))) (d 172 492)) (D 172 508 (u 336 15)))) (B 60 (B 480 (B 508 (B 492 (B 381 (B 300 (P 41764) (B 376 (B 504 (B 24 (P 40444) (D 24 189 (B 55 (B 456 (P 40468) (U 456 22 (d 24 478))) (D 22 55 (D 33 165 (u 132 104)))))) (D 104 504 (U 400 15 (D 22 415 (B 92 (B 204 (B 93 (P 41768) (B 264 (P 41780) (D 264 300 (d 36 189)))) (B 349 (B 93 (P 41770) (B 264 (P 41780) (D 264 300 (d 36 189)))) (B 24 (B 36 (Ms [436] (B 510 (P 845) (d 22 510))) (d 36 189)) (d 24 504)))) (D 92 126 (U 34 393 (Ms [372] (B 468 (P 41284) (U 468 34 (d 22 502))))))))))) (D 104 376 (U 272 15 (D 22 287 (P 40445)))))) (D 104 381 (B 300 (B 424 (P 41765) (U 424 22 (B 93 (B 92 (B 204 (P 41768) (B 476 (P 41771) (D 204 476 (d 272 277)))) (D 92 126 (d 34 446))) (d 93 381)))) (D 300 381 (Ms [93] (B 92 (B 204 (P 41768) (B 476 (P 41771) (D 204 476 (d 272 277)))) (D 92 126 (u 34 81)))))))) (D 104 492 (B 24 (B 376 (B 381 (B 312 (P 40444) (B 92 (B 349 (B 93 (P 40450) (B 287 (B 264 (P 40460) (D 264 312 (u 48 15))) (D 15 287 (u 272 104)))) (B 248 (B 216 (P 40448) (B 136 (Ms [189] (f 189)) (D 136 216 (u 80 15)))) (D 104 248 (u 144 15)))) (D 92 126 (u 34 388)))) (D 104 381 (B 424 (B 312 (B 440 (P 40445) (B 25 (B 36 (P 41165) (d 36 381)) (d 25 189))) (D 312 381 (B 33 (B 225 (P 51960) (U 225 22 (B 289 (P 51965) (U 289 22 (D 277 311 (d 34 247)))))) (d 33 381)))) (D 424 492 (d 68 381))))) (D 104 376 (U 272 15 (D 22 287 (B 424 (P 40445) (U 424 22 (D 424 492 (D 272 446 (D 388 446 (Ms [174] (f 174))))))))))) (u 24 388)))) (B 300 (B 365 (B 301 (P 55444) (B 36 (B 292 (B 356 (P 15244) (D 356 508 (D 152 189 (D 37 301 (U 264 22 (D 264 508 (P 50525))))))) (d 292 301)) (D 36 301 (D 36 508 (U 265 22 (D 15 287 (u 272 104))))))) (D 104 365 (B 424 (P 55445) (u 424 22)))) (D 300 508 (u 208 15)))) (U 480 15 (U 480 22 (D 104 495 (B 131 (B 130 (B 300 (B 381 (B 147 (P 281220) (U 147 104 (B 66 (B 490 (B 194 (P 16004) (D 194 251 (D 57 189 (u 132 104)))) (d 480 490)) (d 66 126)))) (D 104 381 (B 144 (B 158 (B 156 (B 147 (P 3841) (U 147 104 (B 24 (B 215 (B 194 (P 219122) (u 194 277)) (D 147 215 (d 68 381))) (d 24 251)))) (D 156 189 (d 33 381))) (D 22 158 (d 136 189))) (u 144 15)))) (D 300 495 (B 215 (B 467 (B 466 (P 218186) (D 466 502 (D 36 300 (Ms [391] (f 391))))) (D 195 467 (d 272 502))) (d 22 215)))) (u 130 104)) (d 131 495)))))) (D 60 126 (u 66 189)))) (D 15 191 (D 22 191 (Ms [248] (O 508 [11] (O 492 [11] (O 92 [11] (B 480 (O 221 [11] (O 204 [11] (O 93 [11] (P 41768) (P 82088)) (B 91 (P 82088) (B 504 (B 24 (P 40448) (D 24 91 (D 24 191 (U 67 176 (B 85 (P 40490) (B 210 (P 80820) (D 210 243 (u 33 22)))))))) (d 104 504)))) (B 202 (B 91 (P 82088) (B 351 (B 332 (B 381 (P 41770) (D 104 381 (Ms [437] (B 456 (P 41771) (U 456 22 (B 68 (B 433 (P 53424) (D 176 433 (u 257 22))) (u 68 169))))))) (u 332 176)) (D 91 351 (u 260 104)))) (B 332 (B 351 (P 41771) (D 15 351 (U 336 169 (B 24 (B 91 (P 80768) (D 91 351 (u 260 104))) (d 24 505))))) (u 332 176)))) (U 480 15 (U 480 22 (D 104 495 (D 169 495 (O 51 [11] (O 34 [11] (Ms [174,302] (O 260 [11] (B 136 (P 15441) (D 136 169 (Ms [391] (f 391)))) (u 260 104))) (d 34 126)) (D 51 191 (d 140 495)))))))) (D 92 126 (D 34 191 (Ms [55] (B 51 (B 456 (B 53 (P 42000) (D 53 191 (B 68 (B 396 (P 42048) (U 396 34 (D 138 430 (B 264 (B 510 (P 1684) (d 22 510)) (D 264 396 (u 132 104)))))) (D 68 92 (D 68 126 (U 68 138 (D 24 157 (Ms [317] (B 510 (P 7134) (d 22 510)))))))))) (u 456 34)) (d 34 51)))))) (D 104 492 (Ms [157,397] (B 24 (B 129 (B 480 (B 413 (P 57016) (D 388 413 (D 25 191 (B 93 (B 92 (B 216 (P 40448) (B 351 (P 40451) (D 15 351 (U 336 166 (d 22 502))))) (D 92 126 (d 34 166))) (D 25 93 (u 68 169)))))) (d 480 492)) (u 129 104)) (u 24 388))))) (D 104 508 (D 176 508 (B 480 (B 36 (Ms [302] (B 292 (P 15244) (D 292 508 (Ms [61,301,429] (B 317 (P 55445) (D 292 317 (D 25 191 (B 66 (Ms [242] (B 498 (P 5888) (D 176 498 (U 322 25 (U 322 169 (P 6608)))))) (u 66 292))))))))) (D 36 126 (D 36 191 (D 36 508 (B 372 (P 10348) (D 36 372 (u 336 169))))))) (u 480 22)))))))))) (U 448 15 (U 448 22 (Ms [465] (O 206 [71] (B 510 (O 492 [11] (O 204 [11,71] (O 68 [11] (O 228 [11,71] (O 484 [11] (P 15248) (D 448 484 (D 36 126 (P 15968)))) (P 15250)) (D 68 126 (D 68 463 (D 68 470 (U 58 448 (Ms [87,241,242,369,370,484] (O 226 [71] (B 482 (P 15968) (D 448 482 (D 482 506 (D 34 126 (Ms [158] (P 204722)))))) (D 226 506 (u 280 68))))))))) (D 204 463 (U 259 104 (B 68 (B 484 (B 356 (P 15250) (B 338 (P 15792) (D 338 470 (u 132 104)))) (D 448 484 (D 36 126 (B 326 (P 15792) (D 326 470 (u 144 259)))))) (D 68 126 (D 68 204 (U 58 448 (D 136 506 (Ms [370] (f 370)))))))))) (d 104 492)) (d 22 510)) (D 206 463 (u 257 104))))))) (d 104 509)) (u 17 104))))) (u 192 22)) (d 22 255))) (B 127 (O 224 [41,42,71] (O 232 [21,41,42,71] (O 238 [1,41,42,71] (O 191 [41,42,71] (O 24 [21,41,42] (O 28 [41,42] (Ms [124] (f 124)) (D 28 124 (U 96 15 (O 38 [1,21,51] (Ms [55,59,87,91,173,174,205,206,301,302,333,334] (O 144 [71] (Ms [436,440,468,472] (O 255 [71] (O 259 [71] (Ms [227,355,159,287] (O 258 [1,71] (Ms [157,158,285,286,391,395] (O 254 [1,71] (O 331 [21,51,71] (O 479 [51] (P 235044) (D 15 479 (D 28 479 (P 275364)))) (B 479 (P 235164) (d 28 479))) (d 96 254))) (U 258 28 (U 258 96 (U 258 124 (Ms [295,299,327,331,434,466] (O 479 [51] (P 235046) (d 258 479)))))))) (u 259 124)) (d 111 255))) (U 144 15 (U 144 96 (U 144 111 (D 28 159 (D 28 255 (Ms [181,182,185,186,213,214,217,218,279,283,295,299,327,331,397,398,403,412,508] (O 504 [21] (O 472 [21,51] (O 382 [1] (O 448 [51] (P 244) (U 448 15 (U 448 28 (D 131 463 (P 364))))) (D 28 382 (D 96 382 (D 124 382 (U 354 144 (U 258 144 (Ms [309,313,341,345,391,395,421,425,428,453,457,460] (O 448 [51] (P 7365) (U 448 15 (d 258 463)))))))))) (D 144 472 (U 328 131 (Ms [313,314,361,362] (O 382 [1] (P 964) (D 28 382 (D 124 382 (D 328 382 (U 354 144 (U 258 144 (P 7467))))))))))) (d 144 504)))))))))) (D 38 111 (Ms [59,87,171,173,199,206,230,233,299,301,327,334,358,361,436,472] (O 254 [71] (O 257 [71] (Ms [157,167,285,295,451,453] (B 479 (O 144 [71] (Ms [182,217,310,345,440,468] (O 255 [71] (O 259 [71] (P 235166) (u 259 124)) (d 38 255))) (U 144 15 (U 144 38 (U 144 73 (U 144 96 (U 144 111 (D 28 159 (D 28 255 (Ms [412,508] (B 500 (B 416 (P 1084) (U 416 15 (U 416 28 (U 416 73 (D 131 431 (P 531)))))) (d 144 500))))))))))) (d 28 479))) (U 257 124 (d 73 381))) (d 38 254)))))))) (D 24 124 (Ms [103,111] (O 192 [51,71] (Ms [241,242,369,370,436,468,488] (O 254 [1,71] (O 200 [51,71] (Ms [233,234,361,362,428,460] (O 335 [51,71] (O 327 [51,71] (O 258 [1,71] (Ms [229,230,357,358,395] (B 504 (B 495 (O 259 [71] (Ms [155,283,391] (O 255 [71] (P 194844) (d 100 255))) (U 259 24 (U 259 100 (U 259 124 (D 15 383 (Ms [151,419,451,377,378] (O 472 [51] (B 400 (B 508 (P 248) (D 24 508 (D 100 508 (D 124 508 (D 368 508 (U 384 15 (Ms [157,158,171,181,182,203,213,214,301,302,333,334,497,498] (O 300 [51] (P 161377) (d 300 508))))))))) (U 400 15 (U 400 100 (D 24 415 (D 259 415 (D 283 415 (Ms [179,211,309,310,341,342,425,426,457,458,481,482,435,467] (O 174 [1,51] (P 252) (D 132 174 (d 42 383)))))))))) (D 24 472 (U 448 15 (D 259 463 (Ms [484,508] (P 368)))))))))))) (d 100 495)) (D 24 504 (U 480 15 (d 100 495))))) (u 258 124)) (u 327 24)) (d 15 335))) (Ms [203,205,206,217,218,472,95,159,207,492] (O 129 [1] (Ms [171,229,230,395] (O 66 [1] (Ms [87,107,211,227,331,333,334,361,362,481,482] (O 510 [1] (B 255 (B 195 (P 33864) (U 195 24 (D 200 219 (U 19 100 (Ms [59,179,213,214,283,307,327,339,341,342,465,466,335] (O 86 [1] (P 31752) (D 86 119 (U 33 200 (P 72072))))))))) (D 15 255 (D 24 255 (D 100 255 (D 124 255 (D 200 255 (Ms [335,504] (B 508 (B 400 (P 250) (U 400 15 (U 400 100 (D 131 415 (D 155 415 (U 260 200 (Ms [440] (P 378)))))))) (d 200 508))))))))) (D 100 510 (D 124 510 (B 504 (B 464 (P 40570) (u 464 15)) (d 200 504)))))) (U 66 24 (Ms [335] (B 195 (B 255 (B 509 (P 74184) (D 24 509 (D 100 509 (D 124 509 (D 200 509 (U 409 66 (U 385 66 (U 309 66 (D 200 475 (P 194844)))))))))) (d 66 255)) (d 66 195)))))) (u 129 124)))) (D 24 254 (D 100 254 (D 124 254 (Ms [362,434,466] (B 495 (O 207 [51] (O 296 [51] (Ms [361,426,458] (B 383 (P 199886) (D 15 383 (D 24 383 (D 100 383 (D 124 383 (U 368 130 (Ms [391,419,451,377] (O 472 [51] (O 183 [51] (P 321) (P 441)) (D 24 472 (U 448 15 (D 130 463 (D 259 463 (Ms [492] (B 424 (P 371) (P 531)))))))))))))))) (U 296 130 (Ms [492] (B 383 (P 200606) (D 15 383 (D 24 383 (D 124 383 (D 296 383 (U 368 130 (B 400 (P 369) (u 400 100))))))))))) (d 15 207)) (d 130 495)))))))) (u 192 24))))) (d 15 191)) (B 96 (O 40 [21,51] (B 17 (B 18 (B 510 (O 63 [51] (O 44 [51] (O 104 [21] (Ms [124] (f 124)) (D 104 124 (D 104 238 (Ms [107,151,158,182,214,406] (O 191 [51] (B 255 (O 320 [51] (Ms [369,370,422,454] (O 468 [51] (O 464 [51] (B 500 (B 508 (O 172 [51] (P 972) (D 172 238 (U 66 20 (P 1092)))) (D 20 508 (D 104 508 (D 124 508 (U 384 15 (D 134 399 (U 265 20 (Ms [155,171,173,203,205,229,241,242,295,302,314,327,334,346] (O 34 [51] (P 10332) (D 34 238 (d 204 508))))))))))) (D 20 500 (U 480 15 (D 104 495 (D 134 495 (D 238 495 (U 361 20 (U 257 20 (Ms [433,465] (O 446 [51] (O 318 [51] (P 30367) (P 30373)) (d 134 446))))))))))) (U 464 15 (D 20 479 (D 134 479 (Ms [500] (B 508 (B 204 (P 1092) (D 204 238 (U 34 20 (U 34 345 (U 34 464 (P 10452)))))) (d 104 508))))))) (D 20 468 (U 448 15 (D 134 463 (U 329 20 (B 171 (B 383 (P 200484) (D 15 383 (D 20 383 (D 124 383 (D 329 383 (D 349 383 (U 368 134 (D 259 463 (U 34 448 (Ms [334,440] (B 264 (P 1395) (U 264 20 (U 264 34 (U 264 54 (U 264 134 (D 264 329 (D 264 363 (D 264 383 (Ms [504] (P 256)))))))))))))))))))) (u 171 20)))))))) (u 320 20)) (d 20 255)) (d 15 191)))))) (D 44 124 (u 80 15))) (D 15 63 (D 48 124 (D 76 238 (Ms [167,171,179,182,186,242,302,434] (B 255 (B 508 (B 320 (Ms [482] (O 504 [21] (O 152 [21] (O 472 [21] (P 318) (P 1038)) (B 468 (P 1038) (B 172 (P 1248) (D 172 238 (Ms [468] (f 468)))))) (D 48 504 (B 148 (B 468 (P 1038) (B 136 (B 172 (P 1248) (D 172 238 (Ms [468] (f 468)))) (u 136 48))) (Ms [157] (B 136 (Ms [221] (B 172 (P 1248) (D 172 238 (U 66 48 (U 66 148 (B 253 (P 5966) (D 48 253 (D 124 253 (D 148 253 (D 172 253 (P 1454))))))))))) (u 136 48))))))) (U 320 15 (U 320 48 (U 320 63 (D 76 335 (Ms [398] (B 431 (B 446 (P 36010) (d 48 446)) (d 15 431)))))))) (D 76 508 (D 124 508 (U 432 15 (D 162 447 (Ms [285] (f 285))))))) (d 48 255))))))) (D 238 510 (Ms [124] (f 124)))) (Ms [124] (f 124))) (Ms [124] (f 124))) (D 40 124 (D 40 238 (Ms [87,95] (B 223 (B 510 (B 255 (B 508 (B 368 (B 504 (B 132 (B 140 (Ms [158] (B 200 (P 492) (D 200 238 (Ms [436,488] (B 159 (B 156 (P 482) (B 144 (Ms [182] (B 432 (B 500 (P 1092) (D 84 500 (U 416 15 (D 38 431 (U 393 84 (D 156 477 (U 321 40 (P 26652)))))))) (U 432 15 (D 40 447 (D 156 447 (U 291 84 (U 291 200 (D 38 375 (U 337 40 (P 200)))))))))) (u 144 15))) (D 15 159 (u 144 40))))))) (D 140 238 (Ms [103] (B 144 (B 440 (B 432 (P 372) (U 432 15 (D 40 447 (B 158 (P 506) (D 140 158 (D 158 447 (U 18 40 (U 289 84 (U 289 198 (P 416)))))))))) (D 40 440 (U 400 15 (U 400 98 (D 140 415 (U 275 40 (P 1092))))))) (u 144 40))))) (U 132 40 (D 132 198 (D 132 238 (Ms [342,370,436,159] (B 416 (Ms [500] (B 200 (B 480 (B 488 (P 128) (D 40 488 (U 448 15 (D 66 463 (D 132 463 (D 198 463 (U 265 84 (B 201 (P 167402) (D 201 463 (U 262 40 (B 432 (P 1091) (U 432 15 (U 432 66 (D 262 447 (D 265 447 (D 302 447 (D 397 447 (U 185 66 (P 326))))))))))))))))))) (U 480 15 (D 66 495 (D 132 495 (D 172 495 (D 198 495 (D 238 495 (U 297 84 (U 257 84 (B 506 (P 9671) (D 66 506 (D 106 506 (D 480 506 (U 400 15 (P 41007))))))))))))))) (D 200 238 (Ms [409,374,382] (B 158 (P 31802) (D 132 158 (B 432 (B 440 (P 362) (D 40 440 (U 440 66 (U 400 15 (U 400 38 (D 26 506 (D 200 506 (D 158 415 (U 480 15 (U 257 66 (U 257 84 (U 257 124 (P 639))))))))))))) (U 432 15 (d 38 447))))))))) (U 416 84 (d 132 500)))))))) (D 40 504 (U 464 15 (D 84 479 (D 198 479 (B 144 (B 132 (B 74 (B 436 (P 1092) (B 138 (B 140 (Ms [158] (B 320 (B 460 (P 1217) (D 460 479 (U 19 40 (Ms [159] (B 192 (B 156 (P 854) (D 156 479 (B 191 (P 1230) (d 15 191)))) (u 192 15)))))) (u 320 40))) (D 140 238 (U 98 281 (Ms [436] (f 436))))) (u 138 84))) (D 74 238 (D 74 479 (U 164 281 (Ms [205] (B 221 (P 41412) (D 84 221 (d 137 445)))))))) (D 132 198 (U 132 281 (D 132 479 (Ms [484] (B 381 (P 41180) (d 84 381))))))) (u 144 40))))))) (U 368 15 (D 40 383 (D 84 383 (D 124 383 (Ms [504] (B 192 (B 488 (B 416 (B 200 (P 128) (D 200 238 (U 200 259 (B 144 (B 440 (P 362) (D 40 440 (U 400 15 (U 400 38 (D 259 415 (B 132 (P 1092) (u 132 40))))))) (u 144 40))))) (U 416 15 (U 416 84 (D 40 431 (D 259 431 (D 299 431 (D 172 238 (D 132 238 (D 66 343 (U 66 416 (B 152 (P 688) (U 152 66 (U 152 259 (P 1454)))))))))))))) (D 40 488 (U 448 15 (d 198 463)))) (u 192 15)))))))) (D 40 508 (D 84 508 (D 124 508 (U 384 15 (Ms [242] (B 26 (B 18 (Ms [158] (P 10214)) (U 18 384 (U 18 424 (B 74 (B 218 (P 6132) (D 18 218 (d 200 508))) (D 74 238 (d 164 508)))))) (U 26 384 (Ms [151] (P 5546)))))))))) (D 15 255 (D 40 255 (D 84 255 (D 124 255 (D 198 255 (D 238 255 (Ms [341,504] (B 478 (B 200 (B 506 (B 218 (B 474 (B 472 (P 5533) (B 463 (B 328 (B 320 (P 5537) (u 320 40)) (u 328 17)) (D 15 463 (u 448 17)))) (B 508 (B 132 (B 140 (P 493) (U 140 17 (D 140 238 (B 328 (B 320 (P 507) (u 320 40)) (u 328 131))))) (D 132 198 (D 132 238 (D 132 255 (D 66 474 (P 2721)))))) (D 84 508 (D 124 508 (D 240 508 (U 424 17 (U 384 15 (D 384 474 (D 90 255 (P 5537)))))))))) (D 218 255 (Ms [309,373,381] (B 277 (B 508 (B 488 (P 7143) (U 488 17 (D 40 488 (D 40 505 (D 240 505 (U 448 15 (U 265 84 (D 131 463 (P 20723))))))))) (D 40 508 (D 84 508 (D 124 508 (D 240 508 (U 424 17 (U 384 15 (P 5536)))))))) (D 17 277 (u 260 218)))))) (D 40 506 (D 240 506 (U 266 17 (U 266 84 (Ms [302,319] (B 415 (P 271880) (D 15 415 (D 131 415 (D 266 415 (D 283 415 (U 400 40 (D 400 466 (U 149 40 (U 132 40 (D 132 215 (D 132 255 (Ms [484,500] (P 843))))))))))))))))))) (U 200 17 (D 200 238 (D 200 255 (Ms [484,488,374] (B 508 (B 500 (B 493 (B 132 (P 41535) (U 132 17 (U 132 40 (U 132 57 (D 132 198 (D 132 215 (D 132 238 (D 132 255 (Ms [342,358,382] (B 505 (P 31985) (d 17 505))))))))))) (D 200 493 (Ms [373] (P 199754)))) (D 84 500 (D 240 500 (U 416 15 (U 416 17 (U 260 17 (U 260 40 (U 260 57 (U 260 131 (U 260 200 (U 260 217 (D 38 431 (Ms [342,335,382] (P 380)))))))))))))) (d 200 508))))))) (D 84 478 (D 198 478 (U 394 17 (Ms [286,397] (P 229834)))))))))))))) (d 198 510)) (d 15 223)))))) (u 96 15))) (O 40 [51] (O 22 [1] (B 20 (O 510 [1] (O 382 [1] (O 490 [1] (O 63 [51] (O 448 [51] (O 320 [51] (O 42 [1,51] (Ms [107] (O 494 [1] (B 384 (O 17 [1] (B 96 (B 383 (O 366 [1] (O 362 [1] (P 15841) (P 56161)) (B 361 (P 56161) (O 44 [51] (B 19 (P 55441) (U 19 232 (Ms [59,91,115,307,339,403] (O 58 [51] (P 6481) (P 6487))))) (D 44 124 (u 80 15))))) (D 15 383 (D 124 383 (U 259 232 (Ms [55,87,151,299,331,355,481,482,111] (O 129 [1] (Ms [155] (O 417 [1,51] (O 76 [51] (Ms [303,335] (O 366 [1] (B 492 (P 35150) (D 232 492 (D 260 383 (Ms [295,301,302,327,333,334,391,409,410,436,468] (O 98 [1] (Ms [357,358,497,498] (O 194 [1,51] (Ms [227,421,422,453,454] (O 66 [1,51] (P 162150) (D 66 123 (D 66 383 (P 162174))))) (U 194 260 (D 194 491 (D 297 383 (Ms [207] (P 30315))))))) (D 98 123 (Ms [124] (f 124)))))))) (d 366 383))) (D 76 124 (u 48 15))) (d 417 491))) (U 129 124 (d 232 253)))))))) (U 96 15 (D 96 124 (D 96 232 (Ms [55,59,87,91,151,157,158,167,179,181,182,199,211,213,214,283,299,301,302,313,314,331,333,334,345,346,412,440,472] (O 38 [1,51] (Ms [173,174,205,206] (O 54 [1,51] (B 383 (O 362 [1] (O 328 [51] (P 15865) (P 15889)) (D 96 362 (P 56185))) (D 15 383 (D 28 383 (D 96 383 (D 111 383 (D 124 383 (U 368 136 (U 355 136 (U 272 136 (U 259 136 (Ms [309,310,341,342,421,422,453,454] (O 254 [1] (P 16080) (d 28 254))))))))))))) (U 54 136 (D 28 190 (Ms [426] (B 85 (B 255 (P 16200) (d 15 255)) (U 85 162 (d 96 247)))))))) (d 38 111))))))) (U 17 232 (Ms [59,91,369,433,465] (B 96 (B 383 (B 365 (B 361 (P 56161) (B 26 (B 506 (O 58 [51] (B 378 (P 6481) (B 385 (B 491 (B 495 (O 417 [51] (P 35148) (P 35268)) (d 15 495)) (D 232 491 (u 259 124))) (u 385 124))) (B 378 (P 6487) (d 58 378))) (B 97 (Ms [361] (f 361)) (D 97 249 (D 97 361 (Ms [124] (f 124)))))) (Ms [124] (f 124)))) (B 507 (B 491 (B 379 (P 96481) (D 17 379 (B 26 (O 58 [51] (O 56 [51] (Ms [124] (f 124)) (D 56 124 (U 68 17 (D 68 365 (D 297 379 (P 5167)))))) (D 58 379 (D 321 365 (u 44 17)))) (D 26 379 (d 353 365))))) (D 232 491 (u 259 124))) (d 17 507))) (D 15 383 (D 17 383 (D 124 383 (U 259 232 (Ms [283,299,307,331,339,403,481,482,371] (B 401 (B 254 (B 400 (P 40054) (U 400 15 (D 17 415 (D 259 415 (Ms [405,409,440,472,373] (B 97 (Ms [357,361] (O 192 [51] (P 56280) (d 192 232))) (u 97 156))))))) (d 232 254)) (d 17 401)))))))) (U 96 15 (U 96 17 (D 96 124 (D 96 232 (D 96 249 (Ms [158,167,182,199,214,285,299,301,302,314,331,333,334,346,412,434,436,440,466,468,472] (B 508 (O 432 [51] (O 332 [51] (O 328 [51] (P 32879) (U 328 17 (P 32999))) (U 332 17 (D 28 349 (U 321 136 (B 296 (P 32999) (U 296 17 (B 38 (P 33113) (d 38 111)))))))) (U 432 15 (D 17 447 (D 136 447 (D 153 447 (B 254 (P 242) (d 28 254))))))) (d 28 508)))))))))))) (U 384 15 (U 384 124 (D 232 508 (Ms [285,286,405,406,412,425,426,436,457,458,468] (O 138 [1] (Ms [171,203] (B 495 (B 368 (O 80 [51] (Ms [369,370] (O 134 [1] (Ms [151] (O 296 [51] (O 174 [1,51] (P 5531) (P 5537)) (D 296 508 (Ms [301,302,307,331,333,334,428,440] (O 206 [1] (P 5537) (P 45857)))))) (D 134 399 (Ms [173] (P 45851))))) (u 80 15)) (U 368 15 (d 276 383))) (d 15 495))) (u 138 276))))))) (D 232 494 (Ms [302,334,303,335] (B 383 (B 384 (Ms [482,484] (B 96 (Ms [358] (B 18 (B 361 (B 365 (P 56161) (B 25 (O 57 [51] (B 505 (P 46801) (D 232 505 (Ms [55,87,151,283,285,313,345,355,369,370,410,419,421,434,436,451,453,466,468,481,287,311,343,407] (O 59 [51] (B 123 (P 96481) (B 26 (B 362 (O 58 [51] (P 6481) (D 58 123 (D 65 365 (D 65 505 (D 300 494 (P 6487)))))) (D 362 494 (U 132 123 (d 15 255)))) (D 26 123 (u 97 262)))) (P 96487))))) (U 57 262 (d 15 319))) (U 25 262 (D 15 287 (Ms [124] (f 124)))))) (O 44 [51] (Ms [111] (B 19 (P 55441) (U 19 232 (Ms [59,91,115,307,339,403] (O 58 [51] (B 378 (P 6481) (B 24 (Ms [286] (O 57 [51] (O 56 [51] (Ms [124] (f 124)) (u 56 262)) (U 57 262 (d 15 319)))) (D 24 378 (D 354 494 (U 140 19 (d 15 159)))))) (B 378 (P 6487) (d 58 378))))))) (D 44 124 (u 80 15)))) (U 18 232 (Ms [59,91,286,310,342,370,406,434,466] (O 418 [51] (B 365 (B 361 (P 75468) (U 361 18 (B 25 (Ms [287] (O 57 [51] (O 56 [51] (Ms [124] (f 124)) (D 56 124 (D 56 250 (D 68 494 (Ms [426] (f 426)))))) (u 57 262))) (U 25 262 (d 15 287))))) (u 365 18)) (D 418 494 (u 76 18))))))) (U 96 15 (D 96 124 (D 96 232 (U 96 262 (D 96 494 (Ms [59,91,157,167,181,199,213,299,301,313,331,333,345,440,472] (O 319 [51] (O 450 [51] (O 298 [51] (P 171508) (P 171532)) (u 450 28)) (d 15 319)))))))))) (u 384 124)) (d 124 383)))))) (Ms [362] (B 384 (B 17 (B 96 (B 383 (B 494 (B 366 (P 15847) (D 42 366 (B 18 (B 90 (B 506 (P 6487) (D 42 506 (D 232 506 (U 464 15 (D 324 479 (D 274 479 (B 493 (P 55441) (d 205 493)))))))) (Ms [124] (f 124))) (U 18 232 (d 42 250))))) (D 42 494 (D 232 494 (B 18 (B 378 (B 90 (P 6487) (B 24 (B 504 (P 5161) (D 232 504 (U 272 15 (D 262 287 (Ms [124] (f 124)))))) (D 24 90 (D 24 124 (D 66 494 (Ms [428] (f 428))))))) (d 42 378)) (U 18 232 (d 42 250)))))) (D 15 383 (D 42 383 (D 124 383 (U 259 232 (D 42 491 (Ms [482] (B 130 (B 365 (B 492 (P 75590) (D 232 492 (U 260 42 (D 260 341 (D 260 383 (B 24 (Ms [283] (B 57 (P 75592) (D 57 123 (U 57 260 (D 66 491 (B 196 (P 56985) (u 196 42))))))) (D 24 123 (D 24 124 (D 24 383 (U 24 449 (D 99 491 (Ms [433] (P 19414))))))))))))) (D 365 383 (U 18 232 (d 42 250)))) (U 130 124 (d 232 254)))))))))) (U 96 15 (D 96 124 (D 96 232 (D 42 111 (U 69 136 (Ms [55,472] (B 87 (B 383 (B 494 (B 86 (P 15889) (U 86 136 (D 28 222 (B 255 (B 506 (B 504 (P 5304) (D 136 504 (u 368 15))) (D 194 506 (u 312 69))) (d 15 255))))) (D 42 494 (D 96 494 (D 136 494 (D 232 494 (Ms [350,500] (B 351 (P 1332) (d 15 351)))))))) (D 15 383 (D 28 383 (D 42 383 (D 69 383 (D 96 383 (D 111 383 (D 124 383 (U 368 136 (U 355 136 (U 341 136 (U 272 136 (D 42 491 (B 294 (P 34266) (U 294 136 (D 42 430 (U 388 96 (P 1469)))))))))))))))))) (U 87 136 (d 15 223)))))))))) (U 17 42 (U 17 232 (Ms [433] (B 378 (B 383 (B 96 (B 506 (P 5161) (D 42 506 (D 232 506 (U 464 15 (D 17 479 (D 274 479 (B 76 (P 33095) (u 76 17)))))))) (U 96 15 (U 96 17 (D 96 124 (D 96 232 (D 96 249 (D 42 111 (U 69 136 (Ms [357,451,472] (B 464 (B 344 (P 45601) (Ms [493] (P 57601))) (U 464 15 (d 28 479)))))))))))) (D 17 383 (D 42 383 (D 59 383 (D 124 383 (U 259 232 (D 42 491 (B 160 (B 173 (P 79203) (B 83 (P 166680) (D 17 83 (u 66 173)))) (d 160 232))))))))) (d 42 378)))))) (U 384 15 (U 384 42 (U 384 124 (D 232 508 (U 276 42 (Ms [334,405] (B 447 (B 80 (B 259 (P 35290) (U 259 124 (U 259 232 (D 259 399 (D 15 383 (D 276 383 (D 318 383 (D 42 491 (U 65 140 (Ms [358,238,498] (B 194 (P 6135) (U 194 276 (D 384 470 (P 11181)))))))))))))) (u 80 15)) (d 42 447))))))))))) (U 320 15 (Ms [341,342] (B 383 (O 74 [1] (Ms [107] (O 494 [1] (O 17 [1] (Ms [87] (O 362 [1] (P 15847) (D 320 362 (P 56167)))) (U 17 232 (B 361 (P 56167) (D 320 361 (d 41 249))))) (D 232 494 (d 262 335)))) (D 74 335 (U 261 232 (Ms [458] (B 17 (B 19 (P 15127) (U 19 232 (D 74 251 (U 177 320 (B 24 (Ms [124] (f 124)) (D 24 124 (D 100 493 (P 1439)))))))) (Ms [124] (f 124))))))) (d 320 383))))) (U 448 15 (Ms [451,453,454,457,458,460,468] (B 383 (O 17 [1] (Ms [465,466] (B 96 (O 74 [1] (B 288 (O 362 [1] (O 366 [1] (P 15847) (P 56167)) (B 365 (P 56167) (B 76 (B 19 (P 15127) (U 19 232 (B 89 (P 46807) (D 89 251 (B 24 (B 504 (P 5167) (D 232 504 (D 448 504 (U 272 15 (D 56 124 (D 19 287 (D 268 365 (Ms [362] (f 362))))))))) (D 24 89 (D 65 365 (U 300 19 (d 15 319))))))))) (d 76 124)))) (U 288 15 (Ms [55,309,310,361,362,481,482,484] (B 44 (O 130 [1] (O 354 [1] (P 162154) (D 288 354 (P 167194))) (U 130 124 (d 232 254))) (D 44 124 (u 80 15)))))) (D 74 463 (Ms [91] (B 288 (B 361 (B 365 (P 56167) (B 19 (P 15127) (U 19 232 (U 19 448 (B 89 (P 46807) (D 89 251 (Ms [482] (B 238 (P 162150) (d 74 238))))))))) (B 492 (B 19 (P 55447) (U 19 232 (D 74 251 (B 129 (B 366 (P 35150) (D 74 366 (U 292 19 (B 24 (B 504 (P 5167) (D 232 504 (u 272 15))) (d 24 124))))) (u 129 124))))) (D 448 492 (D 44 124 (u 80 15))))) (U 288 15 (U 288 74 (Ms [285,481] (B 353 (B 97 (P 167215) (Ms [123] (B 80 (B 89 (P 58567) (U 89 288 (D 97 377 (Ms [124] (f 124))))) (u 80 15)))) (D 288 353 (B 265 (B 333 (B 349 (P 56180) (D 65 349 (B 84 (P 35024) (d 84 124)))) (D 333 463 (U 130 124 (d 232 254)))) (D 265 303 (Ms [124] (f 124))))))))))))) (U 96 15 (D 96 124 (D 96 232 (U 28 448 (D 136 463 (D 136 476 (B 296 (P 172) (Ms [302] (B 19 (P 15130) (U 19 232 (U 19 296 (P 1326)))))))))))))) (U 17 232 (U 17 448 (B 41 (B 88 (B 111 (B 37 (B 344 (P 45607) (B 28 (B 73 (B 288 (B 417 (P 46971) (B 69 (B 56 (Ms [124] (f 124)) (d 56 249)) (Ms [124] (f 124)))) (U 288 17 (B 349 (P 46973) (d 17 349)))) (d 73 249)) (D 28 124 (u 96 15)))) (U 37 448 (B 96 (B 255 (P 167190) (d 15 255)) (u 96 15)))) (D 15 111 (U 96 17 (D 96 124 (D 96 232 (U 28 448 (D 136 463 (D 136 476 (B 296 (P 172) (U 296 17 (B 260 (P 612) (u 260 17)))))))))))) (D 88 124 (D 88 249 (U 36 17 (U 36 448 (U 36 465 (D 161 501 (P 1450)))))))) (d 41 249))))) (D 124 383 (u 259 232)))))) (D 15 63 (D 48 124 (Ms [87] (B 384 (Ms [460] (O 494 [1] (B 383 (B 416 (O 366 [1] (O 362 [1] (P 15847) (P 56167)) (D 76 366 (Ms [314] (B 361 (P 56167) (B 26 (Ms [286] (B 506 (B 90 (P 6487) (B 192 (Ms [482] (B 264 (P 6498) (U 264 48 (D 264 361 (D 264 366 (B 351 (P 6620) (d 15 351))))))) (u 192 48))) (d 232 506))) (D 26 63 (Ms [361] (f 361)))))))) (U 416 15 (U 416 76 (D 232 492 (U 260 48 (D 260 431 (Ms [151,157,158,283,333,334,355,361,362,421,422,433,434,440,468] (O 42 [1] (Ms [301,302] (B 464 (P 970) (U 464 15 (D 76 479 (D 260 479 (O 38 [1] (B 295 (P 338) (D 260 295 (d 35 63))) (D 38 63 (U 38 464 (Ms [171] (f 171)))))))))) (d 42 63))))))))) (D 15 383 (D 48 383 (D 63 383 (D 76 383 (D 124 383 (U 259 232 (D 320 491 (Ms [91,103,151,199,285,286,301,302,341,342,397,398,451] (O 42 [1] (Ms [171] (f 171)) (d 42 63))))))))))) (D 76 494 (D 232 494 (U 262 48 (Ms [285] (B 383 (B 365 (B 361 (P 56167) (B 26 (B 378 (B 90 (P 6487) (B 192 (P 6618) (u 192 48))) (D 48 378 (D 330 494 (B 351 (B 320 (P 130) (u 320 63)) (d 15 351))))) (D 26 63 (Ms [484,237] (B 192 (B 284 (P 59904) (B 356 (P 55578) (u 356 26))) (u 192 48)))))) (D 76 365 (Ms [299] (B 356 (B 500 (B 212 (P 10730) (U 212 289 (D 48 501 (B 26 (P 10207) (d 26 63))))) (D 48 500 (D 452 494 (d 42 63)))) (d 356 365))))) (d 76 383)))))))) (U 384 63 (U 384 124 (D 232 508 (D 276 447 (Ms [171] (f 171))))))))))) (D 232 490 (u 258 124))) (D 124 382 (U 258 232 (Ms [434,466] (O 63 [51] (O 448 [51] (O 41 [51] (Ms [299,331] (B 96 (B 493 (B 365 (B 361 (P 56161) (B 17 (O 44 [51] (Ms [302,334] (B 19 (P 55441) (U 19 232 (Ms [59,91,115,283,307,339,403] (O 57 [51] (O 56 [51] (B 24 (Ms [124] (f 124)) (D 24 124 (D 24 251 (U 24 258 (D 24 382 (U 100 19 (Ms [155,182,214,405,440,472] (B 400 (Ms [433,465] (O 464 [51] (P 6071) (U 464 15 (D 19 479 (D 258 479 (D 282 479 (P 372))))))) (U 400 15 (U 400 100 (D 19 415 (D 24 415 (D 258 415 (D 282 415 (Ms [174,206,237,303,335,495] (P 355)))))))))))))))) (D 56 124 (U 56 258 (U 68 19 (P 45487))))) (D 57 251 (D 194 490 (D 296 361 (D 65 251 (Ms [186] (f 186))))))))))) (D 44 124 (u 80 15))) (Ms [361] (f 361)))) (B 25 (Ms [283] (O 57 [51] (B 17 (B 505 (P 46801) (D 232 505 (Ms [55,87,151,285,307,313,339,345,369,397,403,481,287] (O 59 [51] (B 123 (B 107 (P 96481) (B 26 (B 24 (Ms [155,157,158] (O 58 [51] (O 56 [51] (P 80761) (D 56 124 (D 68 365 (d 297 505)))) (D 58 382 (d 324 365)))) (d 24 505)) (D 26 382 (d 356 365)))) (Ms [421,453] (O 297 [51] (O 192 [51] (Ms [433,465,484] (O 296 [51] (P 96484) (D 296 365 (D 296 382 (D 296 490 (D 296 505 (U 69 258 (U 194 273 (Ms [468] (P 61924)))))))))) (d 192 232)) (d 297 505)))) (P 96487))))) (U 17 232 (U 17 258 (U 17 490 (Ms [107,369,433,465] (O 328 [51] (Ms [313,345] (O 35 [51] (Ms [103,171,203,227] (O 55 [51] (P 172105) (D 17 55 (D 38 382 (P 172129))))) (D 35 507 (B 87 (P 172129) (D 17 87 (D 70 382 (Ms [472] (f 472)))))))) (D 328 365 (D 328 490 (D 328 507 (U 37 258 (Ms [334] (P 36135)))))))))))) (U 57 258 (B 17 (B 505 (P 46807) (d 57 505)) (d 17 57))))) (U 25 258 (Ms [55,87,151,158] (O 312 [51] (O 296 [51] (O 192 [51] (P 40444) (d 192 232)) (D 296 365 (Ms [124] (f 124)))) (D 312 382 (u 70 25))))))) (D 232 493 (Ms [295,301,327,333,357,369,391,481,484] (B 17 (Ms [409] (B 25 (Ms [157,283] (O 57 [51] (B 361 (B 377 (P 46801) (B 507 (B 19 (Ms [55,87,151] (O 59 [51] (B 107 (P 96481) (O 297 [51] (O 296 [51] (O 192 [51] (P 96484) (d 192 232)) (D 296 490 (Ms [107] (f 107)))) (D 297 377 (u 80 15)))) (P 96487))) (U 19 232 (Ms [59,91,115,158,167,199,307,339,403,111,287] (O 297 [51] (B 353 (O 192 [51] (P 96618) (d 192 232)) (D 353 377 (D 353 493 (U 140 19 (d 15 159))))) (D 297 377 (u 80 15)))))) (d 258 507))) (D 361 493 (U 132 258 (Ms [55,87,173,205,397,405,421,436,453,468] (O 56 [51] (B 24 (P 45481) (D 24 124 (U 24 132 (U 24 258 (U 24 261 (D 24 382 (U 24 390 (D 100 493 (Ms [241,242,440,472,111,175,207,249] (O 423 [51] (O 428 [51] (P 355) (D 428 493 (u 65 24))) (U 423 24 (d 390 447)))))))))))) (d 56 124)))))) (U 57 258 (B 361 (P 46807) (D 361 493 (U 132 315 (D 15 447 (D 261 447 (B 44 (B 146 (P 6069) (d 146 186)) (D 44 124 (u 80 15))))))))))) (U 25 258 (Ms [55,87,151,158,412,413] (O 58 [51] (B 507 (B 123 (P 80761) (D 25 123 (U 98 261 (D 98 382 (D 98 490 (D 258 359 (Ms [171,173,174,186,203,205,206,218,361,370,397,398,433,436,465,468,399,414] (O 48 [51] (Ms [124] (f 124)) (u 48 15))))))))) (d 25 507)) (u 58 261)))))) (U 17 232 (U 17 258 (U 17 490 (Ms [107,285,309,341,361,405,425,433,457,465] (B 28 (Ms [286,159] (O 57 [51] (B 97 (B 353 (P 46921) (D 353 493 (U 140 275 (D 15 415 (d 400 507))))) (D 97 249 (Ms [124] (f 124)))) (d 17 57))) (d 28 124)))))))))) (U 96 15 (D 96 124 (D 96 232 (U 96 258 (D 96 382 (D 96 490 (Ms [167,182,199,214,301,333,421,433,436,440,453,465,468,472] (O 312 [51] (O 447 [51] (O 296 [51] (Ms [313,345] (O 58 [51] (P 5165) (D 58 382 (U 324 136 (P 613))))) (D 296 382 (D 296 490 (U 86 136 (P 5171))))) (D 15 447 (D 136 447 (D 258 447 (D 394 447 (P 40564)))))) (D 312 382 (d 70 111)))))))))))) (U 41 258 (B 96 (B 365 (B 493 (P 56167) (D 41 493 (D 232 493 (B 17 (B 377 (B 24 (P 45481) (D 24 124 (U 24 452 (D 100 493 (Ms [174,428] (B 175 (P 257) (D 15 175 (u 160 24)))))))) (d 41 377)) (U 17 232 (d 41 249)))))) (D 41 365 (D 324 382 (B 28 (B 24 (B 192 (P 40444) (u 192 41)) (d 24 58)) (d 28 124))))) (U 96 15 (D 96 124 (D 96 232 (D 96 382 (D 96 490 (D 41 111 (D 70 382 (U 70 136 (Ms [167,173,472,444,431] (B 447 (B 428 (P 610) (D 136 428 (D 292 382 (B 464 (P 5302) (U 464 15 (U 464 41 (D 28 479 (D 90 479 (D 136 479 (D 286 479 (D 136 505 (U 389 96 (P 695))))))))))))) (d 15 447)))))))))))))) (U 448 15 (D 448 490 (D 258 463 (D 42 382 (B 261 (B 327 (B 144 (B 365 (P 40994) (B 255 (B 70 (P 305720) (D 70 382 (D 70 463 (Ms [242] (B 114 (B 178 (P 6126) (P 313646)) (D 114 382 (U 114 393 (D 268 365 (D 258 507 (D 490 507 (D 97 249 (Ms [124] (f 124))))))))))))) (d 15 255))) (U 144 15 (U 144 42 (U 144 258 (Ms [428,472] (B 134 (B 140 (P 491) (D 140 159 (D 140 205 (U 140 258 (U 19 232 (U 19 448 (U 65 144 (Ms [307,476] (P 2517))))))))) (D 134 159 (Ms [124] (f 124))))))))) (D 258 327 (D 327 463 (U 69 42 (D 69 463 (D 136 232 (U 136 340 (D 136 490 (D 96 124 (D 96 382 (P 40492))))))))))) (u 261 232))))))) (D 15 63 (D 48 124 (D 48 382 (B 416 (B 349 (B 344 (P 40450) (D 344 382 (D 38 63 (U 25 258 (P 41780))))) (D 76 349 (U 273 232 (D 48 505 (P 56167))))) (u 416 76)))))))))) (D 124 510 (D 232 510 (Ms [391,395,398,426,458,399] (O 191 [51] (O 160 [51] (B 504 (O 320 [51] (Ms [481,484] (O 63 [51] (B 24 (Ms [410] (O 56 [51] (B 28 (O 440 [51] (O 444 [51] (O 189 [51] (O 445 [51] (P 40443) (P 40449)) (B 319 (B 296 (B 312 (P 40445) (B 477 (P 40449) (B 328 (P 40450) (D 328 477 (d 149 189))))) (D 296 510 (B 477 (P 40449) (B 344 (P 40450) (D 344 477 (d 133 189)))))) (d 15 319))) (D 444 510 (Ms [482] (B 319 (B 296 (B 381 (B 312 (P 40444) (U 312 66 (D 312 444 (B 221 (B 477 (P 40449) (D 132 477 (B 328 (P 40450) (D 328 345 (D 328 378 (Ms [124] (f 124))))))) (D 132 221 (U 89 386 (B 328 (P 40450) (D 328 378 (Ms [124] (f 124)))))))))) (D 124 381 (U 257 66 (U 257 232 (B 221 (P 40449) (B 328 (B 344 (P 40451) (D 344 381 (D 344 510 (U 37 66 (U 37 386 (P 81208)))))) (D 328 381 (Ms [124] (f 124))))))))) (U 296 66 (D 296 444 (D 296 510 (B 221 (B 477 (P 40449) (D 148 477 (P 40450))) (D 148 221 (U 73 278 (d 15 351)))))))) (d 15 319))))) (B 319 (B 296 (Ms [440] (f 440)) (D 296 440 (Ms [124] (f 124)))) (d 15 319))) (D 28 124 (U 28 386 (D 28 510 (U 96 15 (D 96 232 (U 96 278 (Ms [157,167,199,440,472] (O 55 [51] (O 319 [51] (O 53 [51] (O 317 [51] (O 445 [51] (O 296 [51] (O 312 [51] (P 40469) (P 40493)) (D 296 510 (B 309 (B 439 (B 436 (B 432 (B 501 (B 437 (P 40487) (B 180 (B 247 (P 40479) (d 96 247)) (D 180 437 (U 257 124 (d 296 381))))) (D 96 501 (P 156963))) (u 432 15)) (D 436 510 (D 74 111 (Ms [436] (f 436))))) (d 386 439)) (u 309 136)))) (D 28 445 (D 136 445 (B 312 (B 296 (B 328 (P 40468) (D 328 510 (Ms [331] (P 310568)))) (D 296 445 (U 149 96 (P 40481)))) (D 312 445 (D 312 510 (Ms [221] (P 40682)))))))) (D 28 317 (U 289 136 (P 288768)))) (U 53 136 (U 53 386 (D 28 189 (P 265272))))) (d 15 319)) (u 55 136)))))))))) (D 56 124 (U 56 386 (D 56 510 (B 476 (B 477 (B 221 (B 472 (P 40449) (D 472 510 (B 351 (B 349 (B 328 (Ms [472] (f 472)) (U 328 38 (D 328 472 (D 68 366 (U 144 15 (U 144 68 (P 230030))))))) (D 68 349 (U 281 38 (d 15 319)))) (d 15 351)))) (D 68 221 (B 351 (B 328 (Ms [472] (B 344 (P 40451) (B 136 (B 445 (P 40453) (D 153 445 (D 292 510 (B 412 (P 40457) (D 412 445 (D 412 510 (U 33 218 (U 33 454 (D 232 251 (Ms [218] (f 218))))))))))) (u 136 68)))) (D 328 510 (B 136 (Ms [218] (B 445 (P 40453) (D 153 445 (d 292 510)))) (u 136 68)))) (d 15 351)))) (D 68 477 (B 344 (B 328 (P 40450) (D 328 477 (D 328 510 (Ms [331,189,335] (P 310568))))) (D 344 477 (D 344 510 (U 133 56 (P 79198))))))) (D 68 476 (D 476 510 (D 408 510 (B 351 (B 381 (B 328 (P 40450) (D 328 476 (Ms [285] (B 287 (P 41180) (d 278 287))))) (D 56 381 (D 124 381 (U 325 34 (U 257 34 (U 257 232 (P 126598))))))) (d 15 351))))))))))) (D 24 124 (U 24 386 (D 24 510 (Ms [55,87,103,241,242,369,370,433,436,465,468,111,249,250] (O 53 [51] (O 444 [51] (O 445 [51] (O 189 [51] (P 40467) (P 40491)) (D 24 445 (B 312 (B 296 (B 328 (P 40468) (D 328 510 (B 245 (P 50522) (D 100 245 (U 145 328 (D 145 445 (D 24 473 (D 300 510 (P 40491))))))))) (D 296 445 (D 296 510 (Ms [299,303] (P 275364))))) (d 24 312)))) (D 24 444 (D 444 510 (B 319 (B 312 (B 296 (B 381 (B 328 (P 40468) (Ms [365] (B 367 (P 40690) (d 15 367)))) (D 24 381 (D 124 381 (U 257 66 (U 257 232 (P 40691)))))) (U 296 66 (D 296 444 (Ms [167,171,173,174,175,431] (P 162027))))) (d 24 312)) (d 15 319))))) (U 53 386 (D 278 439 (U 161 24 (Ms [229,175,253] (P 41568))))))))))) (D 15 63 (D 48 124 (D 48 510 (Ms [472] (B 221 (B 477 (P 40449) (D 76 477 (B 344 (P 40450) (D 344 477 (U 133 48 (Ms [497] (P 51254))))))) (D 76 221 (Ms [285] (B 351 (B 344 (P 40451) (B 264 (P 41781) (u 264 48))) (d 15 351))))))))))) (U 320 15 (D 320 510 (B 28 (B 56 (B 319 (B 440 (B 24 (B 296 (B 312 (B 445 (B 317 (P 40445) (B 476 (B 88 (B 472 (B 477 (B 221 (P 40449) (B 415 (B 280 (B 412 (B 408 (P 40462) (D 408 510 (B 85 (B 84 (B 87 (P 40492) (B 53 (B 52 (B 48 (Ms [124] (f 124)) (u 48 15)) (d 52 124)) (d 53 317))) (d 84 124)) (D 85 221 (u 136 102))))) (D 412 510 (B 85 (B 84 (B 344 (B 87 (P 40492) (P 206682)) (d 320 344)) (d 84 124)) (D 85 221 (u 136 98))))) (D 280 317 (U 37 386 (P 44643)))) (d 15 415))) (D 320 477 (B 408 (B 280 (P 40462) (D 280 317 (D 280 477 (D 280 510 (U 37 320 (U 37 386 (Ms [237] (P 75731)))))))) (D 408 477 (d 69 335))))) (D 320 472 (D 472 510 (B 415 (P 40462) (d 15 415))))) (D 88 124 (U 88 386 (D 36 190 (D 36 317 (U 36 320 (B 415 (B 412 (P 40462) (D 412 510 (U 98 281 (D 88 379 (D 320 379 (P 81241)))))) (d 15 415)))))))) (D 320 476 (D 476 510 (Ms [124] (f 124)))))) (B 476 (B 88 (B 472 (B 221 (P 40449) (B 285 (B 280 (P 40458) (D 280 445 (U 165 320 (B 55 (B 52 (B 48 (Ms [124] (f 124)) (u 48 15)) (d 52 124)) (U 55 320 (D 278 375 (u 97 386))))))) (d 285 445))) (D 320 472 (D 472 510 (B 285 (P 40458) (d 285 445))))) (D 88 124 (U 88 386 (U 36 320 (D 36 445 (P 40458)))))) (D 320 476 (D 476 510 (Ms [124] (f 124)))))) (D 312 510 (B 476 (B 477 (B 88 (B 472 (B 221 (P 40449) (B 415 (B 412 (B 285 (P 40463) (B 156 (B 152 (B 136 (B 445 (P 40456) (d 285 445)) (d 136 190)) (u 152 320)) (d 156 221))) (D 412 510 (B 85 (B 84 (B 87 (P 40493) (B 52 (B 48 (Ms [124] (f 124)) (u 48 15)) (d 52 124))) (d 84 124)) (D 85 221 (u 136 98))))) (d 15 415))) (D 320 472 (D 472 510 (D 152 510 (Ms [436,492] (B 415 (B 413 (B 445 (B 285 (P 40462) (B 151 (B 407 (B 149 (P 40530) (U 149 320 (B 55 (B 48 (Ms [124] (f 124)) (u 48 15)) (D 38 55 (u 17 198))))) (d 386 407)) (U 151 320 (D 198 471 (d 273 285))))) (D 152 445 (D 312 445 (P 40733)))) (D 152 413 (D 261 335 (d 74 510)))) (d 15 415))))))) (D 88 124 (D 88 510 (U 36 320 (Ms [345] (B 381 (B 500 (P 41404) (d 500 510)) (d 36 381))))))) (D 320 477 (P 40462))) (D 320 476 (D 476 510 (Ms [124] (f 124))))))) (D 296 510 (Ms [285,412,436] (B 415 (B 445 (B 408 (B 413 (P 40462) (B 472 (B 88 (P 40449) (D 88 124 (U 88 386 (P 44763)))) (D 320 472 (D 152 413 (D 261 335 (d 74 510)))))) (D 408 510 (B 88 (B 477 (B 476 (B 221 (P 40449) (B 85 (B 84 (P 40493) (d 84 124)) (D 85 221 (u 136 102)))) (d 320 476)) (D 408 477 (u 69 296))) (D 88 124 (d 36 102))))) (D 296 445 (U 149 320 (B 472 (B 408 (P 40463) (D 408 445 (U 37 386 (P 40449)))) (D 320 472 (D 152 445 (D 152 510 (P 41178)))))))) (d 15 415))))) (D 24 124 (D 24 190 (U 24 320 (U 24 386 (D 24 510 (Ms [55,87,436] (B 53 (B 445 (B 296 (B 317 (P 40469) (D 24 317 (B 439 (P 121567) (d 293 439)))) (D 296 510 (B 317 (P 41285) (d 296 317)))) (D 24 445 (P 121570))) (U 53 320 (U 53 386 (D 100 373 (D 278 439 (U 273 232 (U 161 320 (P 40497))))))))))))))) (D 440 510 (D 70 335 (Ms [440] (f 440))))) (d 15 319)) (d 56 124)) (d 28 124))))) (d 504 510)) (d 160 232)) (d 15 191)))))) (d 20 124)) (U 22 232 (D 124 254 (Ms [151,158,182,214,406,434,466,482] (O 320 [51] (Ms [310,342] (O 450 [51] (O 48 [51] (O 448 [51] (Ms [440,472] (B 498 (B 509 (O 180 [51] (O 322 [51] (O 189 [51] (B 500 (P 10959) (O 56 [51] (B 24 (Ms [124] (f 124)) (D 24 124 (U 24 130 (D 100 500 (U 400 15 (D 22 415 (D 130 415 (D 154 415 (U 393 100 (P 6039)))))))))) (D 56 124 (U 56 130 (D 68 500 (U 432 15 (D 22 447 (D 186 447 (U 425 68 (P 5943)))))))))) (B 500 (P 10983) (B 88 (B 24 (P 5943) (D 24 124 (U 24 130 (D 24 189 (D 100 500 (U 400 15 (D 22 415 (D 24 415 (D 154 415 (U 393 100 (D 165 493 (U 328 22 (U 328 130 (D 24 350 (P 622))))))))))))))) (D 88 124 (U 88 130 (D 36 189 (D 36 500 (U 464 15 (D 22 479 (D 130 479 (D 153 479 (U 457 36 (P 1570))))))))))))) (Ms [362,370] (B 221 (B 500 (P 10983) (B 24 (B 88 (P 5943) (D 88 124 (U 88 130 (U 36 322 (D 36 500 (U 464 15 (D 22 479 (D 88 479 (D 218 479 (U 457 36 (P 478))))))))))) (D 24 124 (U 24 130 (D 24 254 (U 24 322 (D 100 500 (U 400 15 (D 22 415 (D 130 415 (D 24 415 (D 154 415 (U 393 100 (P 4443)))))))))))))) (B 383 (B 374 (B 114 (P 10969) (D 114 254 (D 140 221 (U 140 322 (D 130 462 (P 16009)))))) (d 22 374)) (d 124 383))))) (D 180 254 (B 504 (B 290 (B 221 (P 6159) (B 24 (B 56 (Ms [124] (f 124)) (D 56 124 (U 56 130 (D 68 221 (B 354 (P 5961) (U 354 153 (D 74 507 (D 130 507 (D 186 507 (D 232 507 (U 433 68 (U 321 22 (P 687))))))))))))) (D 24 124 (U 24 130 (B 464 (P 6039) (U 464 15 (d 130 479))))))) (B 189 (B 24 (B 56 (Ms [124] (f 124)) (D 56 124 (U 56 130 (U 68 290 (B 157 (P 5961) (U 157 290 (d 15 447))))))) (D 24 124 (U 24 130 (D 24 254 (U 24 290 (B 464 (P 6039) (U 464 15 (D 24 479 (D 154 479 (Ms [500] (P 441))))))))))) (d 180 189))) (D 232 504 (U 272 15 (U 272 74 (U 272 130 (D 22 287 (U 265 180 (B 479 (P 5889) (d 15 479))))))))))) (D 124 509 (D 232 509 (U 385 22 (Ms [241,395,397,419,425,433,451,457,465,484,235] (B 490 (O 458 [51] (O 55 [51] (O 290 [51] (Ms [355] (O 306 [51] (P 6743) (P 6863))) (Ms [362] (B 338 (P 6863) (B 468 (P 7075) (D 468 509 (U 41 22 (d 15 63))))))) (D 22 55 (U 33 130 (D 33 509 (Ms [157,213,175] (B 42 (P 208560) (U 42 277 (d 15 319)))))))) (D 130 458 (U 328 22 (D 328 509 (B 319 (B 444 (P 4441) (D 444 509 (Ms [181] (f 181)))) (d 15 319)))))) (d 130 490))))))) (D 130 498 (U 368 15 (D 22 383 (D 124 383 (U 361 130 (Ms [103,307,339,391,395,403,419,451] (B 140 (Ms [399] (O 33 [51] (Ms [55,87] (B 156 (O 212 [51] (P 24565) (D 212 254 (U 212 259 (D 42 491 (P 29605))))) (D 156 254 (U 156 259 (Ms [361] (f 361)))))) (U 33 22 (D 33 361 (D 33 383 (D 33 491 (B 68 (P 393) (D 68 124 (U 68 130 (D 68 254 (U 68 259 (D 68 350 (P 5427))))))))))))) (d 140 254)))))))))) (U 448 15 (U 448 22 (D 130 463 (D 130 470 (B 509 (B 290 (B 221 (P 10983) (B 44 (B 504 (B 173 (P 6081) (B 383 (B 354 (B 370 (P 10972) (B 24 (B 88 (P 40450) (D 88 124 (D 88 221 (d 36 173)))) (D 24 124 (Ms [370] (f 370))))) (B 76 (B 68 (P 11185) (D 68 124 (u 56 448))) (d 76 124))) (d 15 383))) (D 232 504 (D 448 504 (U 272 15 (D 272 340 (U 56 130 (D 22 287 (D 68 221 (D 68 463 (P 4333)))))))))) (d 44 124))) (B 265 (B 287 (P 75723) (d 22 287)) (U 265 22 (U 265 130 (D 265 333 (D 15 287 (D 68 124 (U 68 290 (U 272 232 (P 4333)))))))))) (d 124 509))))))) (U 48 15 (D 48 124 (U 48 130 (D 48 254 (D 22 63 (U 41 130 (Ms [157,468,472,484,504] (B 509 (B 464 (B 152 (P 40572) (D 152 254 (Ms [221] (B 492 (P 41894) (D 76 492 (D 232 492 (U 416 15 (U 416 22 (U 260 41 (U 260 48 (U 260 152 (P 259)))))))))))) (U 464 15 (U 464 41 (D 76 479 (D 130 479 (D 206 479 (Ms [500] (B 164 (P 4637) (D 164 254 (U 164 273 (D 90 479 (P 525)))))))))))) (d 41 509)))))))))) (d 130 450))) (U 320 15 (U 320 22 (U 320 130 (Ms [205] (B 495 (B 41 (B 76 (Ms [206] (B 33 (B 400 (P 21989) (U 400 15 (D 22 415 (D 130 415 (Ms [173,440,490,504] (B 74 (B 48 (P 5417) (d 48 124)) (D 74 335 (U 261 232 (d 320 493))))))))) (U 33 22 (U 33 342 (U 33 450 (B 100 (Ms [124] (f 124)) (D 100 124 (U 100 130 (D 100 254 (D 100 375 (U 24 320 (U 24 450 (U 24 483 (B 140 (P 11353) (D 140 254 (U 140 275 (U 140 320 (D 114 375 (D 114 507 (D 15 415 (D 130 415 (D 261 335 (U 400 100 (P 3125)))))))))))))))))))))))) (D 76 124 (U 48 15 (d 22 63)))) (U 41 22 (U 41 130 (U 41 320 (U 41 342 (U 41 450 (D 15 63 (D 15 383 (D 124 383 (D 48 124 (U 48 130 (D 48 254 (U 48 450 (U 259 48 (Ms [237,249] (B 241 (P 94382) (D 48 241 (D 193 491 (Ms [430] (P 31852)))))))))))))))))))) (d 15 495))))))))))) (D 40 124 (D 40 232 (U 192 15 (Ms [87,103,167,213,214,468] (B 255 (O 254 [1] (B 479 (B 351 (B 327 (O 258 [1] (Ms [331,341,342,355,395,419] (B 259 (Ms [299,451] (B 152 (P 235164) (Ms [155,157,158,185,186,217,218,397,398,409,410,440,472,63] (B 495 (B 164 (Ms [181,182,436] (B 431 (O 173 [1] (P 189684) (D 40 173 (D 133 207 (P 189686)))) (D 15 431 (D 40 431 (U 416 84 (D 192 500 (Ms [179,425,426,428,481,482] (O 73 [1] (P 194724) (D 73 207 (d 134 391)))))))))) (Ms [55,151,173,174,179,229,230,405,406,421,422,428,433,434,484,191] (O 73 [1] (Ms [333,334] (B 67 (B 323 (P 235020) (U 323 40 (U 323 152 (U 323 164 (D 192 475 (D 192 487 (U 283 164 (D 15 447 (D 40 447 (Ms [444,497,498,500] (O 90 [1] (P 20886) (u 90 164)))))))))))) (u 67 152))) (u 73 164)))) (d 15 495))))) (U 259 40 (U 259 84 (U 259 124 (U 259 192 (U 259 232 (D 15 383 (O 37 [1] (Ms [55,229,230,63] (O 101 [1] (B 152 (P 194210) (U 152 259 (Ms [157,158,185,186,217,218,397,398,440,472,497,498] (O 394 [1] (P 39845) (U 394 84 (D 394 411 (D 192 478 (Ms [286] (f 286))))))))) (D 101 383 (U 282 192 (B 400 (P 20166) (U 400 15 (U 400 40 (U 400 101 (D 400 474 (D 259 415 (D 282 415 (D 84 501 (P 131))))))))))))) (U 37 192 (D 37 383 (Ms [497] (B 17 (B 501 (P 75580) (d 37 501)) (Ms [346] (f 346))))))))))))))) (U 258 84 (U 258 124 (U 258 192 (B 152 (P 235166) (U 152 258 (P 203208))))))) (U 327 40 (d 15 367))) (d 15 351)) (D 84 479 (D 207 479 (Ms [395] (f 395))))) (d 40 254)) (d 15 255)))))))) (U 224 15 (Ms [227,229,230,233,234] (O 40 [21,51] (O 17 [1] (Ms [241,242] (O 44 [51] (Ms [124] (f 124)) (D 44 124 (D 44 239 (U 80 15 (O 34 [1] (Ms [55,59,103,107,355] (O 25 [1,21] (Ms [157,158,285,286] (B 384 (Ms [428] (O 490 [1,21] (O 106 [1,21] (O 482 [1] (O 507 [21] (O 57 [1,21] (P 95904) (P 96624)) (D 80 507 (D 195 507 (D 224 507 (O 250 [1] (P 6624) (d 224 250)))))) (D 224 482 (U 258 44 (U 258 80 (U 258 124 (Ms [179,279,283,309,313,333,357,361,433] (O 54 [21] (O 456 [21] (P 15864) (P 16584)) (D 54 382 (B 250 (P 6744) (d 224 250)))))))))) (D 106 239 (B 507 (B 481 (P 96624) (D 224 481 (U 257 106 (U 257 124 (Ms [358] (B 510 (P 16681) (d 224 510))))))) (D 80 507 (D 106 507 (D 195 507 (D 224 507 (U 401 44 (P 214107))))))))) (D 224 490 (U 266 80 (B 53 (B 383 (P 173545) (d 44 383)) (U 53 266 (D 15 319 (U 304 195 (D 80 499 (Ms [419] (f 419))))))))))) (U 384 15 (U 384 44 (U 384 80 (U 384 95 (U 384 124 (D 195 479 (Ms [151,155,167,171,179,181,182,185,186,205,206,279,283,295,299,307,309,310,313,314,327,331,333,334,357,358,361,362,405,406,409,410,481,482] (O 138 [1,21] (Ms [213,214,217,218] (O 250 [1,21] (B 304 (P 5592) (U 304 15 (U 304 195 (D 304 508 (D 44 319 (D 284 319 (D 80 499 (D 384 499 (O 490 [1,21] (P 6660) (D 224 490 (d 266 399))))))))))) (d 224 250))) (U 138 80 (D 138 239 (D 138 399 (D 138 479 (U 101 384 (P 24992)))))))))))))))) (D 25 95 (U 25 224 (D 70 239 (B 384 (B 507 (B 481 (B 58 (P 96624) (B 129 (B 385 (P 96654) (U 385 44 (U 385 58 (U 385 70 (U 385 124 (D 169 429 (D 25 443 (D 169 443 (D 25 509 (D 224 509 (U 260 58 (U 418 80 (Ms [440] (P 123)))))))))))))) (u 129 44))) (D 224 481 (U 257 44 (U 257 70 (U 257 80 (U 257 124 (D 25 381 (Ms [366] (B 328 (P 48157) (D 328 381 (P 54915))))))))))) (D 25 507 (D 80 507 (D 169 507 (D 195 507 (D 224 507 (D 249 507 (U 338 44 (U 258 44 (P 6485)))))))))) (U 384 15 (U 384 25 (U 384 44 (U 384 70 (U 384 95 (U 384 124 (D 195 479 (P 22858)))))))))))))) (U 34 80 (D 34 239 (Ms [174,302,357,361,482] (O 21 [21] (Ms [55,59,285] (O 136 [21] (Ms [205] (f 205)) (U 136 34 (U 136 80 (U 136 114 (D 136 205 (D 136 239 (D 224 250 (Ms [459] (B 475 (B 507 (P 103080) (D 26 507 (D 80 507 (D 170 507 (D 195 507 (D 224 507 (D 250 507 (U 337 44 (U 257 44 (P 46805)))))))))) (d 26 475))))))))))) (D 21 95 (Ms [205] (f 205))))))))))))) (Ms [124] (f 124))) (D 40 124 (D 40 239 (Ms [488,95] (O 17 [1] (Ms [55,241,242] (O 510 [1] (B 19 (Ms [59,279] (B 424 (O 222 [1] (B 492 (B 204 (P 15170) (D 204 239 (U 35 84 (Ms [107,171,181,182,299,309,310] (O 66 [1] (Ms [199] (f 199)) (U 66 40 (D 66 119 (D 66 199 (D 66 239 (B 489 (B 73 (P 56210) (D 73 239 (Ms [190] (B 508 (P 1476) (d 84 508))))) (D 40 489 (D 224 489 (U 265 84 (Ms [217] (P 46260))))))))))))))) (D 40 492 (D 224 492 (Ms [285,286,301,302,309,310,349,350] (O 66 [1] (Ms [91,115,333,334,339] (O 74 [1] (Ms [217,218,331] (O 202 [1] (P 15890) (D 202 239 (P 56210)))) (Ms [199] (f 199)))) (U 66 40 (D 66 199 (D 66 239 (U 66 268 (Ms [436,482] (B 418 (B 290 (P 16020) (U 290 84 (U 290 133 (D 66 374 (P 11303))))) (U 418 84 (d 66 502))))))))))))) (D 84 222 (D 138 239 (B 204 (B 492 (P 55490) (D 40 492 (D 224 492 (Ms [472] (B 119 (B 245 (B 216 (P 40592) (d 216 222)) (d 84 245)) (d 101 119)))))) (d 204 222))))) (D 40 424 (U 424 84 (U 384 15 (U 384 84 (D 224 508 (Ms [155,157,158,179,181,182,283,295,307,309,310,333,334,345,346,403,481,482] (B 140 (O 222 [1] (B 204 (B 479 (P 15135) (d 15 479)) (D 204 239 (U 35 284 (d 40 319)))) (D 84 222 (D 138 399 (Ms [199] (f 199))))) (D 140 399 (Ms [199] (f 199)))))))))))) (U 19 40 (U 19 224 (Ms [157,158,285,286,309,310] (O 114 [1] (O 66 [1] (Ms [199] (f 199)) (U 66 40 (D 66 199 (D 66 239 (D 66 243 (Ms [221] (B 485 (B 481 (P 57050) (D 224 481 (U 257 66 (U 257 84 (U 257 124 (P 51384)))))) (d 133 485)))))))) (D 114 243 (u 129 84))))))) (D 40 510 (D 84 510 (D 124 510 (D 224 510 (B 504 (B 221 (B 472 (B 456 (B 216 (B 477 (P 40449) (D 84 477 (B 320 (B 360 (B 328 (Ms [460] (B 344 (P 40450) (D 344 477 (D 344 510 (D 133 199 (D 133 239 (D 166 239 (U 66 393 (D 66 470 (D 66 510 (B 333 (P 40703) (D 73 333 (D 333 477 (U 260 40 (U 260 66 (U 260 106 (U 260 224 (D 260 286 (D 260 477 (U 144 15 (P 41770))))))))))))))))))))) (D 328 477 (U 149 40 (B 152 (P 40456) (Ms [286] (f 286)))))) (d 40 360)) (D 320 470 (Ms [286] (f 286)))))) (D 216 510 (B 351 (B 320 (B 477 (B 349 (B 328 (P 40451) (D 328 510 (Ms [465] (B 159 (B 189 (B 444 (B 445 (B 157 (P 40453) (B 53 (B 119 (B 375 (B 373 (B 368 (P 151920) (u 368 15)) (D 84 373 (U 289 216 (d 40 505)))) (d 84 375)) (D 84 119 (u 35 216))) (U 53 386 (D 294 439 (u 145 40))))) (D 40 445 (P 40457))) (D 444 510 (D 66 199 (U 133 328 (Ms [182] (f 182)))))) (D 40 189 (u 149 328))) (D 15 159 (u 144 40)))))) (D 84 349 (U 265 224 (D 40 489 (Ms [460] (P 40794)))))) (D 216 477 (U 261 224 (Ms [286] (f 286))))) (D 320 470 (Ms [286] (f 286)))) (d 15 351)))) (D 456 510 (B 351 (B 349 (B 320 (B 381 (P 40450) (D 124 381 (Ms [286] (f 286)))) (u 320 40)) (D 84 349 (U 265 54 (d 40 319)))) (d 15 351)))) (D 472 510 (D 38 239 (B 351 (B 349 (B 320 (B 328 (Ms [472] (f 472)) (U 328 38 (D 328 472 (D 40 366 (U 144 15 (U 144 40 (Ms [459,489] (B 484 (P 41638) (D 224 484 (D 484 510 (U 260 184 (U 260 201 (D 260 326 (D 26 159 (P 41769))))))))))))))) (D 320 470 (D 320 472 (Ms [286] (f 286))))) (D 84 349 (U 265 38 (d 15 303)))) (d 15 351))))) (D 84 221 (D 137 239 (D 102 510 (B 351 (B 320 (B 328 (P 40451) (D 328 510 (B 444 (B 445 (P 40453) (D 137 445 (D 408 445 (U 37 328 (U 37 386 (D 40 365 (P 40684))))))) (d 40 444)))) (D 320 470 (Ms [286] (f 286)))) (d 15 351)))))) (d 504 510)))))))) (U 17 40 (U 17 224 (B 384 (Ms [468] (B 509 (B 73 (B 417 (B 489 (P 56328) (D 40 489 (D 224 489 (U 265 84 (D 17 349 (B 383 (P 46249) (d 40 383))))))) (U 417 84 (D 17 501 (D 224 501 (D 241 501 (U 277 40 (B 504 (B 440 (P 45720) (D 40 440 (U 400 15 (D 400 501 (D 260 415 (D 277 415 (U 138 84 (P 208344)))))))) (D 40 504 (D 464 501 (Ms [199] (f 199))))))))))) (D 73 239 (U 166 17 (Ms [457] (B 461 (B 50 (B 393 (P 57780) (U 393 84 (D 17 477 (D 73 477 (U 404 40 (B 510 (P 38123) (d 460 510))))))) (U 50 73 (D 50 183 (D 17 123 (D 57 123 (U 133 40 (Ms [406,500] (B 464 (B 501 (P 50642) (D 17 501 (D 84 501 (D 133 501 (D 224 501 (D 241 501 (U 417 66 (U 368 15 (U 277 40 (U 260 40 (U 260 50 (D 224 483 (D 84 383 (P 10322)))))))))))))) (U 464 15 (d 73 479)))))))))) (D 73 461 (U 388 57 (Ms [199] (f 199))))))))) (D 17 509 (D 40 509 (D 57 509 (D 84 509 (D 124 509 (D 224 509 (D 241 509 (B 73 (B 201 (P 167091) (D 201 239 (D 201 509 (U 38 17 (U 38 385 (Ms [357] (B 375 (P 126608) (D 38 375 (D 55 375 (D 308 375 (U 337 40 (D 337 469 (U 320 15 (U 320 40 (U 67 40 (P 364)))))))))))))))) (Ms [199] (f 199)))))))))))) (U 384 15 (U 384 40 (U 384 57 (U 384 84 (U 384 124 (D 224 508 (Ms [333,334] (B 266 (B 434 (B 178 (P 26141) (B 66 (Ms [199] (f 199)) (D 66 199 (d 133 399)))) (D 384 434 (Ms [318,374] (B 503 (P 34048) (d 50 503))))) (U 266 17 (U 266 84 (U 266 241 (D 266 399 (D 284 350 (D 40 507 (D 384 507 (D 424 507 (P 49186)))))))))))))))))))))))))))) (d 124 127)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def cert_9_5 : Cert := (O 120 [1,2,3,4,51,52,53] (O 124 [1,2,3,4,51,52,53] (O 98 [1,2,3,4,51,52,53] (Ms [239,247,251,253,254,367,375,379,381,382,431,439,443,445,446,463,471,475,477,478] (O 96 [51,52,53] (Ms [231,235,237,238,243,245,246,249,250,252,359,363,365,366,371,373,374,377,378,380,423,427,429,430,435,437,438,441,442,444,455,459,461,462,467,469,470,473,474,476] (O 127 [51,52,53] (O 35 [1,2,3,4,51,52,53] (O 92 [1,2,3,4,51,52,53] (Ms [111,119,123,125,126,175,183,187,189,190,207,215,219,221,222,303,311,315,317,318,335,343,347,349,350,399,407,411,413,414,495,503,507,509,510] (O 33 [1,2,3,4,51,52,53] (Ms [494] (P 23043)) (O 255 [61,62] (O 144 [11,12,13,61,62] (Ms [508] (P 2520)) (u 144 33)) (d 33 255)))) (O 132 [21,22,52,53] (Ms [189,190,317,318,413,414] (O 34 [1,52,53] (Ms [175,183,187,303,311,315,399,407,411] (O 510 [1] (B 447 (B 508 (P 2641) (D 92 508 (u 416 31))) (D 31 447 (U 416 92 (Ms [483,485,486,489,490,497,498] (O 154 [1,21,22,52,53] (Ms [125,126,221,222,349,350] (O 72 [21,22] (Ms [111] (P 7584)) (d 72 92))) (d 154 447)))))) (D 92 510 (P 42961)))) (U 34 92 (O 255 [71] (B 510 (P 23910) (d 34 510)) (d 92 255))))) (O 272 [31,53] (Ms [317,318] (O 34 [1,53] (Ms [187,303,311,315,411] (B 447 (O 510 [1] (B 508 (P 2761) (D 92 508 (u 416 31))) (d 132 510)) (d 132 447))) (u 34 132))) (u 272 132)))) (O 68 [21,22,61,62] (O 255 [61,62] (O 154 [1,21,22,61,62] (O 74 [1,21,22,61,62] (Ms [207,215,219,335,343,347,399,407,411] (O 506 [1,21,22] (O 222 [1,61,62] (O 510 [1] (B 479 (P 8425) (D 31 479 (U 448 35 (O 111 [21,22,61,62] (P 23163) (D 35 111 (d 76 479)))))) (P 48745)) (B 510 (B 479 (P 8545) (D 31 479 (D 222 479 (U 448 35 (D 257 483 (Ms [125,189,318] (O 426 [21,22,61] (P 8427) (P 6597)))))))) (d 222 510))) (B 479 (O 222 [61,62] (P 13465) (P 13585)) (D 31 479 (U 448 35 (D 448 506 (Ms [125,126,189,190,317,318] (O 111 [31,61,62] (P 123504) (D 35 111 (d 76 479)))))))))) (O 36 [22] (B 126 (O 506 [22] (B 510 (B 119 (P 7608) (D 35 119 (Ms [222,350] (O 130 [71] (P 7614) (u 130 84))))) (D 74 510 (B 92 (O 240 [22,71] (O 504 [22] (B 416 (B 125 (O 248 [22,71] (P 40368) (D 248 510 (P 40369))) (P 83208)) (u 416 31)) (d 504 510)) (d 240 510)) (u 92 35)))) (D 74 506 (B 119 (P 17664) (D 35 119 (Ms [222,350] (B 54 (P 13320) (D 54 119 (U 65 432 (O 244 [71] (P 10110) (d 84 244)))))))))) (D 74 126 (Ms [311] (P 301230)))) (u 36 74))) (O 69 [62] (B 506 (O 111 [31,62] (O 280 [62] (B 510 (O 126 [62] (P 8281) (P 9720)) (D 154 510 (O 76 [31,62] (B 504 (O 496 [31] (O 432 [31,62] (O 77 [31,62] (B 376 (P 40378) (D 376 510 (Ms [187,222,414] (O 492 [31] (O 416 [62] (O 493 [31] (P 40379) (D 356 493 (Ms [221] (P 40394)))) (u 416 31)) (d 356 492))))) (B 376 (P 40424) (D 376 510 (Ms [221] (P 40394))))) (D 432 510 (P 123504))) (d 496 510)) (d 504 510)) (u 76 35)))) (U 280 35 (B 510 (P 9720) (D 154 510 (D 280 510 (B 376 (B 504 (O 496 [31] (O 240 [31] (O 269 [31] (P 40424) (P 40544)) (D 240 510 (P 123745))) (d 496 510)) (d 504 510)) (d 280 376))))))) (D 35 111 (Ms [222] (B 495 (P 190470) (d 111 495))))) (D 154 506 (u 352 31))) (u 69 154))) (d 35 255)) (u 68 35))) (d 31 127))) (U 96 31 (Ms [423,427,429,430,435,437,438,441,442,444,455,459,461,462,467,469,470,473,474,476] (O 38 [1,2,3,4,51] (O 46 [1,2,3,4,51] (Ms [175,183,187,189,190,207,215,219,221,222,303,311,315,317,318,335,343,347,349,350] (O 129 [1,2,3,4,71] (Ms [483,485,486,489,490,492,497,498,500,504] (O 510 [1,2,3,4] (P 33120) (P 73440))) (U 129 96 (B 510 (P 38160) (P 73440))))) (d 46 127)) (D 38 127 (Ms [249,377] (O 129 [3,4,71] (O 175 [3,4,71] (O 84 [3,4,11] (Ms [207,215,222,335,343,350] (O 510 [3,4] (P 33144) (D 38 510 (P 154200)))) (D 84 127 (Ms [235,363,489] (O 510 [3] (O 350 [3,71] (P 33168) (D 84 350 (P 38208))) (D 38 510 (D 84 510 (P 262808))))))) (D 38 175 (U 137 96 (O 76 [3,11] (Ms [215,222,335] (O 510 [3] (O 350 [3] (P 33168) (P 154254)) (D 96 510 (P 199614)))) (D 76 127 (B 350 (B 510 (P 33150) (D 38 510 (D 76 510 (D 96 510 (P 83156))))) (D 76 350 (U 274 233 (D 51 507 (U 456 38 (d 96 494))))))))))) (u 129 38))))))))) (O 111 [2,3,4] (B 127 (O 255 [71] (O 510 [2,3,4] (O 152 [2,3,4,71] (O 222 [2,3,4,51,71] (O 144 [2,3,4,71] (O 78 [2,3,4,51] (Ms [231,235,238,243,246,250,359,363,366,371,374,378] (O 254 [2,3,4,71] (O 164 [2,3,4,51,71] (Ms [253,381] (O 36 [2,3,4,51] (Ms [189,221,317,349] (O 88 [2,3,4,51] (P 31322) (P 31442))) (Ms [423,430,438] (O 56 [3,4] (P 31442) (P 151610))))) (O 336 [3,4] (O 80 [3,4] (O 40 [3,4] (P 32066) (P 32786)) (U 80 164 (P 32786))) (U 336 164 (O 40 [3] (P 32888) (U 40 336 (P 2258)))))) (D 98 254 (O 160 [51] (O 447 [51] (O 336 [21,22,51] (Ms [380,381] (O 320 [51] (O 161 [51] (P 33121) (P 33841)) (U 320 31 (U 320 156 (B 193 (P 33841) (O 440 [21,22] (P 5473) (P 9721))))))) (B 161 (P 33127) (U 161 336 (B 288 (P 33841) (d 288 497))))) (d 156 447)) (u 160 31))))) (O 33 [4] (O 254 [4,71] (O 478 [4] (O 392 [21] (B 384 (O 80 [4] (O 414 [4] (P 23400) (P 184320)) (B 399 (P 184320) (U 399 80 (d 78 479)))) (U 384 31 (U 384 78 (U 384 98 (Ms [231,235,243,246,250,359,363,371,374,378] (O 156 [4,71] (P 31107) (u 156 98))))))) (U 392 98 (O 414 [4] (O 80 [4] (P 23406) (P 184326)) (d 392 414)))) (D 78 478 (U 400 98 (B 65 (O 54 [21] (P 28440) (P 28446)) (U 65 400 (Ms [231,235,359,363,461] (O 141 [71] (P 222864) (u 141 98)))))))) (D 78 254 (D 98 254 (Ms [189] (B 320 (Ms [359,363,374,378] (O 328 [21] (O 470 [21] (P 23931) (P 24051)) (U 328 176 (P 24051)))) (U 320 31 (d 78 351))))))) (u 33 78))) (U 144 98 (Ms [231,235,238] (O 33 [2,3,51] (O 78 [2,3,51] (Ms [359,363,366] (O 478 [2,3,51] (O 382 [2,3] (O 414 [2,3] (O 282 [2,3] (P 23161) (P 23281)) (D 144 414 (P 103681))) (D 98 382 (O 411 [21] (P 103681) (P 144001)))) (d 144 478))) (u 78 144)) (u 33 144))))) (B 33 (O 78 [21,22] (O 400 [21,22] (O 272 [21,22] (O 68 [21,22] (B 384 (O 282 [21,22] (B 382 (P 23161) (D 98 382 (Ms [317] (O 266 [21,22] (O 144 [21,22] (P 23165) (d 144 222)) (d 266 382))))) (B 382 (P 23281) (d 98 382))) (U 384 31 (U 384 98 (Ms [231,235,243,359,363,366,371,374,378] (O 506 [21,22] (O 141 [21,22] (Ms [189] (O 208 [21,22] (P 81877) (d 208 222))) (D 141 415 (B 284 (Ms [349] (P 6397)) (U 284 98 (d 274 382))))) (d 98 506)))))) (D 68 222 (Ms [366,374,378] (B 382 (B 384 (Ms [461,469] (O 278 [31] (P 23281) (P 23401))) (U 384 31 (d 154 415))) (d 68 382))))) (U 272 98 (Ms [359,363,366] (B 382 (B 270 (P 23401) (Ms [318,444] (O 68 [21] (P 23167) (u 68 272)))) (d 272 382))))) (U 400 98 (O 68 [21] (O 264 [21] (B 382 (O 282 [21] (P 23167) (P 23287)) (D 98 382 (Ms [317] (O 266 [21] (B 49 (P 163825) (B 80 (P 83209) (d 80 382))) (d 266 382))))) (U 264 98 (B 382 (B 278 (P 23287) (B 80 (P 23407) (u 80 264))) (d 264 382)))) (D 68 222 (U 68 400 (B 382 (B 278 (P 23287) (P 23407)) (d 68 382))))))) (D 78 222 (U 144 98 (Ms [231,235] (O 264 [21] (O 392 [21] (B 382 (P 23401) (D 78 382 (D 98 382 (Ms [317,437,441,444] (O 262 [21] (P 23405) (u 262 144)))))) (U 392 98 (B 382 (P 23407) (D 78 382 (D 98 382 (B 72 (P 23291) (d 72 78))))))) (u 264 144)))))) (u 33 222))) (U 152 98 (O 33 [2,51] (O 478 [2,51] (O 76 [2,31,51] (B 384 (O 78 [2,31,51] (O 414 [2] (P 23184) (P 103704)) (B 414 (P 23208) (P 103704))) (U 384 31 (U 384 98 (D 152 415 (Ms [175,183,207,215,237,245,315,317,318,347,349,350,377,380] (O 336 [31,51] (Ms [365,373] (O 141 [31] (O 274 [31] (P 6289) (d 274 415)) (U 141 98 (D 141 415 (P 7009))))) (Ms [343] (P 29569)))))))) (B 384 (B 414 (B 86 (P 23208) (P 23280)) (D 152 414 (B 75 (P 103704) (B 81 (P 103728) (U 81 262 (P 104064)))))) (U 384 31 (U 384 76 (U 384 98 (D 152 415 (Ms [335] (B 48 (P 6436) (u 48 76))))))))) (d 152 478)) (u 33 152)))) (d 98 510)) (d 31 255)) (d 31 127)) (d 98 111))) (O 176 [21,22,51,71] (O 44 [21,22,51] (O 40 [21,22,51] (O 192 [51,71] (Ms [444,476] (O 191 [51,71] (O 46 [1,21,22,51] (O 190 [1,51,71] (O 254 [1,71] (O 255 [71] (O 510 [1] (O 464 [21,22,51] (O 144 [21,22,71] (O 448 [51] (O 496 [21,22] (O 504 [21,22] (O 240 [21,22,71] (B 508 (P 26) (D 124 508 (U 384 31 (O 42 [1,21,22,51] (Ms [111,119,123] (O 186 [1,21,22,51,71] (O 250 [1,21,22,71] (P 5066) (P 5068)) (P 5090))) (U 42 384 (Ms [250] (P 5186))))))) (B 508 (P 28) (D 124 508 (D 240 508 (U 384 31 (D 268 415 (Ms [497,498] (O 207 [51] (P 240300) (P 280620))))))))) (O 240 [31,71] (P 746) (d 240 504))) (B 508 (O 232 [21,71] (P 146) (P 148)) (d 496 508))) (U 448 31 (Ms [455,459,461,462,467,469,470,473,474,492,500,504] (B 508 (O 496 [21,22] (O 240 [21,22,71] (P 50) (P 52)) (d 448 496)) (d 124 508))))) (B 508 (B 496 (O 448 [51] (O 504 [21] (B 368 (P 28) (O 488 [21] (O 232 [21] (P 146) (P 866)) (B 228 (P 866) (B 260 (P 868) (u 260 144))))) (D 144 504 (P 748))) (U 448 31 (D 144 479 (Ms [467,469,470,473,474] (O 504 [21] (B 368 (P 52) (O 488 [21] (O 232 [21] (P 170) (P 890)) (d 448 488))) (d 448 504)))))) (D 144 496 (u 352 31))) (d 124 508))) (O 144 [71] (B 508 (O 504 [21] (B 416 (P 50) (U 416 31 (Ms [423,427,429,430,435,437,438,441,442] (O 206 [1,71] (O 207 [71] (P 60) (P 66)) (P 40380))))) (d 464 504)) (d 464 508)) (d 144 464))) (D 124 510 (Ms [430,438,442,462,470,474] (O 504 [21,22] (O 496 [21,22] (O 464 [21,22,51] (O 144 [21,22,71] (Ms [414] (O 240 [21,22,71] (P 40346) (D 240 510 (P 40348)))) (D 144 510 (B 368 (P 40348) (D 368 510 (Ms [246,250,414,498] (O 440 [21,51] (O 445 [51] (P 40349) (P 40373)) (d 144 440))))))) (d 464 510)) (d 496 510)) (d 504 510))))) (D 31 255 (D 124 255 (Ms [231,235,237,238,243,245,246,249,250,365,366,373,374,377,378] (O 142 [1,21,22] (O 132 [21,22] (Ms [175,183,187,207,215,219] (O 314 [1,21,22,51] (O 368 [21,22] (O 446 [1,51] (P 30961) (P 30963)) (U 368 131 (D 224 499 (O 446 [1,51] (P 30985) (P 30987))))) (O 368 [31] (B 478 (P 30963) (P 31681)) (B 478 (P 30987) (P 31705))))) (D 132 255 (Ms [423,427,435,455,459,467] (O 368 [31] (O 310 [1,31,51] (O 446 [1,51] (P 31681) (P 31683)) (B 478 (P 31683) (P 32401))) (U 368 131 (U 368 132 (D 224 499 (D 224 500 (U 275 132 (O 452 [51] (P 1588) (d 132 452))))))))))) (d 142 255)))))) (D 124 254 (O 240 [21,22] (O 448 [51] (O 464 [21,22,51] (O 496 [21,22] (O 504 [21,22] (B 509 (P 40346) (D 124 509 (Ms [429,437,441,461,469,473] (O 440 [21,22,51] (P 27) (D 440 509 (U 69 130 (P 51))))))) (B 509 (P 41066) (d 504 509))) (B 509 (P 40466) (d 496 509))) (B 509 (O 504 [21] (P 40370) (d 464 504)) (d 464 509))) (U 448 31 (d 130 479))) (d 240 254)))) (O 144 [21,22] (B 510 (O 496 [21,22] (B 255 (B 416 (O 504 [21,22] (B 508 (O 432 [21,22] (O 240 [21,22] (P 50) (P 170)) (O 232 [21] (P 170) (P 890))) (D 124 508 (U 384 31 (O 432 [21,22] (O 74 [21,22] (O 240 [21,22] (O 218 [21,22] (P 5090) (P 10130)) (D 240 508 (D 268 415 (Ms [350,469,473,497,498] (O 218 [21] (P 5210) (P 10250)))))) (U 74 384 (B 232 (P 5210) (D 232 508 (U 276 74 (D 276 415 (Ms [461,473,489] (O 69 [22] (P 8162) (U 69 384 (P 10756)))))))))) (d 384 432))))) (O 432 [31] (O 240 [31] (P 770) (D 240 504 (P 1490))) (d 432 504))) (U 416 31 (D 190 447 (U 257 124 (Ms [423,427,429,435,437,441,492,500,504] (O 368 [21,22] (O 464 [21,22] (P 28) (P 148)) (d 368 381))))))) (D 31 255 (D 124 255 (D 190 255 (Ms [231,235,237,243,245,249,365,366,373,374,377,378,461,469,473,381] (B 384 (Ms [423,427,435,455,459,467] (O 368 [21,22] (O 432 [21,22] (O 504 [21,22] (O 505 [21,22] (P 45409) (D 65 505 (P 50449))) (D 224 504 (U 280 65 (P 41092)))) (U 432 65 (D 224 497 (P 45529)))) (U 368 131 (D 65 499 (D 224 499 (O 504 [21] (O 424 [21] (P 45529) (U 424 65 (D 224 489 (P 50569)))) (d 368 504))))))) (U 384 31 (U 384 65 (U 384 124 (D 131 415 (U 284 65 (O 261 [21,22] (O 234 [21,22] (P 36520) (d 224 234)) (d 261 349))))))))))))) (B 255 (B 508 (B 416 (O 232 [21] (O 424 [21] (P 170) (P 890)) (B 420 (P 890) (B 251 (B 260 (P 878) (d 260 420)) (d 232 251)))) (d 416 496)) (d 496 508)) (D 31 255 (D 190 255 (D 224 496 (u 272 65)))))) (d 190 510)) (d 144 190))) (O 255 [71] (O 254 [71] (B 416 (B 508 (O 144 [71] (B 510 (O 504 [21] (O 222 [71] (O 240 [71] (B 496 (B 432 (P 50) (O 136 [21,71] (O 232 [21,71] (O 488 [21] (O 86 [21] (P 170) (P 890)) (B 90 (P 890) (O 140 [71] (P 1802) (P 1804)))) (B 86 (P 172) (B 484 (P 890) (B 140 (P 1826) (P 1828))))) (B 86 (B 488 (B 360 (P 172) (B 472 (B 479 (B 478 (P 173) (D 136 478 (B 268 (B 112 (B 335 (P 108) (B 318 (P 102) (d 46 318))) (d 112 124)) (d 268 478)))) (D 31 479 (U 448 46 (D 136 494 (D 360 494 (D 134 479 (B 381 (P 11709) (d 345 381)))))))) (d 136 472))) (D 136 488 (u 352 31))) (u 86 136)))) (O 152 [21,71] (O 70 [21] (O 71 [21] (P 362) (P 1082)) (Ms [238,366] (B 75 (P 1082) (Ms [123,474] (B 424 (O 136 [71] (O 232 [71] (P 170) (P 172)) (U 136 70 (B 360 (P 172) (B 479 (B 478 (P 173) (d 70 478)) (d 75 479))))) (U 424 70 (D 46 494 (d 448 496)))))))) (B 71 (B 70 (P 364) (u 70 152)) (u 71 152)))) (P 52)) (B 496 (B 432 (B 368 (P 52) (B 224 (B 239 (O 232 [21] (P 62) (P 782)) (D 46 239 (Ms [497] (B 509 (B 189 (P 40346) (B 77 (P 40370) (D 77 239 (Ms [498] (B 33 (O 167 [21] (P 285126) (d 162 167)) (u 33 222)))))) (d 124 509))))) (u 224 31))) (B 112 (B 175 (O 136 [21] (B 140 (P 78) (D 140 222 (Ms [498] (O 167 [21] (O 472 [21] (P 312) (P 1032)) (B 468 (P 1032) (B 456 (P 276) (B 264 (P 172) (d 264 456)))))))) (P 798)) (D 46 175 (U 129 124 (B 448 (B 317 (P 40348) (B 268 (O 264 [21] (P 102) (u 264 129)) (D 268 317 (d 49 253)))) (U 448 31 (d 129 479)))))) (d 112 124))) (O 70 [21] (O 280 [21] (O 71 [21] (P 364) (P 1084)) (B 75 (P 1084) (Ms [347] (B 346 (P 1398) (D 280 346 (d 66 75)))))) (D 70 222 (B 276 (B 75 (P 1084) (B 239 (P 3386) (d 70 239))) (B 203 (B 239 (P 3386) (d 70 239)) (U 203 276 (D 31 479 (d 448 496))))))))) (B 432 (O 240 [71] (O 222 [71] (P 770) (P 772)) (D 240 504 (B 350 (P 772) (D 264 350 (B 479 (B 400 (B 468 (P 771) (B 448 (B 356 (P 868) (B 132 (P 890) (u 132 264))) (u 448 31))) (D 400 504 (d 104 124))) (d 86 479)))))) (d 432 504))) (D 46 510 (D 124 510 (Ms [430,438,442,462,470,474] (O 504 [21] (O 253 [71] (O 221 [71] (B 77 (P 40370) (U 77 386 (O 140 [71] (Ms [238,366,429] (B 112 (O 136 [21,71] (P 40404) (D 136 463 (D 136 510 (P 40428)))) (d 112 124))) (d 140 463)))) (B 77 (P 40372) (d 77 221))) (D 124 253 (U 129 46 (B 77 (B 349 (P 40372) (B 463 (B 492 (O 488 [21] (B 460 (P 40391) (D 460 510 (U 50 129 (Ms [366,498] (O 232 [21] (B 224 (P 40383) (u 224 31)) (d 232 253)))))) (d 488 510)) (d 492 510)) (d 386 463))) (d 77 253))))) (d 464 504)))))) (U 144 46 (B 510 (B 496 (B 432 (O 504 [21] (B 350 (B 368 (P 52) (O 472 [21] (B 479 (B 478 (P 53) (D 144 478 (O 167 [21] (B 239 (O 232 [21] (P 314) (P 1034)) (D 46 239 (Ms [497,498] (O 74 [21] (O 90 [21] (P 5088) (D 90 478 (P 988))) (d 74 239))))) (B 134 (B 207 (P 552) (B 214 (P 558) (D 144 214 (d 70 478)))) (d 134 167))))) (D 31 479 (D 144 479 (U 448 46 (Ms [467,469,470,473,474] (B 206 (O 232 [21] (P 62) (D 232 494 (D 262 335 (P 782)))) (d 206 494))))))) (d 144 472))) (O 86 [21] (O 488 [21] (O 424 [21] (O 232 [21] (P 170) (P 890)) (B 228 (P 890) (B 264 (B 448 (P 148) (U 448 31 (d 144 479))) (u 264 144)))) (B 239 (B 167 (P 314) (B 70 (B 71 (P 386) (U 71 144 (B 134 (B 206 (P 552) (B 228 (B 420 (P 890) (B 468 (P 1034) (d 144 468))) (B 260 (B 448 (P 868) (d 448 488)) (u 260 144)))) (d 134 190)))) (D 70 350 (U 280 167 (d 31 447))))) (D 46 239 (B 452 (P 791) (P 890))))) (D 86 350 (u 264 144)))) (D 144 504 (B 350 (P 772) (B 86 (P 1490) (D 86 350 (u 264 144)))))) (d 144 432)) (D 144 496 (u 352 31))) (d 190 510)))) (D 124 508 (U 384 31 (U 384 46 (O 488 [21] (O 456 [21] (O 232 [21,71] (O 183 [21,71] (O 182 [21,71] (P 15156) (P 15162)) (B 50 (P 10226) (D 50 183 (U 50 384 (D 133 415 (Ms [250] (P 5568))))))) (D 232 508 (D 276 415 (B 183 (P 279902) (B 50 (P 10226) (D 50 183 (U 50 384 (D 133 415 (P 5143))))))))) (d 384 456)) (d 488 508)))))) (U 416 31 (d 46 447))) (d 46 254)) (d 46 255))) (d 31 191))) (U 192 31 (Ms [444] (O 135 [21,22] (B 508 (O 504 [21,22] (O 134 [1,21,22] (O 174 [1,21,22] (O 510 [1] (O 175 [21,22] (O 167 [21,22] (O 190 [1] (P 528) (P 40848)) (O 190 [1] (P 1248) (P 41568))) (P 534)) (D 124 510 (D 192 510 (O 432 [21,22] (O 496 [21,22] (O 464 [21,22] (O 45 [21,22] (O 440 [21,22] (B 445 (B 189 (P 40347) (O 431 [21,22] (O 272 [21,22] (P 40360) (u 272 192)) (d 386 431))) (O 175 [21,22] (P 40361) (P 40481))) (D 440 510 (D 70 223 (Ms [249,411,473] (B 189 (O 240 [31] (O 175 [31] (P 40356) (P 40476)) (d 192 240)) (d 153 189)))))) (U 45 192 (U 45 386 (B 272 (B 381 (B 368 (B 349 (P 40372) (B 460 (P 40391) (D 192 460 (d 268 431)))) (D 368 510 (D 142 223 (D 142 431 (U 81 386 (U 289 192 (D 192 467 (P 69940)))))))) (d 45 381)) (u 272 45))))) (D 192 464 (D 464 510 (D 272 510 (Ms [399,407,411,485,489] (B 77 (O 104 [21] (B 352 (O 360 [21] (B 493 (B 367 (B 365 (P 40379) (B 460 (P 40391) (D 192 460 (D 268 365 (U 97 386 (d 192 483)))))) (D 46 367 (B 333 (B 460 (B 461 (P 40391) (D 321 461 (D 140 223 (U 140 272 (D 140 510 (P 40492)))))) (D 192 460 (d 268 367))) (d 321 333)))) (D 192 493 (P 192240))) (D 360 510 (D 150 223 (U 73 272 (U 73 386 (D 192 459 (Ms [381] (P 41212)))))))) (u 352 31)) (d 104 124)) (d 77 223))))))) (d 192 496)) (D 432 510 (d 78 223)))))) (B 510 (O 183 [21] (P 534) (P 1254)) (d 174 510))) (D 134 223 (Ms [430,438] (O 174 [31] (B 190 (B 510 (O 171 [31] (O 175 [31] (P 1248) (D 134 175 (U 41 192 (P 1968)))) (P 1974)) (d 124 510)) (d 134 190)) (d 134 174))))) (d 192 504)) (d 124 508)) (d 135 223))))) (d 40 124)) (D 44 124 (Ms [476] (O 136 [21,71] (O 254 [1,71] (O 255 [71] (O 510 [1] (O 190 [1,71] (B 448 (Ms [492] (O 191 [71] (B 508 (O 504 [21] (O 54 [1,21] (O 232 [21,71] (O 488 [21] (O 456 [21] (P 146) (P 866)) (B 452 (P 866) (B 39 (O 152 [71] (P 266) (P 268)) (U 39 80 (O 50 [1] (O 182 [1,71] (P 1692) (P 1698)) (D 50 119 (U 50 452 (D 80 502 (Ms [237,249,365,377,473] (O 181 [71] (P 42012) (P 42018))))))))))) (P 148)) (O 228 [71] (B 484 (B 452 (P 866) (O 232 [71] (B 488 (P 40466) (O 152 [71] (P 40586) (P 40588))) (P 40468))) (O 148 [71] (Ms [246,374] (B 43 (P 986) (U 43 80 (O 186 [71] (P 1716) (P 1722))))) (B 43 (P 988) (u 43 148)))) (P 868))) (D 80 504 (O 58 [1] (O 228 [71] (B 484 (B 452 (P 866) (O 160 [71] (O 182 [1,71] (O 183 [71] (O 54 [1] (P 1476) (P 41796)) (O 54 [1] (P 1482) (D 54 183 (u 129 80)))) (B 311 (P 1482) (B 352 (P 1474) (u 352 31)))) (u 160 31))) (B 43 (O 148 [71] (P 986) (P 988)) (U 43 80 (O 50 [1] (O 186 [1,71] (P 1716) (P 1722)) (D 50 123 (Ms [237,365,446] (O 185 [71] (P 42036) (P 42042)))))))) (P 868)) (O 160 [71] (O 183 [71] (O 182 [71] (P 1476) (P 1482)) (B 310 (P 1482) (B 460 (P 1758) (B 228 (P 41186) (P 41188))))) (u 160 31))))) (D 44 508 (D 80 508 (D 124 508 (U 384 31 (O 142 [1,71] (O 175 [71] (O 138 [1,21,71] (Ms [207,335,485,486,489,490] (O 186 [1,21,71] (O 442 [1,21] (P 5119) (P 10159)) (P 5143))) (U 138 80 (D 138 415 (B 442 (P 9538) (d 138 442))))) (u 175 80)) (D 142 415 (u 273 44)))))))) (D 31 191 (D 44 191 (U 160 80 (O 57 [1,21] (O 356 [21] (O 313 [1,21] (O 315 [21] (P 256884) (P 261924)) (P 256886)) (U 356 147 (D 80 503 (D 160 503 (D 240 503 (Ms [500] (O 310 [1] (P 10108) (D 310 503 (U 193 44 (D 160 237 (P 50428))))))))))) (D 57 191 (U 134 80 (B 193 (B 221 (P 69126) (D 80 221 (D 141 191 (Ms [374] (B 203 (P 28824) (B 78 (Ms [238] (P 31694)) (U 78 160 (d 44 238)))))))) (U 193 44 (D 160 237 (P 290886)))))))))))) (U 448 31 (U 448 44 (D 80 479 (Ms [469,470,473,474] (O 246 [1,21,71] (O 240 [71] (O 232 [21,71] (O 54 [1,21] (O 247 [21,71] (O 119 [21] (P 152) (D 80 119 (U 39 448 (P 872)))) (D 80 247 (P 154))) (U 54 448 (B 119 (P 40472) (d 54 119)))) (d 232 492)) (D 80 240 (d 160 492))) (d 80 246))))))) (D 44 190 (O 247 [21] (B 240 (B 508 (O 360 [21] (O 135 [21] (O 504 [21] (P 512) (D 80 504 (P 1232))) (U 135 80 (D 146 215 (B 500 (P 1232) (D 80 500 (B 181 (P 42248) (B 280 (P 43694) (U 280 135 (D 31 415 (u 384 44)))))))))) (U 360 146 (D 80 506 (B 139 (B 500 (P 1232) (D 80 500 (B 160 (B 224 (P 1640) (u 224 31)) (u 160 31)))) (U 139 80 (D 146 219 (B 276 (P 3398) (U 276 139 (D 31 415 (u 384 44)))))))))) (D 44 508 (D 80 508 (D 124 508 (U 384 31 (D 146 415 (U 269 80 (Ms [245,249] (O 218 [21] (O 309 [21] (P 9778) (P 14818)) (d 80 218)))))))))) (D 80 240 (u 160 31))) (d 146 247)))) (D 44 510 (D 80 510 (D 124 510 (Ms [461] (O 239 [71] (O 224 [71] (O 504 [21] (O 160 [71] (O 240 [71] (O 232 [21,71] (O 237 [71] (B 77 (B 111 (B 432 (P 40376) (D 432 510 (Ms [222,350,497,463] (O 173 [71] (O 488 [21] (O 141 [71] (B 493 (P 40401) (D 44 493 (Ms [469,473] (O 191 [71] (O 189 [71] (O 152 [21,71] (Ms [221,245,246,249,250,349,373,374,377,378,437,441] (O 156 [71] (P 40392) (D 156 510 (P 40416)))) (P 41112)) (D 44 189 (U 145 78 (d 31 223)))) (d 31 191))))) (U 141 80 (P 161354))) (d 488 510)) (u 173 80))))) (D 44 111 (Ms [243,245,246,249,250,371,373,374,377,378,455,459,469,473] (B 432 (O 205 [71] (P 40382) (P 40388)) (U 432 67 (d 386 499)))))) (U 77 386 (P 40406))) (D 44 237 (Ms [373,377,455,459] (B 77 (B 432 (P 40378) (D 432 510 (Ms [222,350,497,223,463] (B 141 (B 460 (O 456 [21] (B 477 (P 40408) (D 80 477 (D 193 477 (P 56870)))) (D 456 510 (U 54 193 (D 80 247 (P 40733))))) (D 460 510 (U 50 193 (d 80 243)))) (u 141 80))))) (d 77 237))))) (D 232 510 (B 77 (B 111 (B 365 (B 432 (P 40378) (D 432 510 (Ms [463] (B 493 (B 397 (B 141 (B 460 (P 40415) (D 460 510 (B 191 (B 189 (B 152 (B 156 (P 40392) (D 156 510 (B 269 (B 319 (B 280 (Ms [349] (P 74024)) (Ms [317] (P 41136))) (d 31 319)) (U 269 50 (d 31 319))))) (P 41112)) (D 44 189 (U 145 78 (d 31 223)))) (d 31 191)))) (U 141 80 (P 162075))) (U 397 80 (P 40425))) (D 232 493 (U 261 80 (Ms [335] (P 40430)))))))) (D 44 365 (B 351 (B 432 (P 40386) (D 432 510 (Ms [463] (B 460 (P 166373) (D 460 510 (U 50 321 (d 80 371))))))) (d 31 351)))) (D 44 111 (B 223 (B 432 (B 205 (P 41102) (P 40388)) (U 432 67 (d 386 499))) (d 31 223)))) (U 77 386 (Ms [349] (P 41812)))))) (d 80 240)) (U 160 31 (U 160 80 (D 160 430 (D 44 191 (Ms [411] (P 81436))))))) (d 504 510)) (u 224 31)) (d 44 239))))))) (D 31 255 (D 44 255 (D 80 255 (D 124 255 (Ms [245,246,249,250,492] (O 484 [21] (O 502 [1,21] (O 500 [21] (O 356 [21] (O 182 [1,21] (B 508 (P 1971) (D 44 508 (D 80 508 (D 124 508 (D 224 508 (U 384 31 (Ms [349,350,373,374,377,378,483] (O 442 [1,21] (P 5575) (D 384 442 (d 58 255)))))))))) (D 182 255 (Ms [365] (B 508 (P 1977) (D 80 508 (D 124 508 (U 384 31 (U 384 73 (P 37162))))))))) (U 356 131 (D 224 487 (U 263 80 (O 186 [1] (B 508 (P 1977) (D 44 508 (D 80 508 (D 124 508 (D 224 508 (D 356 508 (U 384 31 (D 384 487 (Ms [377,378] (O 33 [1] (P 24007) (u 33 80))))))))))) (D 186 255 (D 69 343 (D 69 487 (U 274 44 (U 274 224 (P 5578))))))))))) (D 80 500 (D 224 500 (U 276 131 (Ms [317,318] (B 360 (O 186 [1] (P 1977) (D 186 255 (P 42297))) (U 360 131 (D 224 491 (U 267 80 (P 9512)))))))))) (D 80 502 (B 444 (P 1972) (D 44 444 (d 400 502))))) (d 224 484)))))))) (d 44 254)) (u 136 80))))) (B 127 (B 384 (O 70 [1,21] (O 382 [1] (O 510 [1] (O 78 [1] (B 383 (O 65 [1] (O 440 [21] (O 446 [1] (O 71 [21] (B 67 (B 288 (O 318 [1] (B 444 (P 25201) (D 176 444 (O 68 [21] (Ms [111,207] (O 314 [1,21] (O 58 [1,21] (P 25921) (P 26641)) (B 54 (P 26641) (B 57 (P 66241) (B 309 (P 66961) (B 88 (B 506 (B 90 (P 5401) (Ms [350] (B 351 (B 272 (P 364) (d 272 444)) (d 90 351)))) (d 176 506)) (D 88 124 (d 36 54)))))))) (d 68 124)))) (P 65521)) (U 288 31 (Ms [243,245,246,249,250] (O 46 [1] (B 444 (B 44 (B 111 (P 25207) (O 54 [1,21] (Ms [189,190] (O 86 [1,21] (O 424 [21] (O 392 [21] (P 25231) (P 25351)) (D 288 424 (Ms [183] (B 388 (P 25351) (Ms [407,455,461,462,483,500] (O 38 [1] (B 280 (P 25255) (D 280 319 (d 39 111))) (d 38 111))))))) (U 86 288 (B 420 (B 388 (P 25351) (B 424 (P 65551) (u 424 86))) (D 288 420 (B 392 (P 65551) (U 392 86 (D 132 478 (B 115 (P 25495) (U 115 132 (d 86 247))))))))))) (D 54 319 (U 265 176 (D 288 441 (B 129 (P 35000) (d 129 153))))))) (D 44 124 (D 44 319 (U 80 288 (Ms [111,207,343,347,371,435] (O 378 [1,21] (O 506 [1,21] (O 504 [21] (P 5407) (d 288 504)) (d 176 506)) (d 80 378))))))) (D 176 444 (D 288 444 (D 268 319 (Ms [111] (O 68 [21] (Ms [207] (O 314 [1,21] (O 42 [1,21] (P 25927) (D 42 319 (P 26647))) (d 288 314))) (d 68 124))))))) (D 46 319 (B 111 (B 444 (P 65527) (D 176 444 (D 288 444 (D 268 319 (Ms [349,435] (O 341 [21] (O 186 [21] (B 130 (P 29696) (U 130 124 (d 46 254))) (d 176 186)) (D 273 341 (d 68 124)))))))) (d 46 111))))))) (U 67 176 (O 68 [21] (O 442 [1,21] (O 314 [1,21] (B 288 (O 58 [1,21] (O 318 [1] (P 25921) (P 66241)) (B 318 (P 26641) (D 58 318 (u 260 176)))) (U 288 31 (U 288 67 (B 111 (O 58 [1,21] (Ms [189,190] (O 42 [1,21] (O 46 [1] (P 25927) (D 46 319 (P 66247))) (D 42 319 (P 26647)))) (D 58 319 (u 261 176))) (D 67 111 (D 44 124 (d 80 243))))))) (B 288 (B 54 (P 26641) (B 317 (B 57 (P 66241) (B 309 (P 66961) (B 76 (B 506 (B 90 (P 6121) (B 374 (B 502 (P 11161) (d 176 502)) (D 54 374 (U 320 31 (D 90 351 (u 261 176)))))) (d 176 506)) (d 76 124)))) (B 501 (B 85 (P 53281) (B 57 (B 505 (P 48241) (d 176 505)) (D 57 317 (u 260 176)))) (d 176 501)))) (d 288 314))) (D 176 442 (B 96 (B 103 (P 5455) (D 67 103 (D 36 124 (U 36 266 (B 272 (P 5407) (u 272 36)))))) (u 96 31)))) (d 68 124)))) (U 71 176 (B 288 (O 318 [1] (B 444 (P 25321) (D 176 444 (B 68 (B 84 (O 374 [1] (P 10441) (P 50761)) (d 84 247)) (d 68 71)))) (P 65641)) (U 288 31 (U 288 71 (B 68 (B 100 (B 500 (P 10447) (d 288 500)) (d 100 124)) (d 68 71))))))) (D 176 446 (B 288 (O 71 [21] (B 67 (B 317 (P 65521) (O 68 [21] (O 57 [21] (O 505 [21] (O 89 [21] (P 48241) (P 53281)) (d 176 505)) (D 57 317 (u 260 176))) (d 68 124))) (U 67 176 (O 72 [21] (O 88 [21] (O 504 [21] (O 378 [21] (O 90 [21] (P 5401) (P 10441)) (B 86 (P 10441) (B 505 (B 89 (P 45721) (B 501 (B 373 (P 50761) (B 53 (P 66961) (D 53 373 (U 320 31 (d 67 351))))) (d 176 501))) (d 176 505)))) (D 176 504 (B 374 (B 86 (P 10441) (Ms [351] (B 434 (B 370 (P 6121) (B 58 (P 7921) (D 58 446 (Ms [349] (B 272 (P 41404) (u 272 67)))))) (d 434 446)))) (B 434 (B 90 (P 6121) (B 40 (B 424 (P 15169) (d 424 446)) (d 40 124))) (d 434 446))))) (D 88 124 (U 36 67 (D 36 446 (B 255 (P 6168) (d 31 255)))))) (d 72 124)))) (U 71 176 (B 317 (P 65641) (B 72 (B 53 (P 53281) (d 53 247)) (d 72 124))))) (u 288 31)))) (D 176 440 (O 446 [1] (B 67 (O 318 [1] (B 75 (P 25321) (U 75 176 (O 82 [1] (B 44 (O 86 [1] (P 25441) (U 86 264 (P 65761))) (D 44 124 (u 80 264))) (d 82 251)))) (D 264 318 (B 75 (P 65641) (U 75 176 (B 68 (B 76 (P 8041) (d 76 124)) (d 68 124)))))) (U 67 176 (U 67 264 (U 67 440 (B 76 (O 378 [1] (O 370 [1] (O 90 [1] (P 6121) (D 90 507 (P 46441))) (D 370 507 (B 89 (P 46441) (D 89 507 (B 80 (P 5089) (d 80 89)))))) (d 264 378)) (d 76 124)))))) (d 440 446)))) (U 65 176 (Ms [246,250] (O 88 [21] (O 506 [21] (O 504 [21] (O 378 [21] (B 288 (O 90 [21] (B 368 (P 5089) (O 71 [21] (O 440 [21] (P 5401) (U 440 65 (d 176 505))) (d 65 71))) (B 368 (P 10129) (B 436 (P 10441) (U 436 65 (d 176 501))))) (U 288 31 (U 288 65 (O 104 [21] (B 111 (P 5095) (D 65 111 (D 46 319 (Ms [190,430,476,492,508] (O 501 [21] (O 503 [21] (P 35012) (D 241 503 (D 273 503 (D 262 319 (P 35014))))) (d 176 501)))))) (d 104 124))))) (B 368 (B 288 (B 86 (P 10129) (B 89 (B 505 (P 45409) (d 176 505)) (d 65 89))) (U 288 31 (U 288 65 (D 288 378 (B 100 (B 111 (P 10135) (D 65 111 (D 46 319 (Ms [508] (B 268 (B 284 (P 98) (U 284 65 (D 273 349 (d 76 124)))) (u 268 241)))))) (d 100 124)))))) (d 368 378))) (D 176 504 (B 272 (B 111 (B 273 (P 46489) (B 98 (B 368 (B 370 (P 5815) (B 100 (P 10135) (d 100 124))) (D 368 504 (u 136 65))) (U 98 273 (d 65 371)))) (D 65 111 (B 288 (B 40 (B 445 (P 33087) (D 176 445 (B 318 (P 34431) (d 46 318)))) (d 40 46)) (d 288 504)))) (u 272 65)))) (d 176 506)) (D 88 124 (u 36 65)))))) (D 31 383 (D 124 383 (U 259 176 (Ms [359,363,365,366,373,374,377,378] (O 129 [1] (B 272 (B 496 (O 370 [1] (O 502 [1,21] (O 66 [1] (P 35010) (U 66 176 (D 66 383 (P 75330)))) (d 176 502)) (d 352 370)) (d 176 496)) (d 272 435)) (d 129 435))))))) (U 78 176 (D 124 254 (B 67 (B 65 (B 383 (B 317 (O 440 [21] (B 288 (B 444 (B 445 (P 65521) (D 176 445 (U 269 130 (O 40 [21] (O 424 [21] (O 296 [21] (B 318 (P 25225) (O 68 [21] (B 82 (O 58 [21] (P 7945) (D 58 318 (u 260 130))) (d 82 254)) (d 68 78))) (B 318 (P 25345) (d 296 318))) (d 424 445)) (u 40 130))))) (D 176 444 (U 268 130 (O 68 [21] (Ms [207] (O 57 [21] (O 313 [21] (P 66241) (U 313 130 (D 176 443 (P 66961)))) (U 57 130 (d 176 187)))) (d 68 78))))) (U 288 31 (U 288 78 (U 288 130 (Ms [189,243,245,249] (O 85 [21] (B 444 (P 65544) (D 176 444 (D 288 444 (U 268 130 (D 268 319 (D 268 366 (B 448 (P 6745) (U 448 31 (d 78 479))))))))) (U 85 130 (U 85 288 (U 85 418 (D 176 503 (B 444 (P 65664) (D 176 444 (D 288 444 (U 268 130 (D 268 319 (D 268 366 (D 51 503 (D 98 503 (P 5742))))))))))))))))))) (D 176 440 (u 264 130))) (U 317 130 (d 31 447))) (d 78 383)) (u 65 130)) (U 67 176 (d 130 243)))))) (D 124 510 (D 176 510 (B 320 (O 504 [21] (B 496 (B 192 (Ms [455,459] (O 40 [21] (B 44 (B 319 (B 336 (B 272 (B 464 (Ms [498] (B 45 (B 368 (B 317 (P 40348) (B 80 (O 232 [21] (B 253 (B 175 (B 237 (B 239 (B 173 (P 40358) (O 296 [21] (B 288 (Ms [430,435,438,442] (B 431 (O 440 [21] (O 424 [21] (P 40366) (P 41086)) (d 440 510)) (d 173 431))) (u 288 31)) (d 296 317))) (B 173 (O 440 [21] (O 424 [21] (B 428 (P 40360) (D 428 510 (Ms [467,470,474] (O 104 [21] (B 96 (Ms [243,245,246,249,250] (B 352 (O 360 [21] (P 40354) (P 41074)) (u 352 31))) (u 96 31)) (d 104 124))))) (P 41080)) (d 440 510)) (D 173 239 (u 66 317)))) (B 431 (O 440 [21] (O 424 [21] (B 428 (P 40360) (D 428 510 (Ms [467,470,474] (O 104 [21] (B 96 (Ms [243,246,250] (B 367 (B 352 (O 360 [21] (P 40354) (P 41074)) (u 352 31)) (D 334 367 (d 33 237)))) (u 96 31)) (d 104 124))))) (P 41080)) (d 440 510)) (d 386 431))) (O 104 [21] (B 96 (P 40352) (u 96 31)) (d 104 124))) (D 124 253 (D 176 253 (U 129 334 (B 175 (B 173 (B 492 (O 488 [21] (P 40359) (d 488 510)) (d 492 510)) (d 129 173)) (D 129 175 (d 46 510))))))) (D 232 510 (B 96 (B 367 (B 352 (B 111 (P 40354) (B 431 (B 440 (B 428 (B 173 (P 40360) (B 296 (B 288 (P 40364) (u 288 31)) (d 296 317))) (D 428 510 (B 296 (B 288 (P 40364) (u 288 31)) (d 296 317)))) (d 440 510)) (d 386 431))) (u 352 31)) (D 334 367 (u 33 278))) (u 96 31)))) (d 80 124))) (D 368 510 (Ms [246,250,438,442] (O 440 [21] (B 444 (B 445 (B 317 (P 40349) (B 80 (B 175 (B 253 (B 239 (O 232 [21] (B 237 (B 173 (P 40358) (O 296 [21] (B 288 (Ms [430,435] (B 367 (B 493 (B 492 (O 488 [21] (P 40365) (d 488 510)) (d 492 510)) (d 173 493)) (D 334 367 (u 33 142)))) (u 288 31)) (d 296 317))) (B 431 (O 424 [21] (B 428 (P 40360) (D 428 510 (Ms [222,467,470,474] (O 104 [21] (B 96 (B 367 (P 40355) (D 334 367 (u 33 142))) (u 96 31)) (d 104 124))))) (P 41080)) (d 386 431))) (B 431 (B 428 (B 173 (P 40360) (B 96 (B 367 (B 493 (B 492 (B 111 (P 40355) (B 296 (B 288 (P 40365) (u 288 31)) (d 296 317))) (d 492 510)) (d 173 493)) (D 334 367 (u 33 142))) (u 96 31))) (D 428 510 (B 96 (B 367 (B 493 (B 111 (P 40355) (P 41078)) (D 232 493 (u 261 176))) (D 334 367 (u 33 142))) (u 96 31)))) (d 386 431))) (D 142 239 (U 97 386 (Ms [245,249] (B 492 (O 488 [21] (P 40355) (d 488 510)) (d 492 510)))))) (D 124 253 (D 176 253 (U 129 334 (U 129 368 (D 142 463 (Ms [222,414] (B 173 (O 232 [21] (B 492 (O 488 [21] (P 40359) (d 488 510)) (d 492 510)) (d 232 253)) (d 129 173))))))))) (D 142 175 (D 33 317 (U 33 334 (U 33 386 (D 284 510 (Ms [245,249,371,414,476] (O 104 [21] (B 253 (P 40352) (d 33 253)) (d 104 124))))))))) (d 80 124))) (D 176 445 (B 173 (B 428 (O 424 [21] (B 492 (O 488 [21] (B 80 (B 175 (P 40361) (D 142 175 (U 33 334 (D 269 367 (Ms [249] (P 45390)))))) (d 80 124)) (d 488 510)) (d 492 510)) (d 424 445)) (d 428 445)) (d 173 445)))) (D 176 444 (D 444 510 (D 268 510 (Ms [111,245,249] (O 104 [21] (B 367 (O 488 [21] (B 493 (B 365 (P 40355) (D 268 365 (U 97 142 (U 97 386 (D 66 239 (D 66 483 (B 288 (P 40367) (u 288 31)))))))) (D 268 493 (P 40352))) (d 488 510)) (d 268 367)) (d 104 124))))))) (d 440 510))))) (U 45 386 (B 76 (O 72 [21] (O 88 [21] (Ms [470,474] (B 223 (O 472 [21] (B 288 (Ms [435,438,442] (B 476 (B 221 (B 477 (P 40371) (B 368 (P 40372) (D 368 510 (D 142 431 (B 111 (P 201606) (D 45 111 (D 66 334 (d 268 431)))))))) (B 351 (P 40373) (d 31 351))) (D 476 510 (D 34 431 (Ms [111,189,231,235,238,245,246,249,250,317] (B 351 (B 368 (P 40372) (D 368 510 (D 142 431 (Ms [359,363,365,373,374,377,378,437,441] (O 104 [21] (Ms [237] (O 488 [21] (P 40379) (d 488 510))) (d 104 124)))))) (d 31 351))))))) (u 288 31)) (D 472 510 (d 38 431))) (d 31 223))) (d 88 124)) (d 72 124)) (d 76 124))))) (D 464 510 (Ms [430] (B 76 (O 72 [21] (O 88 [21] (Ms [470,474] (B 80 (B 351 (B 288 (Ms [435,438,442] (B 77 (B 349 (P 40372) (O 104 [21] (B 96 (Ms [245,246,249,250] (B 492 (O 488 [21] (B 111 (B 493 (O 232 [21] (B 239 (B 237 (P 40377) (B 367 (B 352 (O 360 [21] (P 40378) (P 41098)) (u 352 31)) (D 46 367 (d 321 349)))) (D 46 239 (Ms [243,467] (B 352 (O 360 [21] (P 40378) (P 41098)) (u 352 31))))) (B 367 (B 352 (P 40378) (u 352 31)) (D 46 367 (d 321 349)))) (P 45415)) (D 46 111 (U 65 176 (D 65 349 (U 65 386 (D 284 510 (Ms [190,444] (O 200 [21] (Ms [253] (B 493 (B 205 (P 40383) (D 65 205 (D 140 510 (Ms [189] (O 264 [21] (P 76642) (u 264 65)))))) (D 65 493 (D 428 510 (O 264 [21] (Ms [311,315,414,486,490] (O 296 [21] (P 40422) (d 296 493))) (u 264 65)))))) (D 200 510 (U 310 65 (P 130600))))))))))) (d 488 510)) (d 492 510))) (u 96 31)) (d 104 124))) (U 77 176 (U 77 386 (D 124 253 (U 129 46 (B 140 (B 444 (O 440 [21] (B 352 (B 96 (Ms [246,250] (B 412 (B 156 (Ms [222] (B 413 (P 40396) (D 129 413 (D 284 510 (O 424 [21] (P 40707) (P 41132)))))) (D 156 253 (D 156 510 (U 97 386 (Ms [318,349,413] (O 232 [21] (B 492 (O 488 [21] (O 200 [21] (P 40407) (D 200 463 (P 41127))) (d 488 510)) (d 492 510)) (d 232 253))))))) (D 412 510 (U 98 129 (Ms [490,498] (P 81423)))))) (u 96 31)) (u 352 31)) (d 440 510)) (D 176 444 (d 268 463))) (d 140 253)))))))) (u 288 31)) (d 31 351)) (u 80 46))) (d 88 124)) (d 72 124)) (d 76 124))))) (D 272 510 (Ms [435,438,442,469,473,476] (O 488 [21] (B 464 (B 173 (O 424 [21] (B 45 (B 431 (B 428 (B 429 (B 493 (P 40361) (B 301 (O 296 [21] (B 444 (O 440 [21] (B 303 (P 40366) (B 269 (B 268 (B 397 (O 456 [21] (O 472 [21] (P 40438) (D 272 472 (d 200 493))) (D 456 493 (d 37 303))) (D 397 493 (u 96 31))) (u 268 176)) (u 269 176))) (d 176 440)) (d 272 444)) (d 296 493)) (d 301 493))) (B 367 (B 352 (O 296 [21] (O 360 [21] (P 40365) (P 41084)) (D 296 429 (B 96 (P 40355) (u 96 31)))) (u 352 31)) (D 334 367 (u 33 272)))) (D 428 510 (Ms [467,470,474] (O 104 [21] (B 96 (Ms [243,245,249,373,377] (B 367 (B 352 (B 493 (O 360 [21] (B 365 (P 40355) (B 269 (B 268 (O 296 [21] (B 368 (P 40422) (d 272 368)) (d 296 365)) (u 268 82)) (d 269 365))) (B 269 (B 268 (B 317 (B 303 (P 40422) (P 41075)) (d 272 317)) (u 268 82)) (U 269 82 (d 31 351)))) (D 428 493 (u 65 272))) (u 352 31)) (D 334 367 (u 33 272)))) (u 96 31)) (d 104 124))))) (d 386 431)) (U 45 272 (U 45 386 (B 268 (O 296 [21] (B 352 (B 96 (Ms [245,249,374,378] (O 360 [21] (P 40425) (P 41144))) (u 96 31)) (u 352 31)) (d 296 317)) (u 268 176))))) (B 45 (B 104 (B 96 (B 367 (B 352 (B 493 (B 365 (P 40355) (B 269 (B 268 (B 368 (P 40422) (d 272 368)) (U 268 176 (d 272 444))) (d 269 365))) (d 424 493)) (u 352 31)) (D 334 367 (u 33 272))) (u 96 31)) (d 104 124)) (U 45 386 (d 424 431)))) (U 173 272 (D 176 445 (Ms [349,399] (O 104 [21] (B 96 (Ms [245,249] (B 367 (B 365 (B 352 (O 360 [21] (P 40355) (P 41075)) (u 352 31)) (d 269 365)) (D 334 367 (u 33 272)))) (u 96 31)) (d 104 124)))))) (d 272 464)) (d 488 510))))) (D 336 510 (Ms [467,470,474,497,498] (B 45 (O 440 [21] (B 444 (B 445 (B 317 (P 40349) (O 296 [21] (B 288 (Ms [435,438,442] (B 492 (O 488 [21] (B 367 (O 360 [21] (B 493 (P 40365) (O 424 [21] (P 40366) (d 424 493))) (B 431 (P 40366) (d 386 431))) (D 334 367 (D 33 317 (U 33 336 (U 33 386 (D 284 510 (Ms [245,246,249,250] (O 424 [21] (P 40366) (P 41086))))))))) (d 488 510)) (d 492 510))) (u 288 31)) (d 296 317))) (D 176 445 (Ms [461] (O 104 [21] (B 96 (Ms [245,246,249,250] (B 239 (O 232 [21] (B 111 (B 237 (P 40352) (B 367 (O 488 [21] (O 360 [21] (P 40355) (P 41075)) (d 488 510)) (D 334 367 (d 33 237)))) (P 190620)) (B 365 (B 492 (B 367 (B 111 (P 40355) (P 74670)) (D 269 367 (D 334 367 (U 33 336 (Ms [237] (P 41072)))))) (d 492 510)) (d 269 365))) (D 174 239 (U 65 176 (U 65 386 (B 365 (B 492 (O 488 [21] (O 360 [21] (P 40355) (P 41075)) (d 488 510)) (d 492 510)) (d 65 365))))))) (u 96 31)) (d 104 124))))) (D 176 444 (D 444 510 (D 268 510 (Ms [111,245,249,349] (O 104 [21] (B 239 (B 253 (O 232 [21] (B 237 (P 40352) (B 367 (O 488 [21] (O 360 [21] (P 40355) (P 41075)) (d 488 510)) (d 268 367))) (D 232 510 (B 367 (B 493 (B 365 (P 40355) (D 268 365 (U 97 278 (D 66 375 (D 336 375 (P 40468)))))) (d 232 493)) (d 268 367)))) (D 124 253 (u 129 66))) (d 66 239)) (d 104 124))))))) (d 440 510)) (u 45 336))))) (D 31 319 (D 288 510 (Ms [245,249,498] (B 45 (O 104 [21] (O 360 [21] (B 368 (B 365 (B 336 (B 464 (B 111 (P 40354) (O 232 [21] (B 253 (B 80 (B 173 (P 40358) (B 140 (O 136 [21] (Ms [399] (B 412 (B 444 (O 440 [21] (B 413 (P 40410) (B 463 (O 456 [21] (O 472 [21] (P 40414) (D 472 510 (d 38 111))) (D 456 510 (D 54 319 (u 265 176)))) (D 334 463 (u 129 124)))) (d 176 440)) (D 444 510 (d 66 111))) (D 412 510 (d 98 111)))) (D 136 173 (d 37 111))) (d 140 173))) (d 80 124)) (D 176 253 (d 77 111))) (D 232 510 (D 278 319 (d 41 111))))) (D 464 510 (D 46 319 (B 269 (B 284 (B 349 (B 80 (B 268 (P 40418) (U 268 176 (D 268 334 (D 268 510 (D 288 444 (U 66 273 (P 73615))))))) (u 80 46)) (D 273 349 (d 76 124))) (D 284 319 (U 35 464 (d 176 499)))) (u 269 176))))) (D 336 510 (Ms [467,497] (B 492 (O 488 [21] (B 493 (B 111 (P 40355) (B 269 (B 268 (B 284 (B 412 (O 472 [21] (B 477 (B 413 (P 40421) (O 424 [21] (P 40437) (D 288 424 (u 136 336)))) (D 336 477 (U 141 288 (P 184980)))) (D 472 510 (d 38 111))) (D 412 510 (d 98 111))) (D 284 319 (D 35 111 (d 76 124)))) (D 268 334 (d 66 111))) (u 269 176))) (D 288 493 (O 232 [21] (B 111 (P 40352) (B 140 (O 136 [21] (Ms [189,399] (B 412 (B 444 (O 440 [21] (B 413 (P 40410) (B 269 (B 268 (O 456 [21] (O 472 [21] (P 40438) (d 336 472)) (D 456 493 (d 37 111))) (u 268 176)) (u 269 176))) (d 176 440)) (D 444 510 (d 66 111))) (D 412 510 (d 98 111)))) (d 136 205)) (d 140 174))) (D 232 493 (D 232 510 (U 261 176 (D 261 319 (D 278 319 (D 288 437 (U 41 336 (U 41 386 (D 288 377 (D 288 427 (Ms [222] (f 222))))))))))))))) (d 488 510)) (d 288 492))))) (D 288 365 (U 77 176 (U 77 386 (D 124 253 (U 129 288 (Ms [486,490] (O 232 [21] (O 488 [21] (B 464 (P 40353) (D 464 510 (U 46 129 (D 46 319 (B 140 (B 397 (B 413 (P 56260) (d 273 413)) (D 129 397 (d 268 463))) (d 140 253)))))) (d 488 510)) (d 232 253))))))))) (D 288 368 (d 80 124))) (D 288 360 (d 72 124))) (d 104 124)) (d 45 319)))))) (D 44 124 (U 44 386 (D 44 510 (Ms [245,246,249,250] (B 77 (B 111 (B 239 (O 488 [21] (O 232 [21] (B 237 (B 493 (P 40377) (D 44 493 (B 352 (B 288 (Ms [435] (B 368 (Ms [497] (O 360 [21] (P 40378) (D 360 493 (P 41098)))) (d 80 368))) (U 288 31 (U 288 80 (D 288 430 (D 288 493 (P 45392)))))) (u 352 31)))) (D 44 237 (Ms [243,476,223] (B 367 (B 352 (B 288 (Ms [373,377,435] (O 360 [21] (P 40379) (P 41098))) (U 288 31 (U 288 80 (U 288 193 (D 288 430 (D 288 510 (P 72864))))))) (u 352 31)) (d 44 367))))) (D 232 510 (B 367 (B 352 (B 288 (B 368 (B 365 (P 40378) (D 44 365 (U 321 176 (D 80 497 (P 41097))))) (d 80 368)) (U 288 31 (d 44 319))) (u 352 31)) (d 44 367)))) (d 488 510)) (d 44 239)) (D 44 111 (U 67 176 (d 80 243)))) (U 77 176 (d 44 253)))))))) (D 40 124 (U 40 386 (D 40 510 (B 77 (B 223 (B 477 (B 464 (B 221 (B 472 (P 40371) (D 472 510 (B 351 (B 349 (B 272 (B 368 (P 40372) (D 368 510 (Ms [237] (B 111 (B 239 (B 232 (B 492 (B 493 (P 40377) (D 40 493 (P 65276))) (d 492 510)) (d 40 232)) (d 38 239)) (d 38 111))))) (u 272 40)) (D 84 349 (U 265 176 (d 40 441)))) (d 31 351)))) (D 84 221 (B 351 (B 272 (B 368 (P 40372) (U 368 137 (d 176 505))) (u 272 40)) (d 31 351)))) (u 464 40)) (d 84 477)) (d 31 223)) (U 77 176 (d 84 253)))))))) (U 192 31 (D 192 510 (Ms [435] (B 77 (B 76 (O 88 [21] (B 368 (B 272 (B 336 (B 349 (P 40372) (O 104 [21] (O 232 [21] (B 492 (O 488 [21] (B 237 (B 493 (B 111 (P 40377) (B 140 (B 156 (B 412 (B 445 (O 440 [21] (B 352 (B 141 (P 40396) (D 141 223 (D 82 510 (Ms [189,399] (B 44 (O 40 [21] (Ms [111] (f 111)) (u 40 82)) (u 44 82)))))) (u 352 31)) (d 440 510)) (D 176 445 (u 269 192))) (D 412 510 (d 98 111))) (D 156 223 (D 67 111 (d 44 124)))) (D 140 223 (Ms [111] (f 111))))) (D 192 493 (O 360 [21] (B 352 (B 111 (P 40378) (B 44 (O 40 [21] (Ms [111] (f 111)) (d 40 124)) (d 44 124))) (u 352 31)) (D 360 510 (d 150 223))))) (D 192 237 (U 45 386 (O 360 [21] (B 352 (P 40378) (u 352 31)) (D 360 510 (d 150 223)))))) (d 488 510)) (d 192 492)) (D 192 232 (d 40 124))) (d 104 124))) (D 336 510 (Ms [497,498] (O 104 [21] (B 237 (O 232 [21] (B 492 (O 488 [21] (B 493 (B 111 (P 40377) (B 141 (B 140 (B 156 (B 412 (O 440 [21] (B 445 (B 413 (P 40396) (O 456 [21] (P 40415) (D 192 456 (u 264 176)))) (D 176 445 (U 269 192 (P 189900)))) (d 440 510)) (D 412 510 (d 98 111))) (D 156 223 (D 67 111 (d 44 124)))) (D 140 174 (d 34 111))) (d 141 223))) (D 192 493 (O 360 [21] (B 111 (P 40378) (B 141 (B 140 (B 156 (B 412 (O 440 [21] (B 413 (P 40396) (O 424 [21] (P 40412) (d 424 493))) (d 440 510)) (D 412 510 (d 98 111))) (D 156 223 (D 67 111 (d 44 124)))) (D 140 174 (d 34 111))) (d 141 223))) (D 360 510 (d 150 223))))) (d 488 510)) (d 192 492)) (D 192 232 (d 40 124))) (D 192 237 (u 45 336))) (d 104 124))))) (U 272 192 (D 272 318 (D 272 510 (Ms [399] (O 104 [21] (B 367 (O 360 [21] (B 352 (Ms [485,489] (O 488 [21] (B 493 (B 365 (P 40379) (B 173 (B 431 (O 424 [21] (B 140 (B 141 (B 428 (P 40403) (D 428 510 (d 82 223))) (D 141 223 (U 141 272 (D 82 510 (O 40 [21] (P 40824) (d 40 46)))))) (D 140 223 (U 140 272 (P 40709)))) (D 424 510 (D 86 223 (U 137 272 (P 40415))))) (d 46 431)) (U 173 272 (D 176 445 (u 269 192))))) (D 192 493 (B 141 (Ms [413] (O 424 [21] (O 440 [21] (B 140 (P 40412) (D 140 223 (U 140 272 (Ms [349] (P 40709))))) (d 176 440)) (d 424 493))) (d 141 493)))) (d 488 510))) (u 352 31)) (D 360 510 (d 150 223))) (D 334 367 (u 33 272))) (d 104 124))))))) (D 368 510 (D 142 223 (U 81 386 (D 192 467 (Ms [238] (B 349 (B 272 (O 472 [21] (P 81319) (D 192 472 (D 472 510 (U 38 81 (P 41093))))) (u 272 142)) (D 81 349 (u 268 176))))))))) (D 88 124 (D 88 223 (U 88 386 (U 36 192 (D 36 318 (B 111 (B 237 (B 492 (B 488 (B 272 (B 493 (P 40377) (D 36 493 (D 228 493 (U 265 176 (P 40696))))) (u 272 36)) (d 488 510)) (d 192 492)) (d 36 237)) (D 36 111 (u 75 176))))))))) (d 76 124)) (u 77 176)))))) (d 176 496)) (d 504 510)) (d 320 334))))) (D 124 382 (U 258 176 (B 65 (B 444 (O 71 [21] (B 509 (B 67 (B 445 (B 317 (P 65521) (O 68 [21] (B 76 (Ms [207] (B 284 (O 280 [21] (P 43204) (d 280 382)) (D 284 317 (u 33 258)))) (d 76 124)) (d 68 124))) (D 176 445 (Ms [303,399] (O 68 [21] (B 76 (Ms [207] (B 349 (O 280 [21] (P 43204) (d 280 382)) (D 269 349 (u 80 258)))) (d 76 124)) (d 68 124))))) (U 67 176 (O 90 [21] (B 80 (B 368 (O 507 [21] (P 81409) (d 67 507)) (d 368 382)) (d 80 243)) (D 90 382 (U 292 67 (d 258 359)))))) (D 124 509 (D 176 509 (Ms [437,441] (O 58 [21] (O 90 [21] (O 123 [21] (B 67 (P 83521) (U 67 176 (B 80 (B 368 (P 81409) (d 368 382)) (d 80 243)))) (B 67 (P 123841) (d 67 123))) (D 90 382 (U 90 385 (D 292 509 (B 136 (P 14342) (u 136 258)))))) (D 58 382 (d 324 333))))))) (U 71 176 (B 509 (B 445 (B 317 (P 65641) (B 72 (B 53 (P 53281) (d 53 247)) (d 72 124))) (D 176 445 (B 349 (B 280 (B 296 (P 242924) (u 296 71)) (u 280 71)) (D 269 349 (u 80 258))))) (D 124 509 (Ms [441] (B 136 (B 425 (B 424 (B 54 (P 14366) (d 54 247)) (u 424 71)) (D 385 425 (u 40 258))) (u 136 258))))))) (D 176 444 (d 268 382))) (u 65 258))))) (U 70 176 (B 34 (B 255 (B 226 (B 506 (B 510 (B 448 (B 192 (B 482 (B 58 (B 450 (P 5904) (B 88 (B 80 (B 90 (P 5928) (B 496 (B 42 (B 46 (P 5784) (B 251 (B 507 (B 123 (P 81384) (D 90 123 (U 33 70 (U 33 450 (B 104 (P 6048) (d 104 123)))))) (D 450 507 (u 57 70))) (d 90 251))) (B 258 (B 253 (B 221 (P 5942) (B 96 (B 111 (B 45 (P 6048) (U 45 450 (B 72 (B 434 (P 6168) (d 176 434)) (d 72 90)))) (d 42 111)) (u 96 31))) (D 124 253 (D 176 253 (U 129 70 (U 129 90 (B 288 (P 5940) (U 288 31 (U 288 199 (D 450 487 (u 37 90)))))))))) (d 258 450))) (D 176 496 (D 320 450 (u 130 124))))) (d 80 246)) (D 88 124 (d 36 246)))) (B 88 (B 80 (B 418 (P 5928) (B 44 (B 36 (B 494 (P 16704) (d 70 494)) (d 36 124)) (d 44 124))) (d 80 246)) (D 88 124 (d 36 246)))) (B 44 (B 40 (B 45 (B 58 (P 6024) (B 80 (B 111 (B 464 (P 6006) (B 104 (B 96 (P 6048) (u 96 31)) (d 104 124))) (D 70 111 (B 424 (B 85 (P 6840) (B 72 (B 88 (P 6144) (D 88 124 (d 36 246))) (d 72 124))) (U 424 70 (d 482 494))))) (d 80 124))) (B 58 (B 42 (P 6744) (B 72 (B 96 (B 111 (P 6168) (d 42 111)) (u 96 31)) (d 72 124))) (B 36 (B 494 (P 16104) (d 482 494)) (d 36 45)))) (u 40 70)) (D 44 124 (d 80 246)))) (U 192 31 (D 192 246 (D 70 223 (Ms [187] (B 496 (B 111 (B 42 (B 464 (P 5790) (D 192 464 (B 77 (B 104 (B 434 (P 6168) (d 176 434)) (d 104 124)) (u 77 176)))) (U 42 192 (B 508 (B 476 (P 2670) (D 192 476 (B 33 (P 23790) (U 33 476 (D 124 509 (U 385 42 (d 33 427))))))) (d 124 508)))) (D 70 111 (U 41 192 (B 186 (B 508 (B 476 (P 2670) (D 192 476 (B 260 (P 3278) (u 260 153)))) (d 124 508)) (d 176 186))))) (d 176 496))))))) (U 448 31 (D 70 479 (B 88 (B 80 (B 90 (B 482 (B 418 (P 5928) (B 156 (B 221 (B 288 (B 218 (P 5964) (D 218 479 (B 251 (B 499 (P 90924) (d 176 499)) (D 176 251 (d 75 479))))) (D 288 418 (u 130 124))) (D 221 479 (u 258 176))) (d 156 479))) (d 448 482)) (d 90 479)) (d 80 246)) (D 88 124 (d 36 246)))))) (D 70 510 (D 124 510 (D 176 510 (D 246 510 (B 77 (B 88 (B 80 (B 476 (B 223 (B 477 (B 464 (B 221 (P 40371) (B 351 (B 336 (P 40373) (D 336 510 (B 200 (B 192 (B 239 (B 492 (B 232 (B 493 (P 40383) (D 264 493 (B 456 (P 40384) (d 264 456)))) (D 232 510 (P 233094))) (d 492 510)) (d 70 239)) (u 192 31)) (d 200 221)))) (d 31 351))) (D 464 510 (B 351 (B 349 (B 381 (P 40372) (d 124 381)) (D 264 349 (U 85 386 (d 70 471)))) (d 31 351)))) (D 264 477 (B 336 (B 368 (P 40372) (D 368 510 (B 111 (B 104 (B 96 (B 367 (P 302556) (d 70 367)) (u 96 31)) (d 104 124)) (D 70 111 (U 41 386 (d 264 427)))))) (D 336 477 (D 336 510 (B 111 (B 104 (B 96 (B 239 (B 237 (B 492 (B 232 (P 40377) (D 232 510 (P 228056))) (d 492 510)) (d 141 237)) (d 70 239)) (u 96 31)) (d 104 124)) (D 70 111 (U 41 336 (d 264 377))))))))) (D 31 223 (D 70 223 (D 192 246 (U 192 264 (Ms [187,407] (B 349 (B 336 (P 40373) (D 336 510 (Ms [343] (P 220327)))) (D 264 349 (d 85 223))))))))) (d 264 476)) (d 80 246)) (D 88 124 (d 36 246))) (U 77 386 (d 70 463)))))))) (d 176 506)) (d 226 246)) (d 31 255)) (d 34 246)))) (U 384 124 (d 176 508))) (d 124 127)))) (O 190 [1,2,51,71] (O 254 [1,2,71] (O 131 [1,2,71] (O 142 [1,2,31,71] (O 316 [1,2,51,71] (O 135 [71] (Ms [399,407] (O 352 [71] (O 129 [1,2,71] (O 380 [1,2,71] (O 304 [31,51,71] (O 191 [51,71] (O 288 [51,71] (O 446 [1,2,51] (O 510 [1,2] (O 48 [31,51] (O 447 [51] (P 30241) (D 31 447 (P 30243))) (D 48 120 (B 479 (P 30243) (d 72 479)))) (D 120 510 (O 48 [31,51] (P 70561) (D 48 120 (P 70563))))) (O 80 [31] (B 479 (P 30243) (D 31 479 (O 48 [31] (P 70561) (d 48 120)))) (D 80 120 (D 40 446 (B 479 (P 30267) (d 80 479)))))) (u 288 31)) (D 31 191 (O 80 [31] (Ms [504] (O 510 [1,2] (O 478 [1,2] (B 479 (P 30243) (D 31 479 (Ms [423] (O 361 [1,2,31] (O 353 [1,2] (O 289 [1,2] (P 25020) (P 65340)) (O 290 [11] (P 65340) (P 105660))) (B 289 (P 25044) (d 289 361)))))) (P 70563)) (d 160 510))) (d 80 120)))) (Ms [311,343] (O 510 [1,2] (B 223 (O 478 [1,2] (B 479 (B 320 (B 80 (P 30243) (D 80 120 (B 328 (P 30267) (B 351 (P 35307) (d 31 351))))) (U 320 31 (B 447 (O 446 [1,2] (P 35281) (d 304 446)) (d 31 447)))) (D 31 479 (B 40 (O 446 [1,2] (B 191 (P 30265) (D 31 191 (Ms [423,435,437,438] (O 310 [1,2] (O 54 [1,2] (P 35311) (D 54 191 (U 54 448 (U 137 304 (D 137 479 (P 4351)))))) (d 304 310))))) (d 304 446)) (D 40 120 (d 80 479))))) (B 320 (B 80 (P 70563) (D 80 120 (B 328 (P 70587) (d 328 478)))) (u 320 31))) (D 31 223 (U 192 304 (O 284 [1,2] (O 414 [1,2] (P 30245) (P 70565)) (U 284 192 (P 30965)))))) (D 120 510 (D 304 510 (B 191 (B 96 (B 504 (B 496 (B 320 (B 152 (O 140 [11] (B 136 (O 156 [11] (B 144 (P 40392) (D 144 510 (Ms [411,413,414,438,470,415] (O 397 [11] (P 270182) (P 270302))))) (D 156 510 (B 384 (Ms [415] (B 413 (B 476 (B 80 (B 477 (P 70565) (D 156 477 (P 110883))) (D 80 120 (P 80712))) (d 156 476)) (d 156 413))) (u 384 120)))) (D 136 206 (U 136 304 (D 136 510 (Ms [415] (O 77 [11] (B 80 (B 351 (O 477 [11] (P 75627) (P 70585)) (d 31 351)) (d 80 120)) (u 77 304))))))) (D 140 206 (U 140 304 (D 140 510 (B 77 (B 351 (B 384 (Ms [415] (B 477 (P 75629) (D 140 477 (P 110883)))) (u 384 66)) (d 31 351)) (u 77 304)))))) (D 152 510 (P 44040))) (d 320 510)) (d 496 510)) (d 504 510)) (d 96 120)) (D 31 191 (d 160 510)))))))) (d 120 380)) (U 129 120 (Ms [415] (O 447 [51] (O 48 [31,51] (O 176 [31,51] (O 258 [11] (O 319 [51] (O 446 [51] (B 510 (P 35281) (D 120 510 (Ms [423,455] (O 191 [51] (B 96 (O 496 [31] (O 320 [51] (O 140 [11,31] (Ms [414] (O 156 [11] (B 152 (P 40392) (D 152 249 (D 152 510 (U 97 390 (O 413 [11] (O 412 [11] (O 445 [11,51] (P 75601) (d 129 445)) (u 412 97)) (d 152 413)))))) (D 156 510 (P 80712)))) (P 40512)) (u 320 31)) (d 496 510)) (d 96 120)) (d 31 191))))) (P 35283)) (D 31 319 (U 288 129 (B 510 (B 478 (P 35283) (O 509 [11] (P 75603) (d 120 509))) (d 288 510))))) (U 258 120 (U 258 129 (U 258 249 (O 319 [51] (O 446 [51] (P 36001) (d 258 446)) (d 31 319)))))) (D 176 249 (B 351 (O 258 [11] (B 510 (B 478 (P 35283) (B 319 (P 35305) (D 31 319 (U 288 73 (U 288 129 (O 156 [11] (P 35308) (U 156 288 (D 156 478 (D 176 444 (U 322 176 (D 268 319 (P 218)))))))))))) (D 120 510 (D 176 510 (U 390 73 (P 75603))))) (U 258 73 (U 258 120 (U 258 129 (U 258 249 (B 478 (P 36003) (d 258 478))))))) (d 73 351)))) (D 48 120 (U 48 129 (D 48 249 (B 223 (O 477 [11] (O 509 [11] (B 336 (P 71283) (U 336 129 (Ms [311] (O 413 [11] (B 281 (P 71309) (O 397 [11] (B 392 (P 45475) (B 255 (P 71402) (d 31 255))) (U 397 48 (d 129 445)))) (D 129 413 (P 111629)))))) (D 48 509 (D 120 509 (D 129 509 (D 177 509 (D 201 509 (D 249 509 (B 336 (P 111603) (D 336 380 (D 336 509 (Ms [319] (B 446 (P 35305) (d 260 446))))))))))))) (d 129 477)) (d 31 223)))))) (d 129 447))))) (U 352 31 (d 120 383)))) (U 135 120 (D 31 255 (O 129 [1,2] (Ms [231] (O 169 [1,2,31,51] (Ms [249,250,252] (O 342 [1,2,31,51] (O 40 [31,51] (O 260 [1,2] (O 324 [1,2,51] (O 326 [1,2,51] (Ms [359] (O 320 [51] (O 446 [1,2,51] (P 33409) (P 34129)) (U 320 31 (P 34129)))) (Ms [238,246] (B 288 (B 478 (P 34129) (D 326 478 (D 152 255 (Ms [175,183,207,215,235,237,243,245,411,413,441,442,444,473] (O 293 [11] (P 74449) (P 114769)))))) (U 288 31 (P 73729))))) (Ms [335,343,380,455] (O 446 [1] (P 33415) (P 73735)))) (U 260 120 (U 260 224 (Ms [399,407] (O 446 [1,51] (O 326 [1,51] (O 322 [1,51] (P 33415) (P 34135)) (D 260 326 (d 66 255))) (d 260 446)))))) (D 40 120 (U 40 135 (D 40 255 (O 260 [1,2] (O 326 [1,2] (O 324 [1,2] (O 446 [1,2] (P 33529) (P 73849)) (U 324 40 (Ms [335] (O 446 [1] (P 33535) (P 73855))))) (U 326 40 (O 445 [11] (P 73849) (P 114169)))) (U 260 40 (U 260 80 (U 260 120 (U 260 224 (Ms [483] (O 446 [1] (O 322 [1] (P 33535) (P 73855)) (d 260 446)))))))))))) (O 324 [11] (B 320 (O 260 [11] (B 48 (B 446 (P 33529) (O 325 [11] (O 333 [11] (P 73849) (P 114169)) (B 331 (P 114169) (B 40 (P 114049) (u 40 342))))) (D 48 120 (U 48 135 (D 48 255 (O 325 [11] (O 445 [11] (P 73729) (P 114049)) (U 325 48 (B 351 (P 79350) (d 31 351)))))))) (U 260 120 (U 260 224 (D 260 342 (D 82 255 (B 446 (B 48 (P 33535) (D 48 120 (U 48 135 (D 48 255 (U 48 260 (D 48 380 (Ms [478] (B 400 (B 464 (P 771) (B 502 (B 290 (P 11959) (U 290 72 (P 11667))) (d 48 502))) (U 400 72 (B 502 (P 10155) (d 48 502))))))))))) (d 260 446))))))) (d 320 342)) (d 324 342)))) (D 169 255 (O 324 [11] (O 260 [11] (B 320 (B 48 (B 334 (B 446 (P 33529) (B 33 (B 49 (P 278072) (D 49 255 (Ms [119,183,311] (B 40 (Ms [175] (B 470 (O 452 [11] (P 21844) (U 452 49 (d 224 501))) (D 86 470 (u 384 31)))) (d 40 169))))) (d 33 255))) (O 178 [11] (Ms [246,250,252] (O 445 [11] (O 325 [11] (P 73849) (P 114169)) (D 169 445 (U 276 224 (B 179 (P 4015) (D 179 255 (d 76 334))))))) (D 178 255 (B 443 (B 323 (P 114169) (Ms [455] (B 257 (B 463 (B 478 (P 39480) (D 334 478 (u 144 77))) (d 334 463)) (U 257 86 (d 323 343))))) (D 169 443 (U 274 77 (d 31 351))))))) (D 48 120 (U 48 135 (D 48 255 (Ms [126,249,486] (O 445 [11] (O 325 [11] (O 341 [11] (P 73729) (P 114049)) (U 325 48 (B 477 (P 70707) (D 325 477 (P 30387))))) (D 169 445 (u 276 72)))))))) (U 320 31 (U 320 135 (U 320 169 (D 86 351 (Ms [374] (B 40 (B 446 (P 38449) (O 421 [11] (P 57220) (P 74575))) (d 40 120)))))))) (U 260 120 (U 260 169 (U 260 224 (B 446 (B 48 (B 334 (P 33535) (D 260 334 (D 74 255 (B 502 (B 438 (P 11839) (D 260 438 (B 34 (B 52 (P 10345) (u 52 74)) (d 34 255)))) (d 86 502))))) (D 48 120 (U 48 135 (U 48 260 (B 385 (P 40118) (U 385 48 (U 385 72 (U 385 86 (U 385 120 (D 385 429 (D 135 471 (D 224 505 (P 330))))))))))))) (d 260 446)))))) (U 324 169 (d 224 493)))))) (d 129 135))))) (B 288 (O 510 [1] (O 129 [1] (O 80 [31] (B 223 (B 352 (B 135 (O 336 [31] (B 479 (O 478 [1] (B 320 (P 30243) (U 320 31 (O 84 [31] (B 255 (O 126 [1] (O 138 [1,31] (P 30362) (P 30482)) (d 120 126)) (d 120 255)) (d 84 351)))) (B 320 (P 70563) (u 320 31))) (D 31 479 (O 126 [1] (B 96 (Ms [504] (O 138 [1,31] (O 84 [31] (P 30362) (P 30482)) (D 138 479 (B 76 (P 30482) (P 70682))))) (d 96 120)) (d 120 126)))) (B 479 (O 478 [1] (P 30267) (d 336 478)) (d 31 479))) (U 135 120 (D 31 255 (O 138 [1,31] (O 336 [31] (O 84 [31] (B 320 (O 340 [31] (O 478 [1] (P 30363) (P 70683)) (O 478 [1] (P 30483) (d 340 478))) (U 320 31 (U 320 135 (Ms [411] (O 340 [31] (O 304 [31] (O 78 [1,31] (O 206 [1,31] (P 30373) (P 30493)) (D 78 255 (D 78 351 (U 177 320 (B 214 (P 30493) (D 214 255 (U 41 320 (P 48524)))))))) (d 304 316)) (d 320 340)))))) (D 84 255 (B 320 (O 478 [1] (B 332 (P 30483) (Ms [492,351] (B 415 (B 272 (Ms [407] (O 414 [1] (P 30365) (P 70685))) (U 272 171 (U 272 224 (D 272 316 (Ms [250,303] (P 36007)))))) (D 135 415 (D 280 316 (d 36 255)))))) (B 332 (P 70803) (d 332 478))) (U 320 31 (d 84 351))))) (U 336 135 (B 76 (B 332 (P 30483) (B 68 (Ms [492,500] (O 154 [1] (P 30387) (D 154 255 (P 70707)))) (d 68 255))) (D 76 255 (O 154 [1] (Ms [411] (B 356 (P 30387) (B 264 (Ms [399,476] (O 414 [1] (P 30485) (P 70805))) (U 264 135 (U 264 179 (D 264 316 (D 52 255 (Ms [374] (P 31684))))))))) (D 154 255 (P 70707))))))) (D 138 255 (B 320 (B 328 (B 478 (B 76 (B 332 (P 30483) (B 84 (B 336 (B 477 (P 70683) (D 332 477 (D 145 255 (B 132 (B 378 (B 346 (P 31203) (B 260 (B 171 (P 119929) (d 171 255)) (u 260 120))) (D 120 378 (U 258 145 (U 258 224 (B 414 (P 6571) (D 138 414 (D 276 316 (d 40 120)))))))) (d 132 135))))) (U 336 135 (U 336 138 (B 258 (P 79495) (u 258 117))))) (u 84 138))) (D 76 255 (B 415 (B 414 (B 264 (P 30485) (u 264 117)) (D 138 414 (D 276 316 (d 40 120)))) (d 138 415)))) (D 138 478 (B 76 (B 145 (P 70803) (D 145 255 (B 132 (B 377 (B 345 (P 71403) (B 260 (B 179 (P 119815) (d 179 255)) (u 260 120))) (D 120 377 (U 257 138 (U 257 224 (B 413 (P 46171) (D 145 413 (D 268 316 (d 48 120)))))))) (d 132 135)))) (D 76 255 (D 76 478 (Ms [500] (B 48 (B 260 (B 334 (P 33529) (D 76 334 (D 334 478 (U 258 117 (U 258 120 (U 258 224 (D 144 179 (Ms [455] (P 479))))))))) (u 260 120)) (u 48 76)))))))) (U 328 135 (D 138 463 (B 68 (P 30507) (d 68 255))))) (U 320 31 (U 320 135 (U 320 138 (B 268 (B 414 (B 84 (P 30865) (u 84 138)) (D 138 414 (D 276 316 (d 40 120)))) (D 268 316 (d 48 120)))))))))))) (U 352 31 (D 120 383 (D 316 383 (Ms [123] (O 272 [31] (O 207 [31] (O 78 [1,31] (O 76 [31] (Ms [125,126] (O 206 [1,31] (O 478 [1] (P 30253) (P 70573)) (B 478 (P 30277) (d 206 478)))) (D 76 383 (Ms [111,335] (O 478 [1] (O 214 [1] (P 30277) (P 70597)) (D 76 478 (Ms [498] (B 213 (P 70597) (Ms [467] (B 499 (P 131533) (d 67 499)))))))))) (D 78 383 (B 205 (B 477 (P 70573) (B 84 (B 214 (P 30277) (B 132 (B 140 (P 3613) (u 140 67)) (u 132 67))) (D 84 383 (D 84 477 (B 214 (B 132 (P 239098) (U 132 67 (U 132 120 (U 132 299 (U 132 352 (D 132 477 (D 84 252 (D 393 431 (P 205))))))))) (d 84 214)))))) (B 478 (B 84 (B 214 (P 30277) (B 477 (B 85 (P 70597) (B 138 (B 276 (B 260 (P 30439) (u 260 67)) (U 276 67 (d 263 343))) (u 138 85))) (d 205 477))) (B 192 (B 200 (B 258 (P 34135) (d 258 263)) (d 200 205)) (u 192 31))) (D 78 478 (U 400 67 (B 405 (B 413 (P 70603) (d 400 413)) (d 400 405)))))))) (D 67 207 (U 140 352 (B 415 (O 398 [1] (B 260 (P 229730) (u 260 67)) (D 140 398 (d 258 263))) (d 140 415))))) (U 272 67 (D 272 316 (D 272 383 (Ms [311,377,378,407] (O 78 [1] (B 132 (Ms [183] (O 206 [1] (P 31092) (U 206 272 (P 71412)))) (U 132 67 (U 132 120 (U 132 272 (U 132 339 (D 44 252 (P 229214))))))) (u 78 272)))))))))))) (D 31 223 (U 192 316 (D 120 508 (O 73 [1,31] (O 75 [31] (O 438 [1,31] (B 383 (P 26668) (D 31 383 (D 120 383 (D 316 383 (D 352 508 (U 263 192 (O 334 [1,31] (O 414 [1] (O 176 [31] (O 186 [1] (P 29641) (P 69961)) (U 176 67 (U 176 263 (D 176 508 (D 192 243 (Ms [363] (O 186 [1] (P 29647) (d 176 186)))))))) (d 388 414)) (D 334 383 (u 49 388))))))))) (D 388 438 (U 50 192 (B 383 (P 27388) (D 31 383 (D 50 383 (D 120 383 (D 316 383 (D 352 508 (U 263 192 (P 29641))))))))))) (d 75 223)) (d 73 223)))))) (D 80 120 (D 40 316 (Ms [399,407] (B 191 (O 126 [1] (B 255 (O 138 [1] (B 352 (P 30360) (U 352 31 (D 40 383 (D 80 383 (D 120 383 (D 276 383 (D 316 383 (O 154 [1] (O 186 [1] (P 30390) (D 40 186 (P 70710))) (U 154 352 (D 40 506 (D 120 506 (Ms [459] (P 103202))))))))))))) (U 138 80 (U 138 276 (B 352 (P 70680) (U 352 31 (U 352 138 (D 40 383 (D 80 383 (D 120 383 (D 316 383 (D 40 490 (B 282 (P 5259) (D 282 383 (D 282 414 (U 101 138 (U 132 40 (U 132 67 (U 132 80 (U 132 120 (U 132 352 (P 88))))))))))))))))))))) (D 31 255 (D 40 255 (D 80 255 (D 120 255 (U 224 276 (D 80 500 (O 377 [1] (B 443 (P 110724) (D 40 443 (O 282 [1] (B 132 (P 1664) (u 132 40)) (u 282 224)))) (D 40 377 (D 80 377 (D 120 377 (U 257 224 (B 69 (P 52190) (U 69 40 (D 69 215 (D 69 255 (U 146 257 (U 146 297 (P 5004))))))))))))))))))) (d 120 126)) (d 31 191)))))) (U 129 120 (U 129 316 (O 176 [31] (B 224 (O 48 [31] (B 263 (B 258 (P 35281) (U 258 120 (U 258 129 (U 258 249 (Ms [399,407] (B 186 (P 36001) (D 186 507 (O 361 [31] (O 72 [31] (B 478 (P 25022) (D 258 478 (B 345 (P 71283) (d 321 345)))) (d 72 120)) (d 321 361))))))))) (U 263 120 (D 31 383 (D 316 383 (U 352 129 (Ms [399,407] (B 156 (O 140 [31] (O 49 [31] (P 71430) (D 49 445 (P 71550))) (U 140 67 (D 140 445 (D 129 207 (B 214 (P 38449) (B 41 (P 71550) (u 41 214))))))) (u 156 352)))))))) (D 48 120 (U 48 129 (D 48 249 (D 48 316 (D 48 445 (B 263 (B 186 (P 36025) (D 48 186 (B 258 (P 35305) (U 258 48 (U 258 72 (U 258 120 (U 258 201 (U 258 249 (D 138 459 (P 36240)))))))))) (U 263 48 (U 263 72 (U 263 120 (D 268 335 (D 31 383 (D 268 383 (U 352 129 (B 273 (B 281 (P 46901) (D 281 383 (D 281 445 (U 102 129 (U 164 72 (P 55473)))))) (U 273 72 (D 273 311 (D 273 383 (D 273 445 (U 38 129 (U 38 201 (Ms [486,492] (P 48692))))))))))))))))))))))) (d 224 249)) (d 176 445))))) (D 120 510 (D 316 510 (Ms [399,407] (B 191 (B 96 (B 504 (O 496 [31] (B 352 (B 320 (O 48 [31] (O 44 [31] (O 144 [31] (O 45 [31] (O 176 [31] (O 464 [31] (B 252 (P 40346) (D 120 252 (D 252 510 (D 132 510 (Ms [415] (B 445 (O 400 [31] (O 432 [31] (P 40347) (P 40467)) (D 400 510 (P 70800))) (d 132 445))))))) (D 464 510 (B 252 (P 40466) (D 120 252 (D 252 510 (D 132 510 (Ms [175] (B 445 (B 304 (B 173 (P 40399) (D 132 173 (U 173 258 (U 41 464 (D 46 431 (P 70680)))))) (u 304 132)) (d 132 445))))))))) (D 176 510 (B 272 (B 367 (B 111 (B 464 (B 336 (B 365 (B 109 (P 40354) (B 239 (B 252 (B 80 (B 172 (B 175 (P 40358) (B 296 (P 40364) (d 296 316))) (P 40512)) (d 80 120)) (D 252 510 (u 258 109))) (d 109 239))) (B 239 (B 252 (B 236 (P 40352) (D 236 510 (B 431 (B 384 (B 80 (B 424 (B 175 (P 40361) (B 296 (P 40367) (d 296 316))) (D 424 510 (P 40466))) (d 80 120)) (u 384 120)) (D 390 431 (u 41 274))))) (D 120 252 (D 176 252 (D 252 510 (D 132 510 (D 76 365 (D 76 510 (U 289 194 (D 258 483 (P 40353)))))))))) (d 194 239))) (D 336 510 (Ms [125,250] (B 492 (B 384 (B 493 (B 365 (B 109 (P 40355) (B 296 (B 303 (P 40365) (B 140 (B 223 (B 220 (B 252 (B 156 (P 40394) (D 156 510 (P 80832))) (D 252 510 (u 258 109))) (D 220 510 (d 290 303))) (d 31 223)) (D 140 174 (d 34 303)))) (d 296 316))) (B 239 (P 40353) (d 194 239))) (B 109 (P 72720) (d 109 493))) (u 384 120)) (d 492 510))))) (D 464 510 (B 415 (B 445 (B 140 (B 156 (B 413 (P 40396) (B 223 (B 80 (B 252 (P 40466) (D 120 252 (D 132 413 (U 281 194 (d 464 475))))) (d 80 120)) (d 31 223))) (B 175 (B 239 (B 252 (P 40466) (d 156 252)) (d 46 239)) (D 46 175 (u 129 316)))) (Ms [252] (P 40466))) (d 176 445)) (d 390 415)))) (P 72720)) (D 334 367 (Ms [125] (P 70800)))) (d 272 316)))) (U 45 194 (B 252 (B 140 (B 152 (B 176 (B 156 (P 40392) (D 156 510 (B 205 (B 80 (B 304 (P 40404) (d 304 316)) (d 80 120)) (D 205 239 (u 34 156))))) (B 429 (B 445 (B 336 (B 80 (B 424 (P 40402) (D 424 510 (P 40466))) (d 80 120)) (u 336 45)) (d 45 445)) (D 45 429 (u 384 120)))) (B 160 (B 80 (B 336 (P 40398) (u 336 45)) (d 80 120)) (u 160 31))) (P 40512)) (D 120 252 (D 252 510 (D 132 510 (U 258 45 (B 445 (B 304 (B 336 (B 176 (B 432 (B 168 (P 40399) (D 168 252 (D 168 510 (P 70680)))) (D 432 510 (D 78 239 (P 70680)))) (D 176 252 (D 176 510 (D 76 239 (P 70800))))) (u 336 45)) (u 304 132)) (d 132 445))))))))) (D 144 510 (Ms [207,415] (B 45 (B 109 (B 239 (B 464 (B 237 (B 236 (B 493 (P 40353) (B 173 (B 252 (B 172 (B 168 (B 336 (B 175 (P 40358) (B 205 (B 304 (B 140 (B 204 (P 40406) (D 204 493 (D 204 510 (U 289 144 (P 40801))))) (D 140 493 (D 140 510 (U 353 144 (P 71281))))) (d 304 316)) (d 205 493))) (D 336 510 (B 140 (P 269808) (D 140 174 (D 140 493 (D 140 510 (D 34 366 (U 353 144 (D 332 493 (P 71281)))))))))) (D 168 493 (D 168 510 (U 325 144 (B 397 (P 70464) (d 397 493)))))) (D 172 493 (D 172 510 (Ms [223] (P 70563))))) (d 120 252)) (d 173 493))) (D 236 510 (B 296 (B 431 (B 416 (B 493 (B 429 (B 424 (P 40367) (B 140 (B 223 (P 40404) (d 31 223)) (d 140 236))) (P 70569)) (D 236 493 (U 257 120 (U 257 144 (P 54574))))) (u 416 31)) (D 390 431 (u 41 274))) (u 296 144)))) (P 70800)) (d 144 464)) (d 194 239)) (u 109 144)) (u 45 144))))) (U 44 194 (D 44 316 (D 44 510 (Ms [303] (B 367 (B 365 (P 40424) (D 44 365 (B 431 (B 416 (B 160 (B 424 (P 40427) (D 424 510 (Ms [351] (B 332 (B 176 (P 40428) (U 176 321 (D 176 510 (D 272 497 (P 42327))))) (D 332 365 (D 332 510 (U 33 86 (U 33 272 (U 33 390 (U 33 466 (Ms [319] (P 45462)))))))))))) (u 160 31)) (u 416 31)) (d 44 431)))) (P 55536))))))) (D 48 120 (U 48 194 (D 48 316 (U 48 390 (D 48 510 (B 223 (B 156 (B 252 (B 220 (B 152 (P 40394) (D 152 510 (B 205 (B 204 (B 472 (B 477 (B 464 (B 336 (P 40405) (D 336 510 (P 82152))) (D 464 510 (P 82152))) (D 72 477 (D 152 477 (U 325 48 (P 41873))))) (d 72 472)) (u 204 48)) (u 205 48)))) (D 72 220 (D 220 510 (D 148 510 (Ms [413] (B 415 (B 432 (B 445 (B 408 (P 40396) (P 80714)) (D 48 445 (D 148 445 (D 268 445 (D 316 445 (U 297 194 (U 177 72 (U 129 72 (P 40407))))))))) (u 432 72)) (d 148 415))))))) (D 48 252 (D 72 252 (D 120 252 (D 252 510 (D 204 510 (D 180 510 (D 132 510 (B 145 (P 70800) (U 145 258 (U 145 268 (U 145 330 (D 132 413 (P 80740)))))))))))))) (D 156 510 (P 80714))) (d 31 223)))))))) (d 320 510)) (u 352 31)) (d 496 510)) (d 504 510)) (d 96 120)) (D 31 191 (d 160 510))))))) (d 288 316))) (O 130 [11] (O 48 [51] (O 447 [51] (O 288 [51] (O 191 [51] (O 304 [51] (O 445 [11,51] (O 509 [11] (B 352 (O 313 [51] (B 377 (P 71281) (D 120 377 (U 257 142 (O 316 [11,51] (P 70561) (P 70563))))) (P 71283)) (U 352 31 (U 352 142 (D 120 383 (O 36 [11,51] (O 175 [51] (O 162 [11,51] (O 345 [51] (O 167 [51] (P 210360) (P 250680)) (D 345 383 (D 38 494 (Ms [374] (B 199 (P 250680) (B 192 (O 461 [11] (P 62882) (d 456 461)) (u 192 31))))))) (D 162 494 (D 332 383 (B 167 (B 345 (P 215400) (u 345 162)) (d 162 167))))) (D 142 175 (d 33 383))) (d 36 383)))))) (D 120 509 (B 377 (B 352 (O 313 [51] (P 111601) (D 313 509 (P 111603))) (u 352 31)) (d 377 509)))) (B 377 (B 352 (B 345 (P 71283) (B 507 (P 111601) (D 120 507 (D 345 507 (B 380 (B 129 (P 70563) (U 129 120 (D 129 387 (D 129 445 (D 129 507 (B 186 (P 36001) (d 162 186))))))) (D 120 380 (D 260 445 (D 185 507 (B 192 (P 35281) (u 192 31)))))))))) (U 352 31 (U 352 142 (D 120 383 (B 399 (B 388 (B 260 (B 455 (B 454 (B 452 (P 223933) (D 452 494 (D 42 383 (B 175 (B 167 (P 210360) (P 238944)) (d 42 175))))) (D 454 494 (d 40 120))) (D 263 455 (u 192 31))) (d 260 263)) (u 388 120)) (D 142 399 (u 257 120))))))) (D 120 377 (U 257 142 (D 257 445 (B 352 (B 348 (P 70563) (B 136 (B 152 (P 40803) (D 152 188 (U 152 257 (B 255 (P 70680) (d 36 255))))) (d 136 142))) (d 352 377))))))) (U 304 142 (O 509 [11] (B 377 (O 477 [11] (B 345 (P 71283) (B 40 (O 149 [11] (P 71305) (P 111625)) (d 40 120))) (B 345 (P 111603) (d 345 477))) (D 120 377 (D 304 377 (U 257 142 (O 348 [11] (P 30267) (P 30987)))))) (D 120 509 (D 304 509 (B 377 (B 345 (B 475 (P 111603) (B 40 (B 313 (B 147 (P 111625) (D 147 475 (D 328 509 (B 257 (Ms [399] (B 66 (B 194 (P 237272) (D 194 475 (D 281 509 (B 260 (P 222523) (U 260 120 (d 304 380)))))) (U 66 181 (U 66 304 (U 66 389 (D 66 475 (D 147 247 (P 208902)))))))) (u 257 120))))) (d 304 313)) (d 40 120))) (D 345 509 (D 164 446 (B 40 (B 147 (P 111625) (B 129 (B 475 (B 378 (P 110883) (D 120 378 (d 258 282))) (d 345 475)) (d 129 147))) (d 40 120))))) (d 377 509))))))) (D 31 191 (D 142 191 (O 509 [11] (O 348 [11] (O 380 [11] (B 352 (B 336 (O 477 [11] (P 70563) (P 110883)) (U 336 142 (U 336 160 (O 149 [11] (B 72 (P 70587) (u 72 49)) (D 149 191 (u 42 336)))))) (U 352 31 (U 352 142 (D 49 383 (D 120 383 (U 263 160 (O 258 [11] (B 152 (B 414 (O 220 [11] (B 208 (P 24481) (U 208 263 (B 310 (P 24487) (D 310 383 (U 73 160 (Ms [126] (P 30438))))))) (B 208 (P 24601) (d 208 220))) (D 142 414 (U 272 160 (D 272 383 (Ms [343,377] (B 38 (B 208 (Ms [250,252] (O 220 [11] (P 38161) (P 20880))) (U 208 263 (D 272 471 (Ms [249] (O 220 [11] (B 72 (P 3637) (u 72 49)) (d 208 220)))))) (D 38 111 (D 38 191 (U 38 272 (D 38 423 (D 38 494 (U 73 160 (U 73 432 (P 229466)))))))))))))) (d 152 191)) (u 258 120)))))))) (D 120 380 (U 260 160 (B 352 (B 336 (B 475 (P 110883) (B 345 (P 71283) (u 345 160))) (U 336 142 (U 336 160 (D 336 380 (D 260 478 (D 44 191 (B 196 (P 864) (U 196 49 (D 196 478 (D 160 245 (U 282 160 (P 180)))))))))))) (d 352 380))))) (U 348 160 (D 120 508 (U 388 49 (D 160 437 (B 399 (B 218 (P 238416) (B 272 (B 383 (P 270660) (d 49 383)) (d 272 277))) (d 388 399))))))) (d 160 509))))) (U 288 31 (U 288 142 (B 263 (O 123 [11] (O 388 [11] (O 266 [11] (O 267 [11] (P 229732) (D 267 319 (P 229738))) (D 266 319 (D 266 430 (B 269 (P 229738) (D 269 319 (B 509 (B 413 (P 80064) (D 269 413 (U 144 266 (B 507 (P 120384) (d 288 507))))) (d 120 509))))))) (U 388 120 (D 388 430 (D 288 508 (D 42 319 (P 229738)))))) (d 120 123)) (u 263 120))))) (D 31 447 (D 142 447 (B 377 (B 223 (B 320 (B 336 (O 477 [11] (B 345 (P 71283) (B 129 (O 380 [11] (P 70563) (D 120 380 (d 260 447))) (d 129 447))) (B 345 (P 111603) (d 345 477))) (U 336 142 (B 72 (B 345 (O 149 [11] (P 71307) (D 149 447 (P 111627))) (d 336 345)) (d 72 120)))) (U 320 31 (U 320 142 (B 345 (O 77 [11] (B 73 (O 205 [11] (P 71293) (P 111613)) (D 73 351 (U 73 416 (D 278 447 (Ms [371,373,374,435,437] (B 40 (B 280 (P 45576) (D 280 351 (D 280 447 (U 71 416 (O 269 [11] (Ms [303,411,413] (B 241 (P 49800) (O 52 [11] (P 54720) (U 52 73 (d 120 125))))) (D 269 351 (u 82 169))))))) (d 40 120))))))) (D 77 351 (U 77 416 (D 274 447 (B 203 (P 111613) (B 361 (P 111877) (d 361 493))))))) (d 320 345))))) (D 31 223 (D 142 223 (U 192 305 (Ms [238,462] (B 40 (O 378 [11] (O 314 [11] (B 361 (P 30060) (O 453 [11] (O 197 [11] (O 325 [11] (P 52188) (P 92508)) (d 192 197)) (d 192 453))) (d 314 447)) (D 120 378 (d 258 447))) (u 40 81))))))) (D 120 377 (d 257 305)))))) (u 48 142)) (d 130 142))) (u 131 120)) (D 120 254 (O 52 [11,31,51] (O 48 [31,51] (Ms [123,125] (O 308 [11,31,51] (O 304 [31,51] (O 288 [51] (O 447 [51] (O 372 [11,31] (O 139 [11,31] (B 352 (O 316 [11,51] (O 380 [11] (B 129 (P 30361) (U 129 120 (O 188 [11,51] (O 156 [11] (O 444 [11,51] (P 3721) (P 3723)) (D 156 254 (U 98 129 (O 442 [51] (P 8761) (P 8763))))) (D 188 254 (U 66 129 (B 476 (P 3723) (B 154 (B 442 (P 8761) (B 218 (P 8763) (D 66 218 (D 218 254 (D 152 249 (D 152 254 (D 152 442 (D 152 476 (U 36 129 (U 324 129 (Ms [319] (P 883)))))))))))) (D 154 254 (U 100 129 (Ms [430,438] (O 212 [31] (B 509 (P 41522) (d 129 509)) (d 212 254)))))))))))) (D 120 380 (B 129 (P 31081) (U 129 120 (U 129 260 (U 129 380 (O 186 [51] (B 154 (O 442 [51] (P 8761) (P 8763)) (D 154 254 (U 154 260 (U 100 129 (D 100 380 (D 100 509 (B 379 (P 10244) (D 120 379 (D 280 379 (U 259 100 (O 183 [31,51] (P 152640) (D 134 183 (d 49 379))))))))))))) (d 186 254)))))))) (B 129 (P 30363) (U 129 120 (U 129 316 (O 180 [31] (B 156 (O 500 [31] (P 1201) (P 1921)) (D 156 254 (D 156 445 (U 98 129 (U 289 134 (D 129 423 (Ms [363,371] (O 498 [31] (O 496 [31] (P 5949) (P 6669)) (D 98 498 (D 400 445 (P 40370))))))))))) (d 180 254)))))) (U 352 31 (U 352 134 (D 120 383 (O 242 [11,31] (O 192 [51] (O 452 [11,51] (O 260 [11] (Ms [378,380] (O 496 [31] (B 384 (P 10233) (U 384 31 (U 384 120 (D 384 486 (D 134 415 (D 263 415 (Ms [363,365,371,373] (O 186 [11,51] (O 178 [11,31,51] (P 10239) (d 178 254)) (D 152 186 (u 34 281)))))))))) (D 352 496 (D 144 254 (U 144 263 (D 110 383 (P 15273))))))) (d 260 263)) (D 452 486 (d 34 383))) (u 192 31)) (d 242 254)))))) (B 129 (B 352 (O 316 [51] (B 380 (P 30481) (D 120 380 (U 260 139 (D 134 399 (O 314 [51] (P 31081) (P 31083)))))) (P 30483)) (U 352 31 (U 352 134 (U 352 139 (D 120 383 (O 34 [51] (B 378 (O 185 [51] (P 111030) (P 111036)) (d 352 378)) (d 34 383))))))) (d 129 139))) (B 352 (B 129 (B 147 (P 30481) (O 314 [51] (B 378 (B 362 (P 31201) (B 141 (P 31081) (O 445 [51] (B 509 (B 381 (P 70585) (d 372 381)) (d 120 509)) (d 141 445)))) (D 120 378 (B 144 (Ms [411] (O 302 [51] (O 46 [51] (P 32521) (D 46 254 (P 32523))) (d 258 302))) (d 144 147)))) (P 31203))) (U 129 120 (U 129 372 (B 147 (O 188 [51] (B 156 (O 444 [51] (P 3841) (P 3843)) (D 156 254 (U 98 129 (O 53 [51] (O 49 [51] (P 72120) (U 49 134 (D 49 249 (P 72122)))) (D 53 501 (u 448 31)))))) (D 188 254 (U 66 129 (B 476 (P 3843) (B 149 (B 204 (P 42242) (d 204 254)) (d 129 149)))))) (d 129 147))))) (d 352 372))) (D 31 447 (D 134 447 (B 129 (O 139 [11,31] (O 380 [11] (O 372 [11,31] (O 348 [11] (P 30363) (P 31083)) (P 30483)) (D 120 380 (d 260 447))) (d 139 447)) (d 129 447))))) (U 288 31 (U 288 134 (O 54 [31] (O 75 [11,31] (O 73 [31] (B 65 (P 26671) (U 65 134 (U 65 288 (U 65 422 (Ms [111,119] (O 118 [31] (O 374 [31] (P 12991) (D 288 374 (D 86 254 (P 18031)))) (D 118 254 (U 136 288 (U 136 353 (B 366 (P 18031) (D 288 366 (D 78 254 (B 448 (P 1465) (U 448 31 (D 134 479 (D 136 479 (D 199 479 (P 1626)))))))))))))))))) (U 73 422 (P 27391))) (B 65 (P 26791) (d 65 75))) (D 54 254 (D 54 319 (U 200 288 (U 265 134 (Ms [378,380] (O 172 [11] (O 452 [11] (P 15267) (P 15987)) (d 172 254))))))))))) (U 304 134 (B 383 (O 380 [11] (O 420 [11] (O 372 [11] (O 36 [11] (B 384 (O 75 [11] (P 1105) (U 75 304 (D 120 379 (P 6145)))) (U 384 31 (U 384 120 (D 384 438 (D 134 415 (D 304 504 (Ms [343] (O 75 [11] (O 348 [11] (P 1108) (P 6148)) (U 75 304 (U 75 384 (D 120 379 (D 281 379 (D 259 415 (U 98 384 (Ms [111] (P 303846)))))))))))))))) (D 36 254 (D 36 438 (B 384 (B 77 (P 6145) (U 77 304 (U 77 402 (D 36 381 (D 120 381 (D 31 479 (U 448 36 (P 1108)))))))) (u 384 36))))) (D 304 372 (D 68 254 (B 384 (B 75 (B 67 (P 3025) (U 67 304 (B 507 (P 10259) (d 67 507)))) (U 75 304 (D 120 379 (U 259 68 (Ms [111] (B 428 (P 3145) (B 34 (P 6145) (U 34 68 (D 34 186 (D 34 254 (D 34 438 (U 152 327 (D 31 479 (U 448 34 (Ms [504] (P 57)))))))))))))))) (U 384 31 (D 134 415 (u 281 68))))))) (d 420 438)) (d 304 380)) (d 31 383)))) (B 380 (B 288 (B 500 (B 383 (B 384 (B 416 (B 68 (B 78 (B 496 (P 769) (B 36 (B 100 (P 889) (D 100 254 (B 381 (B 66 (P 291168) (U 66 308 (D 100 374 (B 346 (B 379 (P 908) (d 120 379)) (d 66 346))))) (D 100 381 (U 281 134 (d 31 415)))))) (D 36 308 (D 272 496 (u 224 31))))) (D 78 254 (B 36 (B 100 (B 484 (P 889) (B 83 (P 1825) (B 381 (P 287556) (D 120 381 (D 308 381 (U 261 176 (U 73 176 (D 308 437 (Ms [366] (B 34 (P 15391) (D 34 254 (U 34 261 (P 24624))))))))))))) (D 100 254 (B 207 (B 381 (P 287412) (D 308 381 (u 73 134))) (D 78 207 (U 129 308 (D 176 437 (U 261 154 (d 31 415)))))))) (D 36 308 (u 272 78))))) (D 68 254 (Ms [438] (B 73 (B 422 (P 26881) (d 134 422)) (U 73 134 (D 68 207 (U 139 308 (d 31 447)))))))) (U 416 31 (D 134 447 (D 308 447 (B 68 (B 320 (B 324 (B 468 (B 452 (P 985) (B 36 (B 336 (B 46 (P 961) (D 46 254 (D 46 447 (B 381 (B 496 (P 41065) (d 208 496)) (d 313 381))))) (U 336 134 (d 452 470))) (U 36 139 (D 36 308 (D 134 175 (U 41 452 (D 416 493 (u 77 272)))))))) (B 378 (B 379 (P 884) (D 120 379 (D 313 379 (D 259 447 (U 66 308 (U 66 416 (Ms [504] (B 260 (P 879) (u 260 120))))))))) (D 120 378 (d 258 447)))) (U 324 139 (D 134 463 (B 259 (B 36 (P 214255) (U 36 139 (D 36 308 (U 36 329 (D 36 447 (D 134 175 (P 229972))))))) (U 259 120 (d 329 379)))))) (U 320 31 (U 320 134 (U 320 139 (Ms [504] (B 488 (B 280 (P 216) (U 280 134 (D 280 313 (D 280 351 (U 33 320 (U 33 454 (Ms [374] (P 11562)))))))) (d 320 488))))))) (U 68 139 (D 68 254 (U 68 313 (U 68 416 (D 134 207 (D 186 447 (U 73 416 (B 456 (P 1465) (D 456 489 (U 33 134 (D 33 313 (D 33 381 (D 33 447 (P 814))))))))))))))))))) (U 384 31 (U 384 120 (D 134 415 (B 328 (B 296 (B 183 (P 279926) (D 134 183 (U 49 384 (B 422 (P 33746) (d 134 422))))) (U 296 134 (D 296 504 (D 384 430 (B 188 (P 799) (D 188 254 (u 66 281))))))) (U 328 134 (D 328 504 (D 384 462 (B 348 (P 818) (d 328 348)))))))))) (D 31 383 (D 120 383 (D 308 383 (U 352 134 (B 36 (B 182 (B 452 (B 384 (P 10227) (U 384 31 (U 384 120 (D 134 415 (D 263 415 (B 428 (P 41923) (d 384 428))))))) (D 452 486 (d 34 383))) (d 134 182)) (d 36 383))))))) (D 308 500 (u 192 31))) (d 288 308)) (d 308 380)))) (D 48 120 (U 48 134 (D 48 254 (O 212 [11] (O 228 [11] (O 509 [11] (B 416 (O 500 [11] (O 420 [11] (O 484 [11] (P 41210) (P 81530)) (U 420 72 (B 482 (P 81530) (B 77 (B 208 (P 41090) (D 208 254 (Ms [111] (B 109 (B 100 (P 41096) (D 100 254 (D 100 492 (U 392 48 (B 447 (P 3841) (d 31 447)))))) (D 72 109 (U 37 208 (D 48 245 (B 175 (P 41120) (d 37 175))))))))) (d 72 77))))) (D 48 500 (B 418 (B 482 (P 81530) (B 53 (B 172 (B 168 (P 41786) (D 168 254 (Ms [119] (B 117 (B 100 (P 41792) (D 100 254 (D 100 500 (U 400 72 (B 479 (P 3723) (d 31 479)))))) (D 48 117 (U 69 168 (D 72 237 (B 215 (P 41846) (d 69 215))))))))) (d 172 254)) (d 48 53))) (U 418 72 (B 75 (B 208 (P 81410) (D 208 500 (U 292 72 (B 154 (P 11601) (d 154 254))))) (d 72 75)))))) (U 416 31 (U 416 72 (D 48 447 (D 134 447 (D 182 447 (Ms [486] (O 172 [11] (O 452 [11] (P 41906) (U 452 48 (d 416 500))) (d 172 254))))))))) (D 48 509 (D 72 509 (D 120 509 (B 351 (B 260 (P 233124) (U 260 48 (U 260 72 (U 260 120 (D 260 389 (D 260 437 (D 260 461 (D 260 509 (B 322 (B 450 (P 204031) (U 450 48 (B 468 (B 290 (P 11920) (D 290 498 (u 208 260))) (D 260 468 (D 468 509 (D 208 254 (D 208 498 (U 41 134 (U 41 450 (U 290 129 (P 335))))))))))) (U 322 129 (U 322 177 (P 233046)))))))))))) (d 31 351)))))) (d 228 254)) (d 212 254)))))) (D 52 254 (B 288 (B 192 (B 207 (B 507 (B 313 (B 199 (B 68 (B 443 (P 109560) (B 123 (B 66 (B 67 (P 114600) (U 67 52 (B 305 (B 383 (P 296064) (D 31 383 (D 67 383 (D 119 383 (U 352 134 (U 264 134 (D 264 443 (P 90870)))))))) (u 305 134)))) (U 66 52 (D 66 202 (D 66 254 (D 136 443 (B 193 (B 197 (P 114480) (B 378 (B 352 (P 31081) (U 352 31 (d 66 383))) (d 66 378))) (U 193 52 (B 395 (P 104046) (u 395 52))))))))) (d 120 123))) (D 68 254 (B 123 (B 379 (B 67 (P 114600) (U 67 52 (D 68 119 (B 205 (B 197 (P 114504) (D 68 197 (U 129 52 (U 129 120 (B 509 (B 445 (P 69264) (D 181 445 (u 264 51))) (d 68 509)))))) (D 68 205 (u 137 52)))))) (D 120 379 (U 259 52 (U 259 68 (B 447 (B 316 (P 119209) (D 52 316 (U 264 68 (U 264 134 (Ms [463] (B 479 (P 222042) (D 31 479 (D 134 479 (D 259 479 (D 264 479 (D 327 479 (U 448 52 (D 345 379 (D 68 500 (U 34 332 (U 34 448 (P 87))))))))))))))))) (d 134 447)))))) (d 120 123)))) (D 134 199 (U 65 52 (B 383 (B 380 (B 76 (P 282372) (D 76 254 (U 178 65 (B 356 (P 282396) (B 307 (B 379 (P 114720) (D 65 379 (D 120 379 (U 259 52 (U 259 76 (D 65 335 (B 482 (P 5924) (B 260 (P 11862) (u 260 65))))))))) (u 307 76)))))) (D 52 380 (D 120 380 (U 328 134 (U 260 65 (Ms [351] (B 479 (P 223951) (d 31 479)))))))) (d 65 383))))) (U 313 134 (D 31 447 (D 52 447 (B 129 (B 68 (B 199 (B 193 (B 197 (P 109440) (B 80 (B 33 (B 163 (P 108276) (D 163 447 (B 66 (B 123 (P 106710) (d 120 123)) (u 66 284)))) (U 33 202 (D 33 313 (D 33 447 (U 280 197 (Ms [504] (B 488 (P 29470) (D 416 488 (u 72 33))))))))) (D 80 120 (U 80 395 (U 80 416 (U 40 197 (D 40 313 (D 40 447 (P 56995))))))))) (U 193 52 (B 228 (B 258 (B 259 (P 110004) (U 259 120 (D 259 395 (D 259 447 (D 313 379 (D 136 254 (U 66 416 (Ms [504] (P 5247))))))))) (u 258 193)) (d 228 245)))) (D 134 199 (U 65 416 (B 163 (P 108276) (D 163 447 (u 284 65)))))) (D 68 254 (U 68 313 (U 68 395 (U 68 416 (D 52 381 (B 348 (B 147 (P 30483) (U 147 68 (D 147 447 (D 134 215 (U 81 416 (P 4199)))))) (D 68 348 (D 348 381 (U 33 202 (Ms [504] (P 4197)))))))))))) (d 129 447)))))) (D 120 507 (D 202 507 (U 387 52 (B 351 (B 260 (B 295 (B 261 (P 216006) (U 261 120 (U 261 202 (D 261 439 (D 52 381 (D 305 381 (B 294 (B 258 (B 217 (P 216126) (D 217 507 (U 290 76 (D 290 439 (B 199 (B 66 (P 69240) (U 66 52 (D 66 202 (U 66 305 (D 66 366 (D 66 507 (U 136 290 (P 5202)))))))) (D 134 199 (D 199 463 (U 65 178 (D 65 217 (U 65 290 (D 65 381 (D 65 463 (D 264 366 (P 1746)))))))))))))) (U 258 76 (D 258 387 (D 258 463 (D 258 507 (B 452 (P 203796) (d 452 463))))))) (D 294 439 (u 145 76))))))))) (D 295 439 (D 144 254 (B 399 (B 261 (P 238416) (U 261 120 (U 261 202 (D 261 295 (D 305 381 (D 34 254 (D 34 507 (B 228 (P 228774) (d 228 254))))))))) (d 387 399))))) (U 260 120 (U 260 202 (D 260 439 (D 52 380 (B 220 (P 236936) (D 220 254 (D 34 179 (D 34 439 (P 10453)))))))))) (D 31 351 (d 320 507))))))) (d 202 207)) (u 192 31)) (U 288 31 (U 288 134 (U 288 202 (D 52 319 (Ms [399] (B 80 (B 496 (B 432 (P 5876) (D 288 432 (D 144 254 (U 144 267 (B 161 (P 24366) (B 392 (P 5660) (d 392 411))))))) (D 288 496 (D 208 254 (U 208 267 (D 46 319 (U 273 134 (P 233160))))))) (d 80 120)))))))))))) (B 96 (O 52 [11,31] (O 48 [31] (O 267 [11,31] (O 259 [11] (O 266 [11,31] (B 510 (O 244 [11,31] (B 257 (O 258 [11] (B 224 (B 383 (O 270 [31] (B 192 (B 319 (B 382 (P 35400) (D 120 382 (O 125 [11] (O 509 [11] (O 253 [11] (O 265 [31] (O 317 [11] (P 75720) (P 116040)) (Ms [303,335,399] (O 317 [11] (P 75840) (d 265 317)))) (D 120 253 (Ms [399,407] (O 265 [31] (B 315 (P 116040) (O 264 [31] (B 284 (B 316 (P 44760) (D 316 382 (B 160 (P 116042) (u 160 31)))) (D 284 382 (Ms [315] (f 315)))) (U 264 133 (D 264 315 (D 264 382 (B 284 (B 316 (P 44880) (d 264 316)) (d 264 284))))))) (B 315 (P 116160) (d 265 315)))))) (D 120 509 (O 265 [31] (B 251 (B 315 (P 116040) (O 80 [31] (B 160 (O 82 [31] (P 116042) (U 82 389 (P 116162))) (u 160 31)) (d 80 120))) (D 120 251 (Ms [399,407] (B 317 (B 415 (O 403 [31] (P 269572) (D 131 403 (D 272 382 (D 272 509 (P 270292))))) (d 389 415)) (d 317 509))))) (d 265 509)))) (d 120 125)))) (D 31 319 (O 80 [31] (O 84 [11,31] (Ms [123,125] (B 350 (P 35402) (O 253 [11] (O 265 [31] (O 509 [11] (P 75722) (D 120 509 (P 116042))) (D 265 319 (D 54 190 (U 136 288 (Ms [249,377,504] (O 509 [11] (P 75842) (d 265 509))))))) (D 120 253 (U 133 288 (O 265 [31] (B 284 (P 44762) (D 284 319 (D 284 350 (U 66 133 (U 66 288 (U 66 421 (D 35 487 (Ms [377,411,413] (O 500 [31] (P 10256) (d 288 500)))))))))) (D 265 319 (D 54 190 (U 136 288 (Ms [407] (P 260454))))))))))) (U 84 288 (B 350 (P 35522) (d 84 350)))) (d 80 120)))) (U 192 31 (O 84 [11,31] (Ms [123,125] (B 382 (B 350 (P 35402) (O 168 [31] (O 83 [11,31] (P 310116) (D 83 223 (d 140 190))) (d 168 190))) (D 120 382 (U 262 192 (O 509 [11] (O 265 [31] (O 349 [11] (P 75722) (P 116042)) (U 265 192 (Ms [303,335,377,399] (O 349 [11] (P 75842) (d 265 349))))) (D 120 509 (D 192 509 (O 265 [31] (B 347 (P 116042) (B 228 (O 500 [31] (P 10256) (d 500 509)) (D 192 228 (u 36 347)))) (d 265 317))))))))) (D 84 223 (B 350 (B 382 (P 35522) (D 84 382 (D 120 382 (U 298 192 (U 262 192 (Ms [399] (B 496 (B 464 (P 5854) (D 192 464 (U 272 139 (B 146 (P 6379) (d 146 190))))) (D 192 496 (U 304 139 (D 298 443 (P 5920))))))))))) (d 84 350)))))) (B 382 (B 192 (B 319 (P 35520) (D 31 319 (D 270 319 (Ms [343,407] (B 350 (O 76 [11] (B 72 (P 35522) (u 72 49)) (U 76 49 (d 120 125))) (D 270 350 (d 80 120))))))) (U 192 31 (U 192 270 (O 76 [11] (P 35522) (D 76 462 (U 386 120 (D 192 506 (P 36242)))))))) (d 120 382))) (D 31 383 (D 120 383 (Ms [359] (O 251 [11] (O 235 [11,31] (B 129 (B 192 (O 233 [31] (B 193 (B 225 (P 34370) (O 284 [11] (O 34 [11] (O 66 [11] (O 316 [11] (O 194 [11] (P 33920) (P 34040)) (D 316 383 (B 196 (P 34040) (Ms [231,249,455,485] (O 72 [31] (Ms [123,125,335,343,377,378] (O 54 [31] (P 34154) (D 54 190 (U 136 67 (P 34250))))) (d 72 120)))))) (D 66 383 (Ms [123,335,343,378] (B 314 (B 196 (P 34040) (Ms [455,485] (O 54 [31] (O 310 [31] (P 34154) (D 310 383 (P 34274))) (D 54 190 (D 54 383 (U 136 66 (U 136 263 (U 136 352 (Ms [249,347] (P 114290)))))))))) (D 314 383 (O 54 [31] (O 200 [31] (P 34154) (U 200 263 (Ms [190] (f 190)))) (D 54 190 (U 136 66 (U 136 263 (U 136 352 (Ms [350] (P 33768)))))))))))) (D 34 190 (D 34 383 (U 156 352 (D 120 508 (U 388 34 (Ms [303,311,485,415] (O 272 [31] (P 10708) (d 272 508))))))))) (u 284 225))) (Ms [455] (B 160 (O 72 [31] (Ms [249,377,378,380] (O 74 [11,31] (Ms [123,125] (B 350 (P 33650) (D 350 383 (Ms [423] (O 221 [11] (B 217 (O 477 [11] (P 76443) (D 193 477 (U 284 33 (D 284 350 (P 116763))))) (d 193 217)) (d 193 221)))))) (B 350 (P 33656) (d 74 350)))) (d 72 120)) (u 160 31)))) (B 193 (P 34394) (d 193 233))) (U 192 31 (U 192 263 (Ms [377,378,380] (O 74 [11,31] (Ms [123,125] (O 233 [31] (B 225 (B 350 (B 161 (P 33650) (Ms [249] (O 226 [11] (O 349 [11] (O 273 [31] (P 73976) (D 273 383 (P 73958))) (D 349 383 (u 34 192))) (D 192 226 (D 34 190 (D 34 383 (D 156 223 (U 156 352 (D 67 383 (D 67 455 (U 388 34 (P 10684)))))))))))) (D 350 383 (u 33 192))) (D 192 225 (D 33 383 (O 162 [11] (O 273 [31] (P 73976) (D 273 383 (P 73958))) (d 162 190))))) (D 192 233 (D 41 383 (P 33674))))) (D 74 223 (D 74 383 (U 149 352 (B 176 (B 406 (P 10684) (B 140 (P 270540) (d 140 190))) (u 176 74)))))))))) (U 129 120 (U 129 352 (O 273 [31] (Ms [303,311,399,407] (O 317 [11] (O 194 [11] (O 226 [11] (P 74696) (P 115016)) (Ms [455] (B 228 (P 115016) (B 445 (O 176 [31] (P 75721) (d 176 190)) (D 129 445 (u 316 194)))))) (D 317 383 (U 66 129 (Ms [335,343,378] (B 162 (O 76 [31] (P 73976) (U 76 129 (P 74000))) (d 162 190))))))) (D 273 383 (U 110 129 (Ms [303,371,373,399] (O 226 [11] (O 317 [11] (O 194 [11] (P 74720) (D 194 239 (D 45 383 (P 115040)))) (d 273 317)) (d 226 239))))))))) (B 129 (B 193 (B 225 (B 192 (P 34376) (U 192 31 (D 192 235 (U 192 263 (D 43 383 (B 350 (B 76 (B 161 (P 33656) (D 161 235 (U 161 340 (D 74 223 (D 74 383 (B 406 (P 10684) (P 35771))))))) (D 76 223 (D 76 383 (U 147 352 (B 176 (B 406 (P 11404) (B 168 (P 8531) (d 168 190))) (u 176 76)))))) (d 340 350))))))) (d 225 235)) (d 193 235)) (u 129 120))) (D 120 251 (U 131 352 (B 192 (B 225 (O 233 [31] (O 237 [31] (P 34376) (P 34400)) (d 233 251)) (d 225 251)) (u 192 31))))))))) (U 224 31 (D 120 255 (D 190 255 (Ms [249] (O 314 [11] (O 282 [11] (O 36 [11] (B 382 (O 315 [11] (B 319 (P 35430) (D 31 319 (U 288 65 (U 288 135 (Ms [378,380] (O 132 [11] (O 118 [31] (O 265 [31] (P 36752) (U 265 224 (D 265 319 (D 353 489 (U 54 65 (P 37472)))))) (D 118 255 (U 137 288 (Ms [413] (P 71184))))) (u 132 65))))))) (P 36150)) (D 120 382 (U 262 65 (U 262 224 (O 178 [11,31] (O 439 [31] (O 179 [11,31] (O 421 [11] (P 137113) (P 137833)) (D 179 255 (D 76 382 (U 306 65 (P 137599))))) (D 135 439 (D 262 439 (U 304 65 (D 304 382 (Ms [317] (P 44886))))))) (d 178 190)))))) (U 36 65 (D 36 190 (D 36 255 (B 319 (B 317 (B 382 (P 36150) (D 36 382 (D 120 382 (U 262 65 (U 262 224 (D 36 486 (O 371 [31] (P 137106) (D 65 371 (P 177426))))))))) (D 36 317 (U 281 224 (D 65 505 (D 120 505 (U 385 36 (Ms [415] (O 407 [31] (P 269452) (d 385 407))))))))) (d 31 319)))))) (U 282 65 (U 282 224 (D 120 506 (U 386 65 (Ms [415] (O 407 [31] (O 76 [31] (P 229258) (U 76 386 (P 229978))) (d 386 407)))))))) (U 314 65 (d 120 379)))))))) (U 258 120 (O 270 [31] (B 319 (B 383 (B 224 (B 192 (P 36120) (U 192 31 (U 192 258 (O 82 [31] (P 36122) (D 82 223 (D 82 378 (U 141 258 (U 296 192 (P 36242))))))))) (U 224 31 (U 224 258 (D 120 255 (D 190 255 (U 65 258 (Ms [231,249,399,407] (O 302 [31] (O 46 [31] (O 303 [31] (P 36126) (P 36246)) (D 46 190 (U 144 258 (U 144 323 (B 311 (P 9607) (D 258 311 (D 53 255 (B 502 (B 328 (P 5201) (d 328 378)) (d 144 502))))))))) (d 258 302))))))))) (d 378 383)) (d 31 319)) (d 258 270)))) (U 257 120 (U 257 190 (D 31 447 (O 53 [11,31] (O 253 [11] (O 117 [11,31] (O 245 [11,31] (B 192 (P 77040) (U 192 31 (U 192 257 (O 85 [11,31] (O 84 [11,31] (P 77042) (D 84 223 (U 84 257 (D 139 447 (P 77762))))) (D 85 223 (d 138 190)))))) (B 192 (P 77760) (d 192 245))) (B 192 (B 237 (P 77760) (B 243 (P 117360) (B 107 (P 118080) (B 270 (B 49 (B 262 (P 76440) (U 262 120 (D 262 447 (B 488 (B 484 (B 452 (P 1599) (B 132 (P 115034) (u 132 107))) (D 416 484 (d 68 117))) (D 416 488 (d 72 120)))))) (D 49 117 (D 49 243 (D 49 377 (D 49 447 (D 68 237 (U 68 257 (U 68 416 (D 169 447 (Ms [478] (P 23544))))))))))) (D 270 447 (D 177 243 (D 66 107 (U 66 257 (U 66 416 (D 41 237 (D 41 377 (D 41 447 (Ms [478] (P 23522)))))))))))))) (U 192 31 (B 228 (B 81 (P 114314) (d 81 377)) (D 192 228 (U 228 257 (D 36 117 (d 416 485)))))))) (D 120 253 (D 133 447 (O 136 [31] (O 139 [31] (O 115 [31] (P 112320) (P 113040)) (D 139 447 (B 107 (P 113040) (B 382 (B 192 (P 4560) (u 192 31)) (D 308 382 (d 74 107)))))) (D 136 190 (D 136 253 (U 136 257 (D 136 447 (B 243 (P 117360) (B 496 (P 90816) (D 416 496 (d 80 117)))))))))))) (D 53 447 (B 506 (B 314 (B 192 (B 382 (P 9480) (D 120 382 (B 280 (B 496 (P 80736) (D 416 496 (d 80 120))) (D 280 377 (U 97 394 (d 257 491)))))) (U 192 31 (U 192 53 (U 192 257 (Ms [427] (B 496 (B 336 (P 5120) (D 336 377 (U 41 192 (P 108444)))) (d 192 496))))))) (D 314 447 (U 133 120 (D 53 253 (U 200 257 (B 382 (P 148) (D 120 382 (D 314 382 (U 68 416 (P 159)))))))))) (d 120 506)))))))) (B 224 (B 192 (B 257 (B 383 (B 258 (B 319 (B 382 (B 278 (P 35520) (B 260 (P 36120) (d 260 278))) (D 120 382 (B 125 (B 253 (B 509 (B 273 (B 317 (P 75840) (B 72 (B 160 (B 76 (P 75842) (D 76 382 (B 255 (B 36 (P 314460) (D 36 190 (D 36 244 (D 36 317 (D 36 382 (U 208 262 (Ms [123] (B 110 (P 296456) (d 36 110))))))))) (d 31 255)))) (u 160 31)) (d 72 120))) (B 264 (B 317 (B 53 (P 77160) (B 316 (B 284 (P 41136) (D 284 382 (U 98 273 (B 501 (P 50496) (d 244 501))))) (D 316 382 (U 66 53 (B 501 (P 50496) (d 244 501)))))) (d 273 317)) (u 264 244))) (D 120 509 (D 244 509 (Ms [303] (B 315 (B 123 (B 251 (B 234 (P 116160) (B 272 (B 43 (P 118200) (B 282 (B 314 (P 82176) (D 314 382 (D 68 244 (d 176 190)))) (D 282 382 (D 100 244 (u 144 43))))) (u 272 234))) (D 120 251 (Ms [407] (B 317 (B 415 (B 403 (P 269572) (D 131 403 (D 272 382 (D 272 509 (B 301 (B 300 (P 166920) (U 300 131 (d 389 431))) (D 265 301 (D 36 237 (d 201 251)))))))) (d 389 415)) (d 265 317))))) (d 120 123)) (d 265 315)))))) (d 244 253)) (d 120 125)))) (D 31 319 (B 72 (B 76 (B 278 (B 350 (P 35522) (B 508 (B 509 (B 273 (B 284 (P 44882) (D 284 319 (D 284 350 (Ms [125] (B 253 (P 75842) (d 244 253)))))) (D 273 319 (D 46 190 (D 144 244 (U 144 288 (U 100 273 (D 288 373 (B 284 (Ms [350] (f 350)) (D 284 319 (D 284 350 (U 66 273 (U 66 288 (U 66 432 (P 41226)))))))))))))) (D 244 509 (D 288 509 (D 265 319 (D 54 190 (U 136 288 (D 136 509 (D 136 221 (B 68 (P 310142) (d 68 85)))))))))) (d 244 508))) (D 278 319 (B 350 (B 68 (B 100 (P 35546) (D 100 244 (D 144 190 (U 144 288 (D 46 319 (B 82 (P 36122) (U 82 41 (d 120 123)))))))) (D 68 244 (d 176 190))) (d 278 350)))) (U 76 288 (B 508 (B 448 (B 452 (P 865) (B 54 (B 255 (P 1464) (d 31 255)) (D 54 319 (U 265 244 (d 120 509))))) (U 448 31 (D 76 479 (B 168 (B 251 (P 1598) (D 120 251 (u 131 288))) (d 168 190))))) (d 244 508)))) (d 72 120)))) (U 258 120 (U 258 244 (B 270 (B 319 (P 36120) (d 31 319)) (d 258 270))))) (D 31 383 (D 120 383 (B 260 (B 251 (B 129 (B 193 (B 243 (B 225 (P 34394) (B 284 (B 34 (B 66 (B 316 (B 194 (P 33926) (B 80 (B 46 (B 302 (P 34274) (D 302 383 (B 68 (Ms [215] (B 86 (B 223 (P 34008) (d 31 223)) (D 86 383 (U 297 194 (d 225 491))))) (D 68 244 (d 176 190))))) (D 46 190 (d 144 244))) (d 80 120))) (D 316 383 (B 208 (B 80 (B 46 (P 34274) (D 46 190 (d 144 244))) (d 80 120)) (D 208 244 (D 36 190 (D 36 316 (U 154 352 (u 280 225)))))))) (D 66 383 (B 46 (B 208 (B 302 (P 34274) (D 302 383 (B 196 (B 221 (B 223 (P 34014) (d 31 223)) (D 81 221 (d 140 190))) (d 196 244)))) (D 208 244 (D 36 190 (D 36 317 (D 36 383 (U 154 352 (D 120 506 (D 208 506 (U 386 36 (P 11401)))))))))) (D 46 190 (d 144 244))))) (D 34 190 (D 34 383 (U 156 352 (D 120 508 (D 244 508 (U 264 225 (U 264 34 (D 264 349 (D 352 489 (U 137 34 (P 9601)))))))))))) (u 284 225))) (B 225 (B 233 (B 234 (P 34370) (B 253 (B 258 (B 237 (P 34376) (B 506 (B 502 (B 388 (B 384 (B 452 (P 10233) (B 481 (B 385 (P 40315) (U 385 120 (D 352 505 (B 494 (P 15993) (d 234 494))))) (d 352 481))) (U 384 31 (U 384 120 (D 263 415 (D 152 190 (D 38 383 (U 38 384 (B 72 (P 1622) (u 72 38))))))))) (U 388 120 (D 244 508 (u 264 243)))) (d 244 502)) (D 234 506 (u 272 237)))) (d 258 263)) (d 244 253))) (B 226 (B 34 (B 284 (P 34328) (D 284 383 (D 99 243 (d 144 244)))) (D 34 190 (U 156 352 (D 244 508 (u 264 243))))) (d 226 243))) (d 225 243))) (B 160 (B 80 (B 243 (B 82 (B 350 (P 33674) (D 350 383 (B 144 (B 46 (B 302 (B 110 (P 32954) (D 110 383 (B 506 (B 264 (B 298 (P 32955) (U 298 193 (D 298 383 (D 33 491 (D 352 491 (B 168 (P 9601) (d 168 190))))))) (U 264 244 (D 352 508 (u 156 33)))) (D 352 506 (u 154 33))))) (u 302 193)) (d 46 190)) (d 144 244)))) (D 82 383 (B 211 (B 144 (B 176 (B 508 (P 3422) (D 120 508 (D 244 508 (D 352 508 (U 388 82 (U 264 82 (U 264 193 (D 264 301 (D 264 383 (D 156 190 (U 34 264 (U 34 457 (D 34 119 (D 352 491 (Ms [223] (P 5244)))))))))))))))) (d 176 190)) (d 144 244)) (d 82 211)))) (d 193 243)) (d 80 120)) (u 160 31))) (U 129 120 (U 129 352 (B 176 (B 506 (B 508 (B 452 (P 879) (B 498 (B 258 (P 5919) (u 258 129)) (D 352 498 (d 146 190)))) (D 120 508 (D 244 508 (D 352 508 (U 264 129 (D 156 190 (U 34 129 (D 34 383 (U 34 264 (U 34 393 (P 116041))))))))))) (D 120 506 (D 352 506 (D 154 190 (D 36 244 (D 36 383 (U 36 386 (D 208 249 (U 208 263 (D 208 506 (D 41 383 (P 11401)))))))))))) (d 176 190))))) (D 120 251 (U 131 352 (B 449 (B 384 (P 40315) (U 384 31 (D 384 483 (D 131 415 (D 263 415 (D 152 190 (P 34392))))))) (D 449 483 (D 34 190 (U 156 352 (D 120 508 (D 244 508 (U 388 34 (U 264 34 (P 10119)))))))))))) (d 260 263))))) (U 257 120 (U 257 190 (U 257 244 (D 31 447 (D 416 501 (B 49 (B 270 (P 77160) (D 270 447 (D 177 501 (B 251 (P 109980) (D 120 251 (D 177 251 (U 131 324 (U 74 257 (U 74 416 (D 257 455 (P 62))))))))))) (D 49 377 (D 49 447 (D 49 501 (B 284 (B 316 (P 40416) (D 316 447 (U 131 120 (U 131 328 (D 49 251 (P 62)))))) (D 284 447 (U 163 328 (D 257 491 (P 6639))))))))))))))) (d 192 244)) (d 224 244))) (D 120 510 (D 190 510 (U 320 31 (Ms [399,407] (O 380 [11] (B 504 (O 496 [31] (B 224 (O 284 [11] (O 316 [11] (O 304 [31] (B 280 (Ms [377] (O 317 [11] (P 40416) (P 80736))) (D 280 351 (D 280 510 (Ms [303,311,359,455] (O 412 [11] (O 432 [31] (O 176 [31] (O 413 [11] (O 144 [31] (O 445 [11] (O 397 [11,31] (P 40434) (P 40554)) (P 44760)) (U 144 71 (D 144 190 (U 144 320 (P 156240))))) (D 280 413 (U 133 120 (P 44641)))) (d 176 190)) (u 432 71)) (D 280 412 (u 132 120))))))) (D 304 510 (Ms [311] (B 408 (O 445 [11] (B 440 (O 412 [11] (O 413 [11] (B 144 (P 40420) (D 144 190 (U 144 320 (D 144 510 (Ms [470] (O 301 [11] (O 428 [11] (O 493 [11] (P 166416) (P 171456)) (D 428 510 (d 82 351))) (u 301 144))))))) (P 40536)) (D 412 510 (Ms [315] (P 80856)))) (D 304 440 (D 440 510 (D 136 510 (D 70 351 (Ms [413] (P 41140))))))) (P 40536)) (D 408 510 (Ms [190] (f 190))))))) (D 316 510 (Ms [123,411] (B 408 (O 176 [31] (O 432 [31] (O 144 [31] (Ms [219] (B 280 (O 400 [31] (B 445 (B 413 (P 40420) (O 431 [31] (P 40940) (D 390 431 (U 41 320 (P 40424))))) (D 316 445 (U 129 120 (U 129 320 (B 472 (B 476 (P 40421) (D 320 476 (D 476 510 (D 156 445 (D 156 510 (U 34 129 (Ms [303] (P 40427)))))))) (D 320 472 (D 472 510 (D 152 249 (D 152 445 (U 38 129 (U 38 449 (P 51158)))))))))))) (D 400 510 (P 229472))) (U 280 194 (D 280 316 (D 280 351 (D 280 510 (D 320 474 (P 122285)))))))) (D 144 190 (D 144 510 (B 296 (B 431 (P 161377) (D 46 431 (D 390 431 (U 385 120 (U 41 144 (U 41 194 (U 41 320 (Ms [413] (P 41860))))))))) (u 296 144))))) (D 432 510 (D 78 351 (U 273 194 (D 320 467 (Ms [315] (P 80736))))))) (d 176 190)) (D 408 510 (Ms [190] (f 190))))))) (D 284 351 (D 284 510 (Ms [123,315,377] (B 440 (O 176 [31] (O 392 [31] (Ms [476] (O 432 [31] (B 413 (B 445 (O 144 [31] (O 397 [31] (P 40434) (P 40554)) (D 144 190 (U 144 320 (D 144 510 (B 460 (B 493 (B 397 (B 461 (P 40439) (D 320 461 (B 431 (P 183725) (D 46 431 (D 385 461 (d 76 351)))))) (P 40554)) (D 320 493 (P 40940))) (d 460 510)))))) (D 284 445 (U 161 320 (Ms [125,249] (P 76440))))) (D 284 413 (U 129 120 (P 75601)))) (U 432 67 (D 226 499 (D 320 499 (P 115921)))))) (U 392 67 (D 320 459 (P 162605)))) (d 176 190)) (u 440 67)))))) (u 224 31)) (d 496 510)) (d 120 504)) (d 120 380))))))) (B 382 (B 224 (B 510 (B 257 (B 192 (B 383 (B 319 (B 236 (B 278 (P 35520) (B 242 (B 118 (P 36840) (B 260 (P 36120) (d 260 278))) (B 36 (B 100 (B 228 (P 35544) (U 228 266 (B 260 (B 98 (B 34 (P 36264) (D 34 190 (D 34 242 (U 208 266 (B 351 (P 36266) (D 31 351 (u 320 156))))))) (D 98 242 (D 98 494 (D 144 190 (U 144 266 (D 46 494 (U 448 31 (D 144 479 (D 410 479 (P 9625)))))))))) (u 260 242)))) (U 100 266 (B 281 (B 34 (P 36984) (D 34 190 (D 34 242 (D 34 366 (U 208 266 (B 351 (P 36986) (d 332 351))))))) (U 281 100 (d 120 381))))) (D 36 190 (U 36 266 (B 98 (P 36264) (D 98 242 (d 144 154)))))))) (B 260 (B 242 (P 36120) (B 278 (B 276 (P 36240) (B 316 (B 380 (B 508 (B 504 (P 96) (D 120 504 (U 384 31 (D 266 415 (D 276 415 (B 54 (P 279926) (d 54 190))))))) (d 120 508)) (d 120 380)) (d 276 316))) (B 34 (B 98 (P 36264) (D 98 242 (D 144 190 (U 144 266 (B 447 (B 506 (P 9625) (d 98 506)) (d 190 447)))))) (D 34 190 (D 34 242 (U 208 266 (B 351 (P 36266) (D 31 351 (u 320 156))))))))) (U 260 120 (B 253 (B 509 (P 75720) (D 120 509 (D 236 509 (D 260 509 (D 380 509 (U 129 266 (B 127 (B 97 (P 245215) (D 97 249 (U 97 260 (D 152 190 (U 38 273 (D 260 311 (P 288750))))))) (d 31 127)))))))) (d 236 253))))) (D 31 319 (D 266 319 (B 80 (Ms [380] (B 82 (Ms [123] (B 350 (B 242 (P 36122) (B 72 (B 276 (B 278 (P 36242) (D 278 319 (Ms [504] (B 66 (B 98 (P 36266) (D 98 242 (D 144 190 (U 144 266 (U 144 288 (D 46 319 (U 273 98 (D 288 371 (B 506 (P 5442) (d 98 506)))))))))) (D 66 242 (d 176 190)))))) (D 276 319 (Ms [504] (B 348 (B 508 (P 98) (d 120 508)) (d 276 348))))) (d 72 120))) (D 266 350 (U 84 288 (B 251 (B 507 (B 242 (P 116042) (B 72 (B 273 (P 116162) (D 273 319 (D 46 190 (D 144 242 (U 144 288 (U 98 273 (D 288 371 (P 107431)))))))) (d 72 120))) (D 120 507 (D 266 507 (U 387 84 (B 498 (P 40194) (d 498 507)))))) (D 120 251 (U 131 84 (U 131 372 (D 53 503 (B 46 (P 7321) (D 46 190 (D 46 319 (D 144 215 (U 144 266 (D 144 503 (D 273 503 (P 7234))))))))))))))))) (U 82 288 (B 255 (B 133 (B 129 (P 283230) (U 129 120 (U 129 266 (U 129 370 (P 287406))))) (U 133 120 (U 133 288 (U 133 370 (D 53 253 (D 53 503 (P 4994))))))) (d 31 255))))) (d 80 120))))) (D 31 383 (D 120 383 (D 266 383 (B 180 (B 176 (B 160 (B 253 (B 317 (B 445 (P 75721) (B 72 (B 200 (B 202 (B 234 (P 53846) (B 130 (B 194 (P 74720) (d 194 234)) (u 130 120))) (B 130 (B 242 (P 74720) (B 504 (B 506 (P 5919) (d 120 506)) (D 120 504 (u 384 31)))) (u 130 120))) (U 200 263 (D 266 463 (Ms [490] (B 130 (B 242 (B 226 (P 74720) (B 434 (P 257192) (B 504 (B 506 (P 5919) (d 120 506)) (d 200 504)))) (B 506 (B 450 (P 6638) (d 450 463)) (d 120 506))) (u 130 120)))))) (d 72 120))) (D 317 383 (B 202 (B 234 (B 501 (B 200 (P 53846) (U 200 263 (D 266 463 (B 154 (B 144 (Ms [190] (f 190)) (D 144 190 (U 144 263 (U 144 352 (D 46 383 (P 53405)))))) (U 154 352 (d 120 506)))))) (D 117 501 (D 352 501 (U 384 31 (U 384 66 (U 384 120 (U 149 66 (D 263 415 (U 152 66 (D 152 190 (D 38 383 (U 38 384 (P 5942))))))))))))) (D 66 234 (d 168 190))) (D 66 202 (u 136 117))))) (D 117 253 (D 120 253 (D 136 190 (U 136 263 (U 136 352 (U 133 352 (D 54 383 (P 40317))))))))) (u 160 31)) (d 176 190)) (d 180 190)))))) (U 192 31 (U 192 266 (Ms [378] (B 54 (B 506 (B 383 (B 34 (P 6505) (D 34 190 (U 34 192 (D 156 223 (B 416 (B 350 (P 6652) (D 266 350 (U 84 34 (B 424 (P 6529) (U 424 67 (d 34 491)))))) (U 416 31 (d 190 447))))))) (D 31 383 (D 120 383 (D 266 383 (U 263 192 (B 34 (P 6510) (D 34 190 (U 34 192 (D 34 383 (D 156 223 (U 156 352 (D 67 383 (D 67 455 (U 388 34 (P 11790))))))))))))))) (d 120 506)) (d 54 190)))))) (U 257 120 (U 257 190 (D 31 447 (D 266 447 (B 49 (B 253 (B 192 (P 76440) (U 192 31 (B 81 (P 76442) (u 81 266)))) (D 120 253 (d 133 181))) (u 49 266))))))) (D 120 510 (D 190 510 (D 266 510 (U 320 31 (D 266 351 (Ms [378] (B 380 (B 504 (B 304 (B 284 (B 316 (B 317 (P 40416) (B 408 (B 432 (B 176 (B 440 (B 144 (B 400 (B 412 (P 40420) (D 412 510 (B 300 (B 364 (B 208 (P 40424) (D 208 244 (D 36 317 (u 281 98)))) (d 320 364)) (d 300 317)))) (D 400 510 (B 300 (P 40424) (d 300 317)))) (D 144 190 (D 144 244 (U 144 266 (U 144 320 (D 144 510 (B 109 (B 237 (B 239 (P 197280) (D 46 239 (P 43207))) (D 100 237 (Ms [317] (f 317)))) (d 100 109)))))))) (D 440 510 (D 70 351 (D 281 317 (D 36 190 (D 36 244 (U 36 266 (P 44644)))))))) (d 176 190)) (D 432 510 (D 78 351 (d 273 317)))) (D 408 510 (Ms [190] (f 190))))) (D 316 510 (Ms [123,215,407,469] (B 408 (B 176 (B 445 (B 144 (B 432 (B 400 (B 413 (P 40420) (P 226046)) (P 220166)) (D 432 510 (D 78 351 (U 273 194 (D 320 467 (P 83545)))))) (D 144 190 (D 144 244 (P 247230)))) (D 316 445 (U 129 266 (U 129 320 (Ms [455] (P 126118)))))) (d 176 190)) (D 408 510 (Ms [190] (f 190))))))) (D 284 351 (D 284 510 (Ms [123,455] (B 208 (B 317 (B 303 (B 301 (P 40422) (P 313526)) (D 266 303 (U 37 320 (P 143322)))) (D 284 317 (U 33 266 (U 33 320 (U 33 390 (P 265646)))))) (D 208 244 (U 208 266 (D 208 510 (U 36 67 (D 36 190 (U 36 320 (P 83905)))))))))))) (D 304 510 (Ms [125,407,469] (B 408 (B 440 (B 144 (B 284 (B 445 (B 412 (B 413 (P 40420) (B 456 (B 472 (B 464 (B 208 (P 40438) (D 208 244 (D 36 190 (Ms [413] (f 413))))) (d 320 464)) (D 320 472 (d 152 413))) (D 320 456 (u 136 85)))) (D 412 510 (B 399 (B 461 (B 456 (B 464 (B 208 (P 40438) (D 208 244 (U 208 266 (P 44902)))) (d 320 464)) (D 320 456 (u 136 98))) (D 320 461 (u 141 304))) (d 390 399)))) (D 304 445 (P 75840))) (D 284 351 (D 284 510 (U 67 304 (D 320 371 (P 121831)))))) (D 144 244 (U 144 266 (U 144 320 (Ms [470] (P 121181)))))) (D 304 440 (D 440 510 (U 136 85 (D 136 190 (U 136 320 (D 136 510 (D 70 351 (P 121131))))))))) (D 408 510 (Ms [190] (f 190))))))) (d 120 504)) (d 120 380))))))))) (U 224 31 (U 224 266 (D 120 255 (D 190 255 (U 65 266 (Ms [399] (B 314 (B 319 (B 54 (B 456 (P 5188) (D 456 490 (D 34 190 (B 481 (B 505 (P 34552) (D 120 505 (D 224 505 (D 456 505 (U 281 34 (D 49 255 (P 7465))))))) (d 65 481))))) (D 54 190 (D 54 255 (D 136 490 (Ms [415] (B 463 (P 223453) (d 135 463))))))) (D 31 319 (D 266 319 (U 288 65 (D 288 490 (B 370 (P 5905) (D 288 370 (D 82 255 (P 84601))))))))) (d 266 314))))))))) (d 120 382))) (U 259 120 (B 510 (B 224 (B 192 (O 268 [31] (O 242 [31] (O 270 [31] (B 260 (P 36120) (U 260 120 (O 54 [31] (O 118 [31] (P 36840) (P 37560)) (D 54 190 (U 136 260 (B 110 (P 37560) (B 447 (B 494 (P 19441) (d 110 494)) (d 54 447)))))))) (B 260 (P 36240) (d 260 270))) (B 260 (B 278 (P 36240) (B 264 (P 36720) (u 264 242))) (U 260 120 (U 260 242 (B 270 (B 54 (P 36720) (D 54 190 (D 54 502 (U 136 259 (U 136 260 (U 448 31 (D 395 479 (D 84 380 (D 84 502 (P 5850)))))))))) (d 260 270)))))) (B 234 (B 278 (P 36240) (B 244 (B 118 (P 36720) (B 34 (B 98 (B 226 (P 36264) (U 226 268 (B 320 (B 498 (B 448 (P 10948) (U 448 31 (D 448 494 (D 268 479 (D 46 190 (u 144 259)))))) (D 226 498 (d 272 278))) (u 320 31)))) (d 98 118)) (D 34 118 (D 34 379 (U 84 259 (D 278 343 (u 65 268))))))) (U 244 259 (D 278 503 (U 225 268 (B 196 (B 452 (P 15272) (D 452 493 (u 41 278))) (d 196 244))))))) (B 54 (B 244 (B 118 (P 36720) (B 272 (B 46 (B 278 (P 37440) (B 36 (B 100 (B 228 (P 37464) (U 228 259 (B 320 (B 500 (B 448 (P 10228) (U 448 31 (D 448 487 (D 259 479 (Ms [190] (f 190)))))) (d 228 500)) (u 320 31)))) (d 100 118)) (D 36 118 (U 82 268 (D 278 350 (d 72 120)))))) (D 46 190 (U 144 259 (B 447 (B 178 (P 116041) (d 178 190)) (d 46 447))))) (u 272 234))) (U 244 259 (B 272 (B 278 (B 46 (P 37440) (D 46 190 (D 144 244 (U 144 259 (U 144 268 (D 144 503 (B 494 (P 15936) (d 234 494)))))))) (D 278 503 (B 314 (B 504 (B 304 (P 5136) (B 160 (P 9361) (u 160 31))) (D 120 504 (U 384 31 (D 259 415 (D 278 415 (D 156 190 (d 34 234))))))) (D 314 379 (u 65 190))))) (u 272 234)))) (D 54 190 (D 136 234 (U 98 268 (D 98 379 (B 272 (P 37440) (u 272 136))))))))) (U 192 31 (U 192 259 (B 34 (O 370 [31] (B 354 (O 498 [31] (B 98 (P 5905) (D 98 379 (U 281 192 (O 488 [31] (P 35269) (D 192 488 (D 296 379 (D 83 223 (u 140 98)))))))) (D 192 498 (D 306 379 (D 73 223 (d 150 190))))) (d 354 379)) (d 370 379)) (D 34 190 (d 156 223)))))) (U 224 31 (U 224 259 (D 120 255 (D 190 255 (D 65 379 (D 65 483 (B 34 (B 384 (P 5905) (d 384 418)) (U 34 65 (D 34 190 (D 34 314 (D 34 418 (D 34 483 (U 156 259 (U 280 224 (B 317 (P 5924) (D 280 317 (U 37 384 (P 802))))))))))))))))))) (D 190 510 (u 320 31))))) (B 384 (B 258 (B 399 (B 415 (B 447 (B 510 (B 385 (B 129 (B 386 (B 382 (B 398 (P 34584) (B 36 (B 411 (B 100 (P 34590) (U 100 267 (B 427 (B 46 (B 80 (P 34596) (d 80 120)) (d 46 190)) (D 267 427 (u 160 31))))) (D 267 411 (D 144 190 (B 84 (B 68 (B 314 (P 34598) (B 402 (B 274 (B 278 (P 34608) (B 131 (B 508 (B 380 (P 4248) (D 120 380 (u 260 144))) (D 120 508 (d 388 398))) (D 131 411 (D 280 314 (d 34 46))))) (d 274 314)) (d 144 402))) (U 68 411 (D 31 479 (U 448 46 (d 398 494))))) (U 84 267 (D 31 351 (u 320 190))))))) (D 36 190 (U 36 267 (B 443 (B 84 (B 314 (P 34598) (B 411 (B 478 (B 479 (B 350 (P 34591) (B 392 (B 136 (B 508 (B 220 (P 4951) (B 168 (B 424 (P 4958) (B 176 (B 76 (B 435 (B 419 (P 5006) (B 144 (B 400 (P 4982) (U 400 36 (B 140 (P 4628) (d 140 190)))) (d 144 154))) (B 274 (B 278 (P 34608) (D 278 350 (u 72 36))) (u 274 36))) (D 76 220 (d 144 154))) (d 176 190))) (d 168 190))) (D 120 508 (d 388 398))) (d 136 154)) (u 392 36))) (D 31 479 (D 267 479 (D 398 479 (U 448 36 (U 81 36 (B 253 (B 225 (P 34400) (B 185 (P 256094) (B 350 (P 278192) (d 350 479)))) (D 81 253 (d 172 190))))))))) (D 398 478 (u 80 36))) (u 411 36))) (U 84 267 (D 31 351 (u 320 190)))) (D 154 443 (d 289 303))))))) (D 120 382 (B 80 (B 431 (B 255 (B 46 (B 36 (B 131 (P 265254) (U 131 120 (B 118 (B 54 (P 265230) (D 54 190 (D 54 382 (U 328 131 (d 267 459))))) (D 118 382 (u 264 131))))) (D 36 190 (U 36 267 (D 262 303 (B 84 (B 257 (B 443 (B 419 (P 254455) (B 131 (P 254574) (u 131 36))) (d 41 443)) (u 257 190)) (u 84 267)))))) (D 46 190 (D 46 382 (U 144 262 (U 144 267 (B 257 (B 138 (B 479 (P 39625) (d 31 479)) (d 138 190)) (u 257 190))))))) (D 31 255 (D 120 255 (D 190 255 (U 224 262 (U 224 267 (U 65 262 (D 65 491 (B 452 (P 183736) (D 452 486 (D 34 190 (D 34 426 (P 1642))))))))))))) (D 267 431 (d 164 190))) (d 80 120)))) (U 386 120 (B 264 (B 398 (B 54 (B 118 (P 34800) (B 389 (B 260 (B 396 (B 397 (B 268 (P 34704) (B 137 (B 411 (B 123 (P 120264) (d 120 123)) (d 386 411)) (U 137 118 (D 31 255 (u 224 267))))) (B 34 (B 98 (B 404 (B 276 (B 284 (P 34734) (B 407 (B 406 (P 34728) (d 386 406)) (d 386 407))) (B 132 (B 426 (B 362 (B 149 (P 16422) (B 142 (B 314 (P 30978) (D 314 506 (U 192 31 (U 192 267 (D 149 223 (d 386 459)))))) (d 142 190))) (D 362 506 (U 144 267 (d 386 411)))) (d 386 426)) (u 132 120))) (B 137 (B 136 (P 31776) (u 136 118)) (d 137 397))) (d 98 118)) (U 34 397 (D 267 431 (d 164 190))))) (B 137 (B 411 (B 123 (P 120264) (d 120 123)) (d 386 411)) (U 137 118 (D 31 255 (u 224 267))))) (U 260 120 (B 411 (B 459 (B 451 (B 449 (P 103227) (B 137 (B 136 (B 51 (P 103083) (U 51 260 (B 328 (P 103153) (u 328 51)))) (u 136 118)) (U 137 118 (D 31 255 (u 224 267))))) (D 386 451 (U 65 190 (D 31 255 (u 224 267))))) (D 267 459 (D 386 459 (U 192 31 (D 73 223 (d 150 190)))))) (d 386 411)))) (U 389 120 (B 53 (B 247 (B 136 (P 270242) (u 136 118)) (d 118 247)) (U 53 386 (d 389 439)))))) (D 54 190 (D 136 506 (B 406 (B 176 (B 260 (B 268 (P 14538) (B 154 (B 255 (P 270516) (D 31 255 (u 224 267))) (d 136 154))) (U 260 120 (U 260 136 (Ms [319] (B 224 (B 236 (P 4561) (D 136 236 (U 100 267 (U 100 386 (D 260 367 (P 161427)))))) (u 224 267)))))) (d 176 190)) (d 386 406))))) (d 386 398)) (d 264 267)))) (U 129 120 (B 127 (B 383 (B 97 (B 386 (B 117 (B 398 (P 28471) (B 36 (B 100 (B 101 (P 28255) (B 319 (B 314 (P 242935) (U 314 129 (D 267 443 (d 176 190)))) (d 267 319))) (U 100 129 (U 100 267 (B 53 (P 244975) (B 314 (P 26215) (U 314 129 (D 267 443 (d 176 190)))))))) (U 36 129 (D 36 190 (U 36 267 (B 255 (P 270248) (d 36 255))))))) (B 274 (B 278 (B 402 (B 406 (P 28351) (B 100 (B 36 (P 28231) (D 36 117 (D 81 249 (d 168 190)))) (d 100 117))) (B 41 (B 319 (P 245095) (d 267 319)) (D 41 249 (U 41 402 (u 208 267))))) (U 278 129 (B 100 (B 36 (B 410 (P 28231) (B 319 (B 49 (P 245215) (D 49 117 (D 49 249 (U 68 129 (U 68 410 (P 26815)))))) (d 267 319))) (D 36 117 (D 81 249 (d 168 190)))) (d 100 117)))) (U 274 129 (B 41 (B 319 (B 390 (P 245095) (u 390 120)) (d 267 319)) (U 41 274 (d 267 315)))))) (U 386 120 (B 278 (B 319 (B 224 (B 236 (P 35520) (B 41 (B 406 (B 260 (P 245089) (U 260 120 (U 260 129 (U 260 249 (D 236 509 (Ms [315] (B 313 (P 267426) (d 273 313)))))))) (d 386 406)) (D 41 249 (u 208 267)))) (d 224 249)) (d 267 319)) (U 278 129 (d 386 407))))) (D 97 249 (D 152 190 (U 38 129 (Ms [303] (B 255 (B 319 (B 45 (P 275604) (B 311 (P 274884) (D 38 311 (B 260 (P 275598) (U 260 120 (U 260 152 (U 260 249 (D 45 509 (U 464 38 (D 260 502 (P 97))))))))))) (d 38 319)) (d 31 255))))))) (d 120 383)) (d 31 127)))) (U 385 120 (B 125 (B 255 (B 130 (B 141 (P 270290) (B 136 (B 412 (B 398 (P 4944) (B 407 (B 403 (B 147 (P 269570) (B 144 (B 148 (B 404 (P 4968) (B 413 (B 109 (P 80280) (B 132 (P 75936) (u 132 120))) (d 385 413))) (d 148 190)) (d 144 147))) (d 385 403)) (d 385 407))) (B 431 (B 80 (B 36 (P 4946) (D 36 190 (U 36 267 (U 36 385 (B 426 (P 9986) (B 290 (P 4776) (u 290 141))))))) (d 80 120)) (D 267 431 (d 164 190)))) (d 136 141))) (u 130 120)) (D 31 255 (u 224 267))) (d 120 125)))) (D 120 510 (D 190 510 (U 320 31 (D 267 351 (D 84 510 (B 504 (B 496 (B 464 (B 432 (B 45 (B 304 (B 400 (B 316 (B 317 (B 445 (P 40349) (B 224 (B 144 (B 236 (B 237 (B 109 (B 111 (B 239 (P 40352) (B 301 (B 296 (Ms [380] (B 303 (B 300 (P 40362) (D 300 445 (D 300 510 (U 145 320 (Ms [215,245] (P 40526)))))) (D 267 303 (D 36 190 (D 36 445 (D 36 510 (P 80669))))))) (U 296 84 (d 120 380))) (d 301 445))) (B 173 (B 172 (B 168 (P 40358) (u 168 84)) (d 172 190)) (u 173 320))) (B 172 (B 168 (B 239 (P 40358) (D 109 239 (u 130 120))) (u 168 84)) (d 172 190))) (B 301 (B 296 (Ms [380] (B 303 (B 300 (P 40362) (D 300 445 (D 300 510 (U 145 320 (P 76440))))) (D 267 303 (D 36 237 (U 36 320 (D 36 510 (P 40378))))))) (U 296 84 (d 120 380))) (d 301 445))) (D 236 510 (D 274 351 (B 301 (B 296 (Ms [380] (B 303 (B 300 (P 40362) (D 300 445 (D 300 510 (U 145 320 (P 40416))))) (D 267 303 (D 36 190 (D 36 236 (U 36 320 (D 36 445 (D 36 510 (Ms [221] (P 40394)))))))))) (U 296 84 (d 120 380))) (d 301 445))))) (u 144 320)) (u 224 31))) (B 224 (B 144 (B 253 (B 236 (B 237 (B 109 (B 111 (B 239 (P 40352) (B 300 (B 296 (B 416 (P 40366) (u 416 31)) (u 296 84)) (d 300 317))) (B 300 (B 296 (P 162096) (u 296 84)) (d 300 317))) (B 172 (B 168 (B 239 (P 40358) (D 109 239 (u 130 120))) (u 168 84)) (d 172 190))) (B 172 (B 168 (B 431 (B 416 (P 40360) (u 416 31)) (d 426 431)) (u 168 84)) (d 172 190))) (D 236 510 (D 274 351 (B 168 (B 431 (B 416 (P 40360) (u 416 31)) (d 426 431)) (u 168 84))))) (D 84 253 (D 120 253 (U 169 320 (U 133 320 (P 46198)))))) (u 144 320)) (u 224 31))) (D 316 510 (B 239 (B 144 (B 253 (B 236 (B 237 (B 109 (B 111 (P 40352) (B 296 (P 162096) (u 296 84))) (B 172 (B 168 (P 40358) (u 168 84)) (d 172 190))) (B 172 (B 168 (B 431 (B 416 (B 445 (P 40360) (D 316 445 (u 129 120))) (u 416 31)) (d 426 431)) (u 168 84)) (d 172 190))) (D 236 510 (D 274 351 (Ms [377] (P 270674))))) (D 84 253 (D 120 253 (U 169 320 (P 45389))))) (u 144 320)) (d 194 239)))) (D 400 510 (B 172 (B 168 (B 224 (B 253 (B 239 (B 173 (B 237 (P 40358) (B 303 (P 275604) (D 267 303 (D 36 110 (D 36 237 (D 74 351 (P 185606))))))) (U 173 320 (B 303 (P 165601) (D 267 303 (D 36 173 (U 36 320 (U 36 400 (D 36 493 (D 36 510 (P 40412)))))))))) (D 110 239 (U 129 120 (U 129 320 (P 85773))))) (D 84 253 (D 120 253 (U 169 320 (U 133 320 (P 46198)))))) (u 224 31)) (u 168 84)) (d 172 190)))) (D 304 510 (B 224 (B 144 (B 253 (B 239 (B 111 (P 194966) (P 162096)) (D 206 239 (U 33 84 (U 33 320 (P 243031))))) (D 84 253 (D 120 253 (U 169 320 (U 133 304 (U 133 320 (Ms [215] (P 40527)))))))) (u 144 320)) (u 224 31)))) (U 45 320 (B 144 (B 253 (B 176 (B 416 (B 220 (B 221 (P 40370) (D 84 221 (U 137 320 (P 56208)))) (D 84 220 (D 220 510 (D 136 190 (U 136 320 (P 55488)))))) (u 416 31)) (d 176 190)) (d 45 253)) (u 144 45)))) (D 432 510 (D 78 351 (Ms [407] (B 236 (B 224 (B 144 (Ms [500] (B 253 (B 111 (B 239 (B 45 (B 237 (B 109 (P 40352) (B 172 (B 168 (P 40358) (u 168 84)) (d 172 190))) (P 242815)) (U 45 320 (P 80510))) (D 78 239 (U 161 84 (U 161 320 (Ms [317] (P 76560)))))) (D 78 111 (U 33 390 (P 162600)))) (D 84 253 (D 120 253 (U 169 320 (U 133 320 (P 40559))))))) (u 144 78)) (u 224 31)) (u 236 273)))))) (D 320 464 (D 464 510 (U 144 267 (D 144 510 (B 224 (B 416 (B 109 (B 77 (B 236 (B 237 (B 239 (B 493 (P 40377) (D 320 493 (B 200 (B 204 (B 304 (B 207 (P 40382) (B 140 (B 392 (P 40412) (d 392 411)) (d 140 190))) (P 80856)) (D 204 493 (D 204 510 (U 289 84 (U 289 144 (D 320 373 (P 41095))))))) (D 200 493 (U 293 144 (P 45476)))))) (D 46 239 (B 205 (B 460 (B 304 (P 186386) (U 304 193 (D 320 497 (D 464 497 (U 33 84 (U 33 390 (P 40478))))))) (d 460 510)) (d 193 205)))) (P 75470)) (D 236 510 (d 274 351))) (U 77 144 (D 77 351 (D 84 221 (U 137 320 (Ms [377] (P 71299))))))) (U 109 144 (D 84 253 (D 120 253 (U 169 320 (U 133 320 (P 41920))))))) (u 416 31)) (u 224 31))))))) (d 496 510)) (d 120 504)))))))) (D 190 447 (d 257 267))) (d 31 415)) (D 267 399 (u 132 120))) (d 258 267)) (U 384 31 (D 267 415 (d 148 190))))) (D 48 120 (D 48 190 (O 148 [11] (B 168 (B 255 (O 508 [11] (O 509 [11] (O 253 [11] (B 488 (B 352 (B 504 (O 149 [11] (B 152 (P 40512) (D 152 190 (U 38 72 (O 132 [11] (Ms [207] (O 492 [11] (P 41832) (P 82152))) (u 132 72))))) (U 149 72 (B 152 (P 80832) (D 152 190 (D 152 221 (U 38 72 (U 69 48 (B 130 (B 490 (P 82152) (D 72 490 (U 418 69 (D 38 487 (P 41786))))) (u 130 72))))))))) (D 48 504 (D 72 504 (D 120 504 (U 384 31 (D 142 415 (U 273 72 (O 236 [11] (O 149 [11] (P 41832) (U 149 72 (D 149 415 (U 266 48 (P 82152))))) (u 236 273))))))))) (U 352 31 (U 352 142 (D 48 383 (D 72 383 (D 120 383 (D 72 494 (O 452 [11] (Ms [498,500] (O 260 [11] (B 504 (P 1599) (D 48 504 (D 72 504 (D 120 504 (D 352 504 (D 456 494 (U 384 31 (D 38 311 (B 185 (P 41917) (d 48 185)))))))))) (d 260 263))) (d 452 494))))))))) (D 72 488 (U 416 31 (D 48 447 (D 142 447 (D 190 447 (U 305 72 (U 257 72 (O 194 [11] (O 226 [11] (B 185 (P 69660) (D 48 185 (D 185 447 (D 137 447 (U 262 72 (U 262 120 (O 452 [11] (P 1598) (U 452 48 (D 416 500 (U 84 137 (P 1640))))))))))) (U 226 257 (D 416 483 (B 152 (P 5961) (U 152 67 (D 152 190 (D 72 219 (U 38 72 (U 38 329 (D 147 447 (P 6625))))))))))) (U 194 48 (U 194 305 (D 416 499 (B 494 (P 18369) (d 142 494)))))))))))))) (D 48 253 (D 72 253 (D 120 253 (B 488 (B 352 (B 504 (B 152 (B 147 (P 80832) (U 147 72 (B 447 (B 296 (B 440 (B 424 (P 40513) (B 67 (B 384 (P 247230) (u 384 48)) (d 67 219))) (D 48 440 (B 492 (P 41833) (D 392 492 (u 100 147))))) (U 296 133 (U 296 147 (D 48 443 (B 456 (B 479 (P 46877) (D 31 479 (D 142 479 (D 147 479 (D 205 479 (D 219 479 (D 395 479 (U 448 48 (U 332 48 (D 274 443 (U 260 48 (P 976)))))))))))) (u 456 48)))))) (D 31 447 (u 416 72))))) (D 152 190 (D 152 253 (U 38 72 (B 130 (Ms [231] (B 147 (B 490 (P 82152) (D 72 490 (B 169 (P 87192) (D 169 253 (U 84 418 (D 48 502 (P 16610))))))) (U 147 72 (D 152 219 (U 67 48 (B 472 (B 226 (P 82886) (P 86006)) (d 72 472))))))) (u 130 72)))))) (D 48 504 (D 72 504 (D 120 504 (U 384 31 (D 133 415 (D 142 415 (U 273 72 (B 147 (P 104785) (U 147 72 (D 147 415 (U 268 48 (P 41833))))))))))))) (U 352 31 (U 352 142 (D 72 383 (D 120 383 (D 72 494 (B 152 (P 29095) (D 152 190 (D 152 253 (U 152 352 (U 38 72 (D 38 311 (D 38 422 (D 72 504 (P 758))))))))))))))) (D 72 488 (U 416 31 (D 48 447 (D 133 447 (D 142 447 (D 181 447 (D 190 447 (U 305 72 (U 257 72 (B 152 (B 153 (P 46995) (D 153 253 (D 153 447 (U 100 266 (P 20101))))) (D 152 190 (D 152 253 (U 152 257 (U 38 72 (U 38 329 (P 1670))))))))))))))))))))) (D 48 509 (D 72 509 (D 120 509 (B 504 (B 415 (B 259 (B 258 (B 152 (P 269844) (D 152 190 (D 152 509 (U 38 72 (B 132 (B 275 (P 269820) (U 275 72 (B 456 (B 412 (P 206893) (D 152 412 (D 412 509 (D 260 389 (D 260 461 (D 260 509 (U 97 142 (P 99507)))))))) (u 456 48)))) (u 132 72)))))) (U 258 48 (U 258 72 (U 258 120 (B 162 (B 265 (P 210625) (U 265 48 (D 265 461 (D 265 509 (U 196 306 (B 410 (P 9484) (D 258 410 (D 152 190 (D 38 502 (P 522)))))))))) (d 162 190)))))) (U 259 72 (U 259 120 (B 130 (B 352 (P 192365) (u 352 31)) (u 130 72))))) (d 389 415)) (d 504 509)))))) (D 48 508 (D 72 508 (D 120 508 (B 127 (B 110 (B 100 (B 228 (P 15264) (D 228 508 (B 383 (B 366 (P 15265) (D 72 366 (Ms [319] (B 314 (P 6508) (d 48 314))))) (D 31 383 (u 352 142))))) (Ms [486] (B 230 (P 16800) (D 100 230 (u 130 72))))) (D 72 110 (D 38 190 (D 152 508 (B 224 (B 251 (P 15278) (D 72 251 (D 120 251 (U 131 356 (D 38 487 (U 449 48 (P 5241))))))) (u 224 31)))))) (d 31 127)))))) (d 72 255)) (d 168 190)) (d 148 190))))) (D 52 190 (B 320 (B 255 (B 504 (B 352 (B 509 (B 253 (B 508 (B 144 (B 156 (B 496 (B 141 (P 40392) (B 40 (B 488 (P 40512) (B 132 (B 356 (B 228 (P 41952) (B 147 (B 145 (P 42240) (Ms [237] (B 192 (B 448 (B 464 (P 40346) (B 51 (P 42026) (B 493 (B 257 (P 56312) (U 257 190 (d 51 447))) (d 141 493)))) (d 448 488)) (u 192 52)))) (B 192 (B 448 (P 42026) (d 448 488)) (u 192 52)))) (U 356 138 (d 488 494))) (u 132 120))) (D 40 120 (D 40 190 (U 80 138 (U 80 141 (B 236 (B 224 (B 510 (B 239 (P 86) (D 40 239 (D 138 239 (D 141 239 (B 181 (B 328 (P 40638) (U 328 52 (U 328 150 (D 80 380 (D 120 380 (D 80 478 (U 260 98 (P 1946)))))))) (D 52 181 (u 129 40))))))) (d 52 510)) (u 224 31)) (D 40 236 (d 196 221))))))))) (B 40 (B 149 (P 40512) (B 132 (B 356 (B 228 (P 41232) (B 492 (B 364 (P 42264) (B 447 (B 445 (B 288 (P 40801) (U 288 31 (U 288 149 (D 288 496 (D 52 319 (D 52 437 (U 267 208 (u 385 120)))))))) (D 149 445 (D 296 364 (D 68 228 (u 160 31))))) (D 31 447 (D 416 496 (d 80 120))))) (D 228 492 (U 264 52 (U 264 149 (B 447 (P 40801) (d 138 447))))))) (U 356 138 (B 251 (B 507 (P 80832) (d 138 507)) (d 120 251)))) (u 132 120))) (D 40 120 (D 40 190 (U 80 138 (D 80 496 (U 416 31 (D 52 447 (D 190 447 (D 40 447 (D 150 447 (U 395 80 (U 257 120 (U 257 80 (B 221 (P 40514) (D 80 221 (B 456 (P 25073) (u 456 52)))))))))))))))))) (D 156 190 (B 80 (B 336 (B 496 (B 173 (P 40398) (B 249 (B 505 (P 45432) (D 120 505 (U 385 52 (B 132 (B 244 (P 50472) (D 52 244 (U 192 31 (U 192 34 (D 192 505 (D 156 223 (P 66680))))))) (u 132 120))))) (D 120 249 (u 129 52)))) (B 72 (B 328 (B 181 (P 40518) (D 52 181 (U 129 34 (U 129 120 (P 40632))))) (U 328 52 (D 120 380 (U 260 138 (P 71400))))) (u 72 34))) (U 336 34 (U 336 138 (B 45 (B 192 (P 40346) (U 192 31 (U 192 34 (U 192 52 (D 192 474 (D 138 223 (D 156 223 (B 510 (P 7016) (d 34 510))))))))) (U 45 336 (D 52 381 (D 120 381 (U 329 34 (B 510 (P 35814) (d 34 510)))))))))) (u 80 34)))) (D 144 190 (B 496 (B 336 (B 141 (B 173 (P 40398) (B 224 (B 510 (B 239 (P 80) (D 46 239 (D 138 239 (D 173 239 (U 193 52 (U 66 52 (U 66 144 (B 482 (B 486 (P 16712) (D 66 486 (P 10976))) (D 66 482 (U 416 31 (D 46 447 (D 138 447 (D 173 447 (D 190 447 (U 309 66 (U 257 66 (U 257 120 (P 635)))))))))))))))))) (d 190 510)) (u 224 31))) (B 472 (B 167 (P 40632) (B 239 (B 224 (B 510 (B 236 (P 80) (B 500 (B 502 (P 10160) (D 52 502 (B 245 (P 50438) (D 52 245 (u 193 46))))) (D 52 500 (U 448 31 (U 448 46 (D 144 479 (D 236 494 (u 258 141)))))))) (d 190 510)) (u 224 31)) (D 167 239 (u 72 52)))) (D 144 472 (U 328 52 (D 120 380 (U 260 138 (U 260 144 (B 167 (P 73560) (U 167 328 (D 46 495 (D 141 495 (D 260 495 (D 398 495 (U 449 52 (U 354 144 (U 97 144 (P 5102))))))))))))))))) (U 336 46 (U 336 138 (D 52 382 (D 120 382 (B 224 (B 482 (P 5919) (B 118 (B 503 (B 119 (P 5195) (D 52 119 (U 67 144 (B 40 (P 6024) (d 40 46))))) (d 52 503)) (D 52 118 (D 66 474 (D 66 482 (U 416 31 (d 46 447))))))) (u 224 31))))))) (d 144 496)))) (D 52 508 (D 120 508 (B 125 (B 377 (B 369 (B 141 (P 71400) (B 353 (B 33 (B 97 (P 71424) (U 97 138 (U 97 388 (B 129 (B 192 (B 40 (P 56306) (D 40 120 (D 40 190 (D 40 235 (D 40 508 (U 80 138 (U 150 97 (D 80 247 (P 11774))))))))) (U 192 31 (D 192 235 (D 192 456 (D 192 485 (D 192 508 (D 141 223 (U 43 388 (U 82 264 (U 82 293 (D 141 431 (D 264 431 (U 290 192 (P 5785)))))))))))))) (u 129 120))))) (U 33 456 (B 150 (P 71520) (u 150 33)))) (U 353 138 (D 456 491 (U 35 388 (B 129 (B 447 (P 57027) (d 31 447)) (d 129 141))))))) (U 369 138 (D 120 507 (D 456 507 (U 387 52 (B 40 (B 144 (P 269838) (D 144 190 (D 144 507 (D 144 508 (B 288 (P 35148) (u 288 31)))))) (D 40 120 (D 40 190 (D 40 507 (D 40 508 (U 80 138 (D 80 369 (P 46294))))))))))))) (D 120 377 (U 257 190 (d 31 447)))) (d 120 125))))) (D 52 253 (D 120 253 (Ms [399] (B 507 (B 185 (B 144 (B 496 (P 85752) (B 40 (B 147 (P 85872) (B 192 (B 448 (P 85826) (u 448 52)) (u 192 31))) (D 40 120 (D 40 190 (D 40 253 (U 80 138 (D 80 496 (U 416 31 (D 52 447 (D 190 447 (D 40 447 (U 395 80 (U 257 120 (U 257 80 (P 46275))))))))))))))) (D 144 190 (D 144 253 (B 496 (B 336 (B 171 (P 85758) (D 138 171 (D 33 109 (D 33 253 (B 510 (P 314) (d 190 510)))))) (U 336 46 (U 336 133 (U 336 138 (D 52 382 (D 120 382 (D 144 469 (U 330 133 (U 262 144 (B 66 (P 70009) (U 66 52 (U 66 133 (U 66 144 (D 66 330 (D 66 463 (P 10164)))))))))))))))) (d 144 496))))) (D 185 253 (U 68 138 (B 369 (B 447 (B 377 (B 288 (B 317 (P 71401) (D 52 317 (B 379 (P 111601) (d 120 379)))) (U 288 31 (U 288 133 (U 288 138 (U 288 201 (U 288 206 (D 52 319 (U 267 68 (P 45980))))))))) (D 120 377 (u 257 190))) (D 31 447 (D 133 447 (D 138 447 (D 185 447 (D 190 447 (U 416 68 (U 314 68 (U 257 120 (P 225)))))))))) (u 369 138))))) (D 120 507 (D 138 507 (D 201 507 (U 387 52 (B 156 (B 322 (B 343 (P 152885) (B 144 (P 134885) (D 144 190 (D 144 439 (D 144 507 (B 463 (P 184944) (D 138 463 (u 325 144)))))))) (U 322 52 (U 322 133 (D 322 507 (D 306 374 (B 40 (P 274878) (u 40 68))))))) (D 156 190 (D 156 253 (D 34 306 (D 34 439 (D 34 507 (D 97 507 (P 131957))))))))))))))))) (D 52 509 (D 120 509 (B 251 (B 506 (B 40 (B 144 (B 147 (P 80832) (B 448 (B 192 (P 80786) (U 192 31 (U 192 52 (D 192 457 (D 138 223 (D 147 223 (D 85 509 (P 5240)))))))) (u 448 31))) (D 144 190 (D 144 509 (Ms [399] (B 448 (B 51 (P 80786) (Ms [249] (B 153 (B 185 (B 169 (P 87192) (D 169 509 (U 340 138 (D 144 478 (B 496 (P 95) (d 144 496)))))) (D 144 185 (D 185 509 (D 41 509 (U 324 51 (U 324 138 (D 52 375 (U 323 144 (Ms [415] (P 86491)))))))))) (d 144 153)))) (u 448 31)))))) (D 40 120 (D 40 190 (U 40 389 (D 40 509 (U 80 138 (B 224 (B 328 (B 247 (P 5198) (D 80 247 (D 150 247 (D 97 509 (P 206676))))) (U 328 52 (U 328 150 (D 328 457 (D 328 509 (D 40 380 (D 120 380 (D 80 478 (U 129 40 (U 129 80 (U 129 120 (B 281 (P 210361) (D 281 509 (Ms [411] (P 1655))))))))))))))) (u 224 31)))))))) (d 120 506)) (d 120 251))))) (U 352 31 (U 352 138 (D 52 383 (D 120 383 (B 251 (B 40 (B 456 (B 192 (B 51 (P 80786) (D 51 383 (B 160 (B 72 (B 144 (P 80838) (D 144 190 (U 144 263 (U 144 331 (U 144 332 (U 144 352 (B 260 (P 1599) (u 260 51)))))))) (u 72 52)) (u 160 31)))) (U 192 31 (U 192 52 (D 192 490 (D 138 223 (B 508 (P 40518) (d 52 508))))))) (U 456 52 (D 456 490 (D 120 508 (D 352 508 (D 34 383 (U 388 34 (Ms [399,415] (P 270056))))))))) (D 40 120 (D 40 190 (D 40 490 (U 80 138 (U 150 352 (D 80 502 (P 5198)))))))) (d 120 251))))))) (D 120 504 (U 384 31 (U 384 52 (D 138 415 (B 251 (B 40 (B 311 (B 51 (P 274878) (U 51 384 (B 72 (P 260478) (u 72 52)))) (D 52 311 (D 277 311 (U 259 120 (D 259 415 (U 34 384 (B 185 (P 82236) (B 218 (P 85430) (D 138 218 (u 80 34)))))))))) (D 40 120 (D 40 190 (U 40 384 (U 80 138 (D 150 415 (U 265 80 (B 507 (P 119438) (d 138 507))))))))) (d 120 251))))))) (D 31 255 (D 52 255 (D 120 255 (D 138 255 (D 190 255 (B 132 (B 377 (B 381 (B 288 (B 317 (B 305 (B 445 (B 313 (P 71401) (B 280 (B 264 (B 328 (B 349 (P 73567) (D 65 349 (U 284 224 (D 52 508 (D 120 508 (U 388 65 (Ms [399,415] (B 398 (P 34824) (d 138 398))))))))) (U 328 52 (U 328 135 (D 120 380 (D 65 463 (D 138 463 (U 260 224 (Ms [423] (B 289 (P 38380) (d 289 313)))))))))) (u 264 52)) (u 280 65))) (D 52 445 (Ms [489] (B 461 (B 488 (B 328 (B 221 (P 56235) (D 65 221 (D 221 255 (D 156 445 (U 34 393 (B 421 (P 130340) (d 289 421))))))) (U 328 52 (U 328 135 (D 120 380 (D 65 463 (D 138 463 (D 393 463 (U 260 224 (D 260 445 (P 24419)))))))))) (D 224 488 (u 264 65))) (d 65 461))))) (U 305 138 (B 437 (B 384 (B 421 (P 67225) (B 179 (B 483 (P 132673) (D 65 483 (d 418 443))) (D 179 255 (u 76 305)))) (u 384 31)) (d 305 437)))) (D 52 317 (U 265 224 (D 65 489 (B 305 (B 375 (P 45524) (D 52 375 (D 65 375 (D 117 375 (U 258 120 (U 258 224 (P 35274))))))) (d 305 317)))))) (U 288 31 (U 288 65 (U 288 135 (U 288 138 (U 288 203 (D 52 319 (Ms [378] (B 328 (P 37274) (u 328 135)))))))))) (D 65 381 (D 117 381 (D 120 381 (U 264 224 (U 261 224 (D 65 485 (P 1585)))))))) (d 65 377)) (u 132 65)))))))) (U 320 31 (U 320 52 (U 320 138 (U 320 190 (D 120 510 (B 504 (B 253 (B 144 (B 141 (B 156 (B 220 (B 208 (B 221 (P 40394) (B 400 (B 440 (B 432 (B 408 (B 445 (B 412 (P 40396) (D 412 510 (B 204 (B 239 (B 236 (P 40406) (D 236 510 (D 274 351 (d 77 221)))) (d 98 239)) (d 204 221)))) (D 52 445 (B 204 (B 236 (B 224 (B 239 (P 40406) (D 138 239 (P 41222))) (u 224 31)) (D 236 510 (D 274 351 (d 77 221)))) (d 204 221)))) (P 41224)) (D 432 510 (D 78 351 (Ms [221] (f 221))))) (D 440 510 (D 70 351 (Ms [221] (f 221))))) (Ms [221] (f 221)))) (D 208 510 (Ms [221] (B 432 (B 440 (B 445 (B 408 (B 412 (B 413 (P 40396) (B 424 (B 431 (P 162100) (D 138 431 (D 302 431 (D 390 431 (U 293 208 (U 129 52 (U 129 120 (U 129 320 (D 129 413 (D 284 351 (U 67 52 (P 40349)))))))))))) (D 424 510 (D 86 351 (u 265 52))))) (D 412 510 (B 399 (B 424 (B 431 (P 162100) (D 138 431 (D 302 431 (D 390 431 (U 293 208 (U 129 52 (U 129 120 (U 129 320 (Ms [317] (P 40349)))))))))) (D 424 510 (D 86 351 (U 265 98 (D 320 363 (U 43 208 (d 120 251))))))) (d 390 399)))) (D 408 510 (B 172 (B 239 (B 236 (B 173 (B 237 (P 40400) (B 431 (B 416 (P 40402) (u 416 31)) (D 302 431 (u 129 102)))) (U 173 320 (B 399 (P 162100) (d 390 399)))) (D 236 510 (D 274 351 (Ms [125,359] (P 78986))))) (d 102 239)) (d 172 190)))) (D 52 445 (B 399 (P 162100) (d 390 399)))) (D 440 510 (D 70 351 (Ms [411,473] (B 172 (B 239 (B 236 (B 237 (B 173 (P 40400) (U 173 320 (B 399 (P 85771) (d 390 399)))) (P 73598)) (D 236 510 (D 274 351 (Ms [125] (P 75186))))) (D 70 239 (D 138 239 (U 169 320 (P 40378))))) (d 172 190)))))) (D 432 510 (D 78 351 (U 273 138 (P 75629)))))))) (D 220 510 (Ms [311] (B 432 (B 440 (B 413 (B 445 (B 408 (B 400 (P 40396) (D 400 510 (B 207 (B 224 (B 239 (B 237 (P 40406) (B 172 (B 431 (B 428 (B 424 (P 40402) (D 424 510 (D 86 351 (U 265 52 (P 40424))))) (D 428 510 (D 82 351 (P 40540)))) (d 290 431)) (d 172 190))) (D 110 239 (D 138 239 (U 129 52 (U 129 120 (U 129 290 (U 129 372 (P 40646)))))))) (u 224 31)) (D 138 207 (U 69 290 (D 320 359 (U 39 400 (d 52 439)))))))) (D 408 510 (B 207 (B 239 (P 162050) (d 102 239)) (D 138 207 (d 69 351))))) (B 224 (P 121057) (u 224 31))) (P 270564)) (D 440 510 (D 70 351 (Ms [411] (P 269196))))) (D 432 510 (D 78 351 (U 273 138 (P 229520)))))))) (D 156 190 (U 156 320 (D 156 510 (B 224 (B 236 (B 239 (B 173 (B 237 (P 40400) (B 416 (B 445 (B 440 (B 431 (B 432 (B 424 (B 428 (P 40402) (D 428 510 (D 82 351 (U 269 34 (P 40404))))) (D 424 510 (D 86 351 (U 265 34 (U 265 52 (P 40924)))))) (D 432 510 (D 78 351 (U 273 34 (U 273 138 (P 40540)))))) (D 34 431 (D 390 431 (D 41 237 (D 196 476 (D 280 351 (P 40404))))))) (D 440 510 (D 70 351 (U 281 34 (Ms [237] (f 237)))))) (D 156 445 (Ms [237] (f 237)))) (u 416 31))) (U 173 320 (B 464 (B 317 (B 400 (B 432 (B 440 (P 40349) (D 440 510 (D 70 351 (U 281 34 (P 41250))))) (D 432 510 (D 78 351 (U 273 34 (U 273 138 (P 40540)))))) (U 400 34 (D 400 476 (D 76 351 (D 76 493 (P 40540)))))) (D 52 317 (U 265 34 (D 265 351 (D 265 493 (D 86 510 (D 228 510 (D 424 493 (U 69 34 (P 40924)))))))))) (d 320 464)))) (D 34 239 (D 138 239 (B 464 (B 400 (B 432 (B 440 (B 317 (B 445 (P 40349) (D 52 445 (D 156 445 (U 393 34 (P 40490))))) (D 52 317 (U 265 34 (D 265 351 (D 86 510 (Ms [399] (P 40410))))))) (D 440 510 (D 70 239 (U 169 320 (P 40378))))) (D 432 510 (D 78 239 (D 78 351 (U 161 320 (P 40490)))))) (U 400 101 (D 400 476 (D 52 501 (D 320 501 (D 372 501 (D 76 239 (U 449 34 (U 129 120 (P 40646)))))))))) (d 320 464))))) (D 236 510 (D 274 351 (U 77 34 (Ms [411] (P 268592)))))) (u 224 31)))))) (U 141 320 (B 40 (B 445 (B 464 (B 317 (B 432 (B 440 (B 400 (P 40349) (D 400 510 (B 239 (B 224 (P 40358) (u 224 31)) (D 110 239 (d 129 141))))) (D 440 510 (D 70 351 (Ms [411] (P 41970))))) (D 432 510 (D 78 351 (Ms [311] (P 40951))))) (D 52 317 (D 265 351 (D 265 461 (D 86 510 (D 196 510 (P 40424))))))) (d 320 464)) (d 52 445)) (d 40 120)))) (D 144 190 (U 144 320 (D 144 510 (B 224 (B 239 (B 236 (B 141 (B 173 (B 237 (P 40400) (Ms [407] (B 416 (B 431 (B 424 (B 440 (B 428 (B 445 (P 40402) (D 52 445 (P 229440))) (D 428 510 (D 82 351 (U 269 144 (P 67201))))) (D 144 440 (D 440 510 (D 70 351 (Ms [317] (P 40416)))))) (D 424 510 (D 86 351 (U 265 52 (U 265 144 (Ms [399] (P 40410))))))) (D 46 431 (D 138 431 (D 390 431 (U 385 52 (U 385 120 (D 41 237 (U 41 320 (D 196 510 (P 40542)))))))))) (u 416 31)))) (U 173 320 (B 399 (B 413 (B 412 (P 41130) (D 144 412 (D 412 510 (D 268 351 (D 268 493 (D 268 510 (Ms [215,219] (P 96565)))))))) (D 144 413 (d 269 493))) (d 390 399)))) (U 141 320 (P 161354))) (D 236 510 (D 274 351 (U 77 144 (P 41944))))) (D 46 239 (D 138 239 (U 193 52 (Ms [377] (P 288132)))))) (u 224 31)))))) (D 52 253 (D 120 253 (U 133 320 (Ms [207] (B 208 (B 220 (B 476 (B 464 (P 40405) (D 320 464 (D 464 510 (D 144 253 (D 144 510 (P 161354)))))) (D 320 476 (D 476 510 (D 156 253 (D 156 510 (U 34 201 (U 34 453 (P 41967)))))))) (D 220 253 (D 220 510 (U 33 320 (U 33 390 (U 33 458 (P 127666))))))) (D 208 253 (U 45 320 (Ms [219] (P 41967)))))))))) (d 120 504)))))))))) (d 96 120))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_9_6 : Cert := (O 248 [1,2,3,4,5,61,62] (O 92 [1,2,3,4,5,61,62] (O 252 [1,2,3,4,5,61,62] (O 88 [1,2,3,4,5,61,62] (O 79 [1,2,3,4,5,61,62] (Ms [223,239,247,251,253,254,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,487,491,493,494,499,501,502,505,506,508,479,495,503,507,509,510] (O 432 [1,2,3,4,5,61,62] (O 66 [1,2,3,4,5,61,62] (P 25273) (Ms [255,383] (O 288 [2,3,4,5,71] (P 3612) (u 288 66)))) (B 384 (Ms [447] (O 160 [41,71] (O 66 [1,2,3] (O 255 [71] (P 2904) (D 63 255 (P 2905))) (U 66 432 (Ms [255] (P 384)))) (D 160 432 (Ms [255] (P 3606))))) (d 384 432)))) (O 66 [1,2,3] (O 255 [71] (O 160 [41,71] (Ms [223,239,351,367] (O 210 [1,2,3,41,71] (O 129 [1,2,3,71] (Ms [415,431,439,443,445,446] (O 254 [1,2,3,71] (P 284472) (P 284472))) (Ms [463,447] (B 510 (B 254 (P 37512) (O 509 [11,12] (O 381 [11,12] (P 72792) (P 113112)) (d 129 509))) (P 303320)))) (O 254 [2,3] (O 510 [2,3] (O 264 [2,3] (P 302474) (U 264 210 (P 302480))) (d 210 510)) (d 210 254)))) (U 160 79 (Ms [447] (O 510 [1,2,3] (O 382 [1,2,3] (P 284472) (P 289512)) (d 160 510))))) (d 79 255)) (d 66 79))) (O 254 [1,2,5,71] (O 510 [1,2,5] (O 292 [1,2,5,71] (O 129 [1,2,5,71] (O 124 [1,2,5] (O 368 [1,2,5,31,71] (O 143 [1,2,5,31,71] (Ms [415,443,445,446] (O 255 [71] (O 320 [71] (P 30246) (u 320 63)) (D 63 255 (D 88 255 (Ms [367,375] (O 110 [1,2,5,31] (P 35288) (P 35312))))))) (B 255 (B 320 (P 30624) (U 320 63 (U 320 143 (D 88 383 (Ms [247,443,445,446] (O 138 [1,2] (P 23786) (d 138 143))))))) (d 88 255))) (B 320 (B 255 (O 171 [1,2] (P 30624) (P 31344)) (D 63 255 (D 88 255 (Ms [367,375,415,443,445,446] (O 321 [1,2] (P 39246) (P 79566)))))) (d 320 368))) (d 88 124)) (u 129 88)) (u 292 88)) (d 88 510)) (d 88 254))) (B 255 (O 160 [21,22,23,61] (O 240 [21,22,23] (O 224 [21,22,23] (O 88 [21,22,23,61] (O 94 [1,21,22,23,61] (Ms [223,239,247,251] (O 416 [21,22,23,61] (O 506 [1,21,22,23] (O 480 [21,22,23] (O 496 [21,22,23] (O 384 [61] (O 510 [1] (P 5046) (D 252 510 (P 45366))) (U 384 63 (P 15))) (O 510 [1] (O 384 [61] (P 5166) (d 384 496)) (d 496 510))) (O 510 [1] (O 384 [61] (P 5070) (d 384 480)) (d 480 510))) (O 496 [31,32] (O 480 [31,32] (O 384 [61] (P 10086) (d 384 506)) (d 480 506)) (d 496 506))) (O 510 [1] (O 506 [1,21,22] (O 496 [21,22] (B 320 (P 5052) (U 320 63 (P 5054))) (d 416 496)) (d 416 506)) (d 416 510)))) (O 464 [21,22] (O 400 [21,22] (O 506 [21,22] (B 510 (B 384 (O 496 [21,22] (P 5070) (P 5190)) (U 384 63 (U 384 94 (O 496 [21,22] (O 239 [21,22] (P 5072) (P 5192)) (d 384 496))))) (D 94 510 (D 252 510 (Ms [351] (B 192 (O 472 [21,22] (O 496 [21,22] (B 157 (B 477 (B 223 (P 40335) (D 94 223 (U 129 258 (Ms [381] (B 413 (O 408 [21,22] (P 40337) (d 408 510)) (d 129 413)))))) (P 45374)) (U 157 258 (P 206646))) (d 416 496)) (d 472 510)) (u 192 63)))))) (O 496 [31] (B 384 (P 10110) (u 384 94)) (d 496 506))) (B 510 (O 506 [21] (O 488 [21] (P 5190) (P 5310)) (d 400 506)) (d 94 510))) (O 74 [21] (B 510 (O 506 [21] (B 384 (P 5094) (d 384 464)) (d 464 506)) (d 464 510)) (d 74 94)))) (D 88 252 (O 174 [1,31] (O 510 [1] (O 506 [1,23] (O 496 [23,31] (B 320 (O 464 [31] (O 186 [1,23] (P 5076) (P 20292)) (O 186 [1,23] (P 5196) (P 20196))) (U 320 63 (U 320 164 (D 88 383 (Ms [431,439] (O 274 [1,31] (P 260894) (U 274 164 (P 37567)))))))) (B 320 (O 186 [1] (P 5292) (P 20172)) (u 320 164))) (D 88 506 (O 496 [31] (O 464 [31] (B 320 (P 10836) (U 320 63 (U 320 164 (D 320 506 (P 10352))))) (d 464 506)) (d 496 506)))) (d 88 510)) (d 164 174)))) (d 224 252)) (d 240 252)) (d 160 252)) (d 252 255))) (O 72 [21,22] (O 254 [1,5,71] (O 504 [1,5,21,22] (O 252 [1,5,71] (O 104 [1,5,21,22] (O 510 [1,5] (O 110 [1,5,21,22] (O 508 [1,5] (O 208 [21,22,71] (O 255 [71] (O 144 [21,22,71] (O 464 [21,22] (O 400 [21,22] (O 472 [21,22] (B 384 (P 246) (U 384 63 (U 384 92 (O 232 [1,5,21,22,71] (O 238 [1,5,21,22,71] (O 239 [21,22,71] (P 248) (P 250)) (P 40568)) (B 296 (B 343 (P 186) (O 368 [22] (P 274) (P 1690))) (D 296 447 (O 286 [1] (B 96 (P 140) (d 96 232)) (D 286 447 (u 161 92))))))))) (B 384 (P 966) (u 384 92))) (O 472 [21] (P 270) (d 400 472))) (B 384 (O 392 [21] (P 270) (P 990)) (d 384 464))) (O 472 [21] (B 464 (P 247) (D 144 464 (u 320 63))) (d 144 472))) (D 63 255 (D 92 255 (O 472 [21,22] (O 272 [21,22] (O 464 [21,22] (O 400 [21,22] (P 247) (P 271)) (d 192 464)) (U 272 163 (U 272 192 (O 392 [21] (P 271) (P 991))))) (D 192 472 (U 280 163 (P 967))))))) (B 383 (O 472 [21] (B 384 (B 272 (P 247) (O 456 [21] (O 392 [21] (O 328 [21] (P 271) (P 991)) (B 324 (P 991) (B 255 (B 132 (P 990) (U 132 272 (O 75 [1,5] (P 1086) (u 75 404)))) (d 63 255)))) (O 296 [1,5] (O 96 [1,5] (P 175) (U 96 272 (P 21169))) (u 296 208)))) (U 384 63 (U 384 92 (D 208 476 (D 268 447 (O 366 [1,5] (O 360 [1,5,21] (B 367 (P 250) (D 268 367 (U 99 384 (Ms [247,251] (O 150 [1,5,21] (P 32406) (D 150 447 (d 297 367))))))) (P 240770)) (D 268 366 (U 98 384 (O 232 [14,21] (P 15128) (P 15248)))))))))) (D 208 472 (P 967))) (D 63 383 (D 92 383 (U 291 208 (D 320 499 (O 496 [1,5] (O 432 [1,5] (P 54) (D 432 499 (P 21048))) (d 208 496)))))))) (D 92 508 (O 144 [21,22,71] (O 472 [21,22] (O 464 [21,22] (O 208 [21,22,71] (O 255 [71] (P 20886) (D 63 255 (D 92 255 (P 20887)))) (D 208 508 (B 383 (P 20887) (D 63 383 (D 92 383 (D 300 383 (U 291 208 (D 320 499 (P 20910))))))))) (d 464 508)) (d 472 508)) (d 144 508)))) (O 255 [71] (O 508 [14] (O 200 [21,71] (O 136 [21,71] (B 384 (O 456 [21] (O 392 [21] (O 472 [21] (P 270) (P 990)) (B 468 (P 990) (P 1710))) (B 388 (P 1710) (O 96 [14] (O 152 [71] (P 294) (P 295)) (d 96 110)))) (U 384 63 (U 384 92 (U 384 110 (O 456 [21] (O 228 [14,21,71] (O 246 [21,71] (O 247 [21,71] (P 1688) (P 1690)) (B 375 (P 1690) (B 251 (P 1712) (B 378 (P 1714) (O 117 [14] (P 42008) (d 117 375)))))) (D 228 494 (D 266 447 (B 140 (P 1692) (D 140 447 (D 140 476 (P 235856))))))) (d 384 456)))))) (B 456 (B 472 (P 271) (D 136 472 (P 1687))) (D 136 456 (u 320 63)))) (B 472 (B 384 (B 264 (P 271) (O 96 [14] (B 408 (P 294) (D 264 408 (u 144 110))) (d 96 110))) (U 384 63 (U 384 92 (U 384 110 (D 200 476 (D 200 494 (D 276 447 (P 306246)))))))) (D 200 472 (u 272 110)))) (D 92 508 (O 136 [21,71] (O 472 [21] (O 456 [21] (O 200 [21,71] (P 20910) (D 200 508 (P 20911))) (d 456 508)) (d 472 508)) (d 136 508)))) (D 63 255 (D 92 255 (D 110 255 (B 272 (B 464 (O 472 [21] (O 508 [14] (B 336 (P 40567) (U 336 163 (D 145 499 (D 192 499 (O 466 [14] (O 416 [14] (P 5891) (u 416 92)) (d 192 466)))))) (D 92 508 (D 192 508 (B 336 (P 61207) (U 336 163 (D 336 508 (D 145 499 (D 192 499 (D 416 499 (O 441 [21] (P 66247) (d 145 441))))))))))) (D 192 472 (U 280 163 (D 145 443 (U 298 192 (O 508 [14] (P 151) (d 472 508))))))) (d 192 464)) (u 272 110))))))) (D 92 510 (O 152 [21,22,71] (O 192 [71] (O 496 [14,21,22] (O 288 [14,71] (O 240 [14,21,22,71] (O 208 [21,22,71] (O 144 [21,22,71] (O 224 [14,71] (O 96 [14] (O 157 [71] (P 40334) (P 40340)) (D 96 510 (O 157 [71] (P 202478) (u 157 96)))) (D 224 510 (B 476 (O 472 [21,22] (O 464 [21,22] (B 477 (P 74792) (D 92 477 (B 157 (O 408 [21,22] (B 444 (P 40336) (D 444 510 (U 66 385 (O 109 [21,22] (P 40350) (P 40470))))) (d 408 477)) (d 157 477)))) (d 464 510)) (d 472 510)) (d 476 510)))) (D 144 510 (O 352 [14] (O 96 [14] (O 224 [14] (B 285 (P 40340) (P 40454)) (D 224 510 (P 202484))) (u 96 144)) (u 352 144)))) (D 208 510 (O 184 [14,21] (O 188 [14] (O 352 [14] (O 96 [14] (B 157 (P 40332) (B 272 (P 40340) (D 272 510 (O 109 [14] (P 40374) (u 109 272))))) (D 96 510 (B 157 (P 202476) (u 157 96)))) (d 352 510)) (D 188 510 (B 384 (B 445 (O 408 [21] (B 415 (B 413 (B 96 (P 40336) (D 96 510 (B 285 (B 272 (O 472 [21] (B 477 (P 40341) (D 92 477 (D 208 477 (U 269 96 (P 40567))))) (d 472 510)) (u 272 96)) (u 285 96)))) (B 96 (B 272 (P 40340) (D 272 413 (U 141 322 (P 40428)))) (u 96 413))) (B 285 (B 272 (P 40340) (D 272 415 (P 40460))) (d 285 415))) (D 408 510 (B 272 (B 96 (B 285 (P 40340) (B 109 (P 40351) (P 202327))) (d 96 102)) (U 272 102 (d 322 374))))) (D 188 445 (u 257 92))) (u 384 63)))) (d 184 510)))) (D 240 510 (B 476 (O 472 [21] (B 144 (B 477 (B 352 (B 157 (P 40335) (B 272 (B 336 (P 40341) (D 336 510 (B 96 (O 312 [21] (B 316 (P 40338) (D 316 510 (B 415 (B 384 (O 408 [21] (P 40343) (P 41063)) (u 384 63)) (d 157 415)))) (P 41058)) (u 96 157)))) (D 272 510 (B 109 (P 40566) (u 109 272))))) (D 352 510 (P 79880))) (D 92 477 (B 157 (B 444 (B 352 (B 188 (P 40333) (D 188 510 (O 408 [21] (B 96 (P 40336) (d 96 240)) (d 408 477)))) (D 352 510 (B 285 (B 272 (O 408 [21] (P 40342) (d 408 477)) (d 272 477)) (d 285 477)))) (D 444 510 (U 66 385 (P 83850)))) (d 157 477)))) (D 144 240 (U 144 270 (D 144 510 (B 285 (B 477 (B 336 (P 40341) (D 336 510 (O 312 [21] (B 445 (B 316 (P 40339) (D 316 510 (O 296 [21] (P 78624) (u 296 144)))) (P 45369)) (D 312 510 (P 202482))))) (d 144 477)) (u 285 96)))))) (d 472 510)) (d 476 510)))) (u 288 92)) (d 496 510)) (u 192 63)) (d 152 510)))) (O 510 [1] (O 255 [71] (B 384 (B 508 (O 136 [71] (O 118 [1] (O 472 [22] (B 392 (B 456 (P 270) (O 102 [1,22] (O 152 [22,71] (O 103 [22] (P 294) (P 1728)) (B 103 (P 295) (u 103 152))) (O 152 [71] (P 40614) (u 152 102)))) (O 192 [71] (B 488 (O 288 [71] (O 158 [1,71] (B 480 (P 134) (B 87 (O 208 [22,71] (O 215 [71] (P 180) (P 186)) (B 343 (P 186) (P 1500))) (U 87 392 (D 92 479 (U 387 104 (d 480 491)))))) (B 480 (P 140) (O 207 [22] (O 208 [22] (O 304 [22] (P 84) (P 1644)) (B 292 (P 1644) (u 292 208))) (B 87 (B 208 (P 180) (P 1500)) (U 87 392 (D 207 479 (u 272 104))))))) (u 288 92)) (d 104 488)) (u 192 63))) (B 392 (P 1686) (d 392 472))) (B 392 (O 472 [22] (B 456 (P 40590) (O 152 [22,71] (O 101 [22] (P 40614) (P 42048)) (B 468 (P 966) (B 240 (P 750) (P 42048))))) (P 42006)) (u 392 118))) (O 118 [1] (B 456 (O 472 [22] (P 271) (D 136 472 (P 1687))) (D 136 456 (u 320 63))) (u 118 136))) (D 92 508 (D 104 508 (O 110 [1,22] (O 144 [22,71] (O 472 [22] (O 208 [22,71] (P 20886) (D 208 508 (P 20887))) (d 472 508)) (u 144 104)) (d 104 110))))) (U 384 63 (U 384 92 (U 384 104 (O 158 [1,71] (O 152 [22,71] (O 208 [22,71] (O 240 [22,71] (P 14) (P 20)) (d 208 476)) (D 152 476 (B 368 (P 20) (P 734)))) (D 158 447 (u 289 92))))))) (D 63 255 (D 92 255 (D 104 255 (O 257 [1] (O 176 [22] (O 321 [1] (O 329 [1] (O 335 [22] (P 39144) (P 39168)) (O 335 [22] (P 79464) (d 329 335))) (O 335 [22] (B 330 (P 79464) (O 185 [22] (P 79344) (D 185 255 (P 79608)))) (d 321 335))) (D 176 255 (O 365 [1] (O 329 [1] (O 321 [1] (P 39158) (U 321 176 (D 192 497 (P 79478)))) (U 329 176 (D 104 505 (B 460 (P 35219) (D 192 460 (U 268 163 (U 268 176 (P 7240)))))))) (D 104 365 (U 261 176 (U 261 192 (B 487 (P 136957) (d 163 487)))))))) (u 257 92)))))) (d 104 510))) (D 92 252 (O 510 [1] (O 272 [21,22] (O 336 [21,22] (O 104 [21,22] (O 110 [1,21,22] (O 464 [21,22] (B 383 (O 400 [21,22] (O 472 [21,22] (P 247) (P 967)) (O 472 [21] (P 271) (d 400 472))) (D 63 383 (D 92 383 (U 320 160 (O 208 [21,22] (O 506 [1,21,22] (O 106 [1,21,22] (O 400 [21,22] (P 5070) (P 5190)) (D 106 383 (U 277 160 (B 392 (P 5190) (P 10110))))) (d 160 506)) (d 208 252)))))) (B 383 (O 392 [21] (P 271) (P 991)) (D 63 383 (u 320 160)))) (B 383 (O 456 [21] (O 392 [21] (O 472 [21] (P 271) (P 991)) (B 468 (P 991) (P 1711))) (B 280 (P 295) (u 280 160))) (D 110 383 (u 273 160)))) (D 104 252 (O 110 [1,22] (B 383 (B 468 (O 464 [22] (P 967) (P 991)) (D 148 468 (u 320 63))) (D 63 383 (D 92 383 (D 104 383 (U 320 148 (U 320 160 (U 291 148 (O 506 [1,22] (P 7206) (d 160 506))))))))) (d 104 110)))) (U 336 160 (B 383 (O 118 [1,21] (O 456 [21] (O 392 [21] (P 271) (P 991)) (B 388 (P 991) (O 502 [1] (O 454 [1] (P 12515) (D 388 454 (P 35201))) (d 160 502)))) (B 452 (B 388 (P 991) (B 456 (P 40591) (B 100 (B 104 (P 289) (d 104 252)) (d 100 118)))) (B 392 (P 40591) (u 392 118)))) (d 63 383)))) (U 272 160 (B 208 (O 478 [1] (O 472 [21] (O 506 [1,21] (B 479 (P 5049) (D 92 479 (D 272 479 (O 466 [1] (P 7355) (d 466 479))))) (d 160 506)) (D 272 472 (d 200 252))) (d 272 478)) (d 208 252)))) (D 92 510 (D 160 510 (D 252 510 (O 152 [21,22] (O 208 [21,22] (O 472 [21,22] (O 464 [21,22] (O 496 [21,22] (B 352 (B 477 (B 157 (P 40335) (U 157 258 (O 280 [21,22] (O 304 [21,22] (O 368 [21,22] (O 312 [21,22] (B 316 (P 40338) (D 316 510 (O 429 [21,22] (O 400 [21,22] (P 40366) (d 400 415)) (D 160 429 (u 269 194))))) (P 41058)) (D 368 510 (D 142 415 (u 273 160)))) (d 304 510)) (u 280 160)))) (D 92 477 (B 157 (O 408 [21,22] (P 40336) (D 408 477 (u 69 160))) (u 157 258)))) (D 352 510 (O 280 [21,22] (B 415 (B 285 (O 408 [21,22] (O 400 [21,22] (B 477 (B 413 (P 40343) (O 109 [21,22] (P 40351) (U 109 258 (d 352 367)))) (D 92 477 (O 109 [21,22] (P 40351) (U 109 258 (d 352 367))))) (D 400 510 (Ms [477] (O 312 [21] (B 300 (B 301 (B 316 (P 40362) (D 316 510 (B 413 (P 40463) (d 400 413)))) (P 40482)) (D 300 510 (P 60498))) (D 312 510 (P 60642)))))) (D 408 510 (O 109 [31] (P 40351) (U 109 258 (d 352 367))))) (U 285 160 (P 45369))) (d 158 415)) (u 280 160)))) (d 496 510)) (d 464 510)) (d 472 510)) (d 208 252)) (u 152 258)))))))) (O 510 [1] (O 464 [31] (B 384 (O 208 [31,71] (O 255 [71] (O 144 [31,71] (O 400 [31] (O 110 [1,31] (O 468 [31] (B 100 (P 966) (O 192 [71] (O 238 [1,31,71] (O 239 [31,71] (P 2168) (P 2170)) (D 100 238 (P 17287))) (u 192 63))) (B 100 (P 1686) (O 132 [71] (B 388 (O 122 [1] (P 1710) (P 42030)) (d 388 468)) (d 132 468)))) (B 100 (B 460 (P 1686) (P 41286)) (d 100 110))) (D 400 504 (O 118 [1] (B 460 (P 1686) (O 122 [1] (O 196 [71] (O 132 [71] (P 990) (u 132 104)) (d 196 460)) (d 104 122))) (B 460 (P 42006) (O 196 [71] (O 132 [71] (P 990) (u 132 104)) (d 196 460)))))) (D 144 504 (O 110 [1] (B 100 (B 468 (P 967) (D 144 468 (O 122 [1] (P 1710) (P 42030)))) (u 100 144)) (u 110 144)))) (D 63 255 (D 92 255 (D 192 504 (O 272 [31] (O 349 [1] (P 6224) (D 92 349 (P 46544))) (u 272 192)))))) (D 208 504 (B 383 (O 118 [1] (B 96 (B 100 (P 1471) (O 114 [1] (O 122 [1] (P 7231) (P 47551)) (B 121 (P 47551) (B 480 (B 74 (P 6487) (B 374 (B 502 (P 10087) (D 114 502 (u 388 121))) (D 114 374 (u 260 74)))) (d 480 504))))) (D 96 504 (B 460 (P 1687) (O 110 [1] (B 272 (P 967) (U 272 96 (D 272 408 (D 272 504 (D 136 460 (O 122 [1] (P 7231) (d 96 122))))))) (d 96 110))))) (B 100 (B 96 (P 41791) (d 96 118)) (d 100 118))) (D 63 383 (D 92 383 (D 296 383 (D 320 504 (U 291 208 (D 320 499 (B 136 (P 82126) (u 136 87))))))))))) (u 384 92)) (d 464 504)) (d 504 510))) (D 92 254 (O 208 [21,22] (O 104 [14,21,22] (O 504 [14,21,22] (O 109 [14,21,22] (O 464 [21,22] (O 509 [14] (O 144 [21,22] (O 400 [21,22] (B 384 (O 472 [21,22] (P 40566) (P 41286)) (U 384 63 (U 384 92 (D 162 447 (O 232 [14,21,22] (O 237 [14,21,22] (P 40568) (P 40592)) (d 232 254)))))) (O 472 [21] (P 40590) (d 400 472))) (D 144 254 (O 472 [21] (O 392 [21] (P 40590) (P 41310)) (D 144 472 (U 328 162 (P 42006)))))) (D 92 509 (O 472 [21,22] (O 400 [21,22] (B 384 (O 144 [21,22] (P 202326) (D 144 254 (P 202350))) (u 384 63)) (d 400 509)) (d 472 509)))) (O 509 [14] (B 384 (B 144 (O 96 [14] (P 40374) (D 96 254 (P 202488))) (D 144 254 (D 144 464 (U 320 63 (U 320 162 (P 5169)))))) (d 384 464)) (d 464 509))) (B 384 (B 509 (O 456 [21] (O 136 [21] (O 392 [21] (O 472 [21] (P 40590) (P 41310)) (B 468 (P 41310) (P 42030))) (D 136 254 (B 388 (B 468 (P 41310) (P 42030)) (B 479 (B 472 (B 464 (P 202326) (B 488 (B 288 (P 5169) (U 288 92 (U 288 136 (B 495 (P 57) (d 109 495))))) (D 136 488 (P 10209)))) (D 136 472 (U 336 162 (P 203046)))) (D 92 479 (D 136 479 (D 388 479 (B 278 (B 439 (P 260314) (d 387 439)) (U 278 136 (d 388 414)))))))))) (B 132 (B 388 (P 42030) (B 96 (B 495 (P 161286) (d 109 495)) (d 96 109))) (D 132 254 (B 258 (B 466 (P 7353) (P 12513)) (U 258 92 (U 258 109 (U 258 132 (B 102 (P 17449) (D 102 254 (u 152 258)))))))))) (D 92 509 (D 109 509 (B 96 (O 232 [21] (O 488 [21] (P 161286) (d 488 509)) (d 232 254)) (d 96 109))))) (U 384 63 (U 384 92 (U 384 109 (D 162 447 (B 240 (O 456 [21] (O 245 [21] (P 40592) (P 41312)) (d 384 456)) (d 240 254)))))))) (B 509 (O 464 [31] (O 400 [31] (B 384 (O 144 [31] (O 109 [31] (O 468 [31] (P 41286) (P 42006)) (B 460 (P 42006) (B 479 (P 202326) (d 460 479)))) (D 144 254 (D 144 504 (B 96 (B 117 (P 41790) (B 73 (P 46806) (u 73 144))) (d 96 110))))) (u 384 92)) (d 400 504)) (d 464 504)) (d 504 509))) (D 104 254 (B 509 (B 384 (O 504 [22] (O 472 [22] (B 136 (B 456 (B 392 (B 117 (P 40590) (B 264 (B 383 (B 380 (P 271) (D 92 380 (D 104 380 (U 288 150 (B 375 (P 20194) (d 117 375)))))) (D 63 383 (D 104 383 (D 117 383 (U 320 150 (U 320 162 (P 5169))))))) (u 264 162))) (B 192 (B 258 (O 474 [22] (B 458 (B 450 (P 7473) (B 479 (B 288 (O 496 [22] (P 5049) (P 5169)) (U 288 92 (U 288 150 (D 104 380 (O 110 [22] (O 495 [22] (P 2169) (d 104 495)) (d 104 110)))))) (d 92 479))) (D 392 458 (D 66 254 (O 464 [22] (P 7353) (P 17553))))) (D 392 474 (D 82 254 (B 450 (P 17433) (d 450 474))))) (u 258 104)) (u 192 63))) (B 192 (O 474 [22] (B 258 (O 466 [22] (P 7353) (P 17553)) (u 258 104)) (d 456 474)) (u 192 63))) (D 136 254 (B 381 (B 380 (B 383 (B 456 (P 40591) (D 136 456 (u 320 63))) (D 63 383 (D 92 383 (D 104 383 (D 118 383 (U 320 136 (U 320 150 (U 291 136 (U 279 136 (P 4229)))))))))) (D 104 380 (u 276 136))) (D 92 381 (u 289 136))))) (B 392 (B 136 (B 117 (P 42006) (B 264 (B 383 (B 380 (P 1687) (D 92 380 (D 104 380 (U 288 150 (B 144 (P 12417) (u 144 104)))))) (D 63 383 (D 92 383 (D 104 383 (D 117 383 (U 320 150 (U 320 162 (D 320 472 (D 152 254 (U 152 291 (D 266 443 (U 177 320 (P 153))))))))))))) (u 264 162))) (D 136 254 (D 136 472 (U 336 162 (B 109 (P 41286) (d 104 109)))))) (d 392 472))) (D 104 504 (B 121 (B 132 (B 468 (B 452 (P 41310) (B 91 (P 41214) (B 486 (B 258 (P 11937) (u 258 104)) (d 162 486)))) (d 400 468)) (u 132 104)) (d 104 121)))) (U 384 63 (U 384 92 (U 384 104 (D 150 447 (D 162 447 (O 240 [22] (P 41054) (d 240 254)))))))) (d 104 509)))) (d 208 254)))) (d 72 92))) (O 92 [1,2,31,32,61] (B 255 (O 254 [1,2] (O 224 [31,32] (O 84 [1,2,31,32,61] (O 94 [1,2,31,32,61] (O 500 [1,2,31,32] (O 80 [31,32,61] (O 112 [31,32,61] (Ms [223,239,247] (O 416 [31,32,61] (O 510 [1,2] (O 508 [1,2] (O 480 [31,32] (O 384 [61] (P 726) (U 384 63 (P 732))) (O 384 [61] (P 750) (d 384 480))) (D 248 508 (O 480 [31,32] (P 5766) (d 480 508)))) (D 248 510 (O 480 [31,32] (O 384 [61] (P 41046) (u 384 63)) (d 480 510)))) (O 510 [1,2] (O 508 [1,2] (B 320 (P 732) (U 320 63 (O 464 [31] (P 750) (d 320 464)))) (d 416 508)) (d 416 510)))) (d 112 248)) (D 80 248 (O 510 [1,2] (O 508 [1,2] (O 480 [32] (O 352 [32] (P 732) (P 2196)) (O 324 [1,2] (P 918) (u 324 168))) (D 80 508 (D 168 508 (D 248 508 (O 480 [32] (P 6486) (d 480 508)))))) (D 80 510 (D 168 510 (D 248 510 (O 480 [32] (O 352 [32] (P 41052) (d 352 510)) (d 480 510)))))))) (O 510 [1] (O 480 [41] (O 416 [41,61] (O 384 [61] (O 104 [41,61] (O 96 [41,61] (O 72 [61] (P 1446) (D 72 248 (D 176 500 (P 1452)))) (d 96 248)) (D 104 248 (D 144 500 (P 1452)))) (d 384 500)) (d 416 500)) (d 480 500)) (d 500 510))) (O 176 [31] (B 160 (O 500 [11,31] (O 508 [11] (B 320 (B 510 (O 144 [31] (B 480 (B 352 (B 96 (P 732) (D 96 248 (O 464 [31] (O 174 [31] (O 336 [31] (P 756) (P 1476)) (B 328 (P 1476) (O 509 [11] (P 41076) (D 248 509 (P 81396))))) (O 324 [11] (O 171 [11] (P 1038) (P 6078)) (U 324 152 (d 464 476)))))) (O 80 [31] (O 464 [31] (O 174 [31] (P 756) (P 1476)) (B 182 (P 1476) (O 509 [11] (P 41796) (d 464 509)))) (d 80 94))) (O 80 [31] (O 336 [31] (O 174 [31] (P 756) (P 1476)) (B 182 (P 1476) (O 509 [11] (P 41796) (d 480 509)))) (d 80 94))) (D 144 248 (B 480 (P 1452) (O 388 [11] (P 894) (u 388 104))))) (D 94 510 (D 248 510 (B 192 (O 476 [11] (O 464 [31] (O 144 [31] (B 152 (B 223 (O 157 [11] (O 477 [11] (O 221 [11] (P 40335) (P 80655)) (B 285 (B 96 (P 41052) (d 96 248)) (d 285 477))) (B 96 (P 81372) (u 96 157))) (D 94 223 (U 129 262 (O 157 [11] (O 412 [11] (B 96 (P 41052) (d 96 248)) (d 412 510)) (d 129 157))))) (D 152 248 (U 152 262 (D 152 510 (B 351 (O 284 [11] (O 477 [11] (O 272 [31] (O 285 [11] (O 336 [31] (O 349 [11] (B 344 (P 40341) (Ms [381] (P 79350))) (O 173 [31] (P 41076) (P 41796))) (D 336 510 (O 445 [11] (P 251670) (d 416 445)))) (U 285 96 (O 336 [31] (O 173 [31] (P 40357) (P 40477)) (d 336 381)))) (U 272 96 (D 272 414 (D 272 510 (B 367 (O 493 [11] (O 365 [11] (O 301 [11] (O 300 [11] (P 40365) (D 300 510 (P 80685))) (Ms [445] (P 40483))) (D 96 365 (P 42486))) (D 96 493 (D 416 493 (P 41076)))) (d 262 367)))))) (D 152 477 (P 79350))) (U 284 96 (D 284 414 (P 79350)))) (d 262 351)))))) (D 144 248 (U 144 262 (D 144 510 (O 285 [11] (B 280 (O 284 [11] (O 381 [11] (O 316 [11] (B 312 (B 368 (P 40338) (D 368 510 (B 351 (O 477 [11] (O 349 [11] (P 40341) (P 80661)) (D 144 477 (P 42487))) (d 262 351)))) (D 312 510 (B 415 (P 201763) (d 262 415)))) (D 316 510 (B 415 (B 408 (B 413 (B 477 (P 40343) (D 144 477 (P 69990))) (D 144 413 (U 269 194 (D 262 463 (P 40455))))) (D 144 408 (d 264 316))) (d 262 415)))) (D 104 381 (B 344 (B 336 (P 40341) (d 336 381)) (d 344 381)))) (D 284 510 (B 239 (B 493 (B 173 (B 237 (P 79910) (D 104 237 (B 301 (B 381 (P 74870) (d 104 381)) (U 301 144 (d 133 445))))) (P 41772)) (D 104 493 (D 416 493 (U 77 144 (P 41430))))) (d 226 239)))) (D 280 510 (P 41214))) (P 41772)))))) (d 464 510)) (d 476 510)) (u 192 63))))) (U 320 63 (D 94 383 (B 480 (O 112 [31] (P 41046) (D 112 248 (D 112 383 (U 136 320 (P 41766))))) (d 320 480))))) (D 248 508 (B 480 (B 352 (O 144 [31] (B 96 (P 5772) (D 96 248 (U 96 260 (D 96 508 (O 464 [31] (B 474 (P 7206) (D 152 474 (O 174 [31] (P 5796) (P 6516)))) (d 464 508)))))) (D 144 248 (D 144 508 (P 6492)))) (d 352 508)) (d 480 508)))) (B 510 (B 480 (B 352 (B 320 (B 96 (B 136 (P 1452) (D 136 248 (D 112 500 (B 228 (P 1572) (D 228 500 (U 272 136 (P 2166))))))) (D 96 248 (D 96 500 (B 384 (P 2166) (u 384 96))))) (d 320 500)) (d 352 500)) (d 480 500)) (d 500 510))) (u 160 94)) (D 176 248 (d 72 94)))) (O 510 [1] (O 500 [32] (B 384 (O 96 [32] (B 508 (O 110 [1] (B 144 (B 464 (B 400 (P 750) (O 160 [32] (B 320 (O 174 [1] (O 164 [32] (P 756) (P 2172)) (O 164 [32] (P 41076) (d 164 174))) (U 320 63 (D 84 383 (O 439 [32] (B 259 (O 181 [1,32] (P 261060) (U 181 320 (D 84 501 (D 400 501 (P 75961))))) (u 259 248)) (d 400 439))))) (u 160 84))) (O 176 [32] (O 78 [1,32] (O 79 [32] (P 774) (P 2208)) (P 41094)) (d 176 248))) (D 144 248 (O 484 [32] (B 388 (O 228 [32] (B 452 (P 870) (O 91 [32] (O 164 [32] (P 894) (P 2454)) (B 140 (P 2454) (O 158 [1] (B 320 (P 852) (u 320 140)) (d 140 158))))) (P 2430)) (U 388 104 (B 320 (O 228 [32] (P 876) (D 228 492 (U 264 84 (U 264 144 (P 2436))))) (d 320 492)))) (B 388 (B 204 (P 2430) (O 158 [1] (B 320 (P 1452) (U 320 63 (U 320 144 (D 320 484 (D 84 383 (D 104 383 (U 299 144 (O 94 [1] (O 498 [1] (P 5766) (d 320 498)) (d 84 94))))))))) (d 144 158))) (u 388 104))))) (B 144 (B 400 (B 464 (P 41070) (O 176 [32] (O 77 [32] (P 41094) (P 42528)) (d 176 248))) (u 400 110)) (u 144 110))) (D 84 508 (D 248 508 (O 94 [1,32] (O 160 [32] (O 498 [1,32] (P 5766) (P 7230)) (u 160 84)) (d 84 94))))) (D 96 248 (O 110 [1] (B 508 (B 464 (P 2166) (B 132 (P 996) (U 132 96 (O 246 [1] (O 502 [1] (P 10358) (d 464 502)) (d 132 246))))) (D 84 508 (D 96 508 (D 152 508 (D 248 508 (O 118 [1] (O 474 [1] (P 7230) (P 26328)) (d 84 118))))))) (d 96 110)))) (U 384 63 (U 384 84 (B 508 (O 176 [32] (O 164 [32] (O 174 [1] (P 756) (D 174 447 (P 41076))) (D 164 447 (O 174 [1] (P 2172) (d 164 174)))) (D 176 248 (D 176 447 (U 72 384 (B 140 (P 2436) (D 140 447 (U 307 72 (B 492 (B 228 (P 1596) (O 174 [1] (O 474 [1] (P 7212) (d 384 474)) (d 140 174))) (d 384 492))))))))) (d 248 508))))) (D 84 500 (B 452 (B 320 (B 132 (B 228 (P 1596) (D 228 500 (B 152 (P 2316) (D 152 248 (d 96 228))))) (D 132 500 (O 158 [1] (B 96 (P 1452) (U 96 132 (D 96 248 (D 96 368 (D 96 500 (O 110 [1] (P 2166) (d 96 110))))))) (d 132 158)))) (d 320 500)) (d 452 500)))) (D 84 510 (D 248 510 (O 93 [32] (O 480 [32] (O 416 [32] (B 384 (O 96 [32] (B 380 (O 288 [32] (O 368 [32] (O 352 [32] (B 381 (P 40327) (D 84 381 (O 348 [32] (B 320 (O 476 [32] (B 464 (O 160 [32] (P 40331) (u 160 84)) (d 464 510)) (d 84 476)) (u 320 63)) (d 84 348)))) (D 352 510 (B 192 (B 476 (B 464 (B 221 (B 477 (B 223 (P 40329) (D 84 223 (D 158 223 (U 139 352 (B 348 (B 160 (P 46806) (u 160 84)) (d 84 348)))))) (D 84 477 (P 40471))) (D 84 221 (U 137 352 (P 41790)))) (d 464 510)) (d 84 476)) (u 192 63)))) (D 368 510 (B 223 (B 192 (B 476 (B 221 (B 477 (P 40329) (B 157 (B 152 (B 176 (B 160 (B 320 (B 144 (B 444 (P 40333) (D 444 510 (P 41052))) (D 144 248 (D 144 477 (D 144 510 (P 40450))))) (u 320 63)) (u 160 84)) (d 176 248)) (d 152 248)) (D 157 477 (u 320 63)))) (D 84 221 (U 137 262 (U 137 368 (D 142 399 (U 257 84 (B 351 (B 160 (P 40331) (u 160 84)) (d 262 351)))))))) (d 84 476)) (u 192 63)) (d 84 223)))) (U 288 84 (D 288 426 (D 288 510 (B 351 (B 464 (B 477 (B 349 (B 344 (P 40331) (B 415 (B 192 (B 285 (P 41061) (P 40457)) (u 192 63)) (d 262 415))) (D 84 349 (P 61230))) (D 84 477 (P 47550))) (d 464 510)) (d 262 351)))))) (D 84 380 (D 380 510 (P 41766)))) (D 96 248 (U 96 262 (D 96 510 (B 221 (B 464 (B 477 (B 223 (P 40329) (D 84 223 (D 152 223 (U 139 96 (B 348 (B 349 (B 344 (P 40331) (D 344 510 (P 162888))) (D 84 349 (U 265 96 (P 42486)))) (D 84 348 (D 348 510 (U 264 71 (U 264 96 (D 264 510 (D 162 235 (P 81405)))))))))))) (D 84 477 (U 393 96 (P 47550)))) (d 464 510)) (d 84 221)))))) (u 384 63)) (d 416 426)) (d 480 510)) (d 84 93)))))) (d 224 248)) (d 248 254)) (d 248 255)) (O 72 [31] (O 510 [1] (O 382 [1] (O 110 [1,31] (O 104 [31] (B 384 (B 508 (B 383 (O 400 [31] (O 464 [31] (O 336 [31] (B 380 (O 272 [31] (P 247) (P 271)) (D 92 380 (O 506 [1] (O 106 [1,31] (P 5287) (P 5191)) (d 248 506)))) (B 380 (B 264 (P 271) (B 96 (B 432 (B 79 (P 55) (B 408 (O 102 [1] (B 100 (P 289) (U 100 264 (O 378 [1] (O 506 [1] (O 106 [1] (P 5329) (P 45649)) (d 248 506)) (d 336 378)))) (U 102 264 (P 40609))) (D 264 408 (d 144 248)))) (O 378 [1] (O 506 [1] (P 5047) (d 248 506)) (d 336 378))) (D 96 248 (U 96 264 (O 70 [1] (B 71 (B 79 (B 432 (P 367) (B 87 (O 378 [1] (O 506 [1] (P 5425) (d 152 506)) (d 336 378)) (U 87 264 (d 336 351)))) (O 378 [1] (O 506 [1] (B 416 (P 5425) (u 416 92)) (d 152 506)) (d 336 378))) (U 71 152 (D 92 223 (U 131 336 (P 20910))))) (U 70 152 (D 92 222 (U 130 264 (U 130 336 (U 130 360 (P 7471))))))))))) (d 336 380))) (B 380 (B 328 (B 264 (P 271) (B 96 (B 79 (B 304 (P 55) (O 506 [1] (O 378 [1] (P 5047) (D 264 378 (D 304 378 (P 45367)))) (d 248 506))) (O 102 [1] (B 100 (P 289) (U 100 264 (B 500 (B 388 (P 991) (O 378 [1] (O 506 [1] (P 5047) (d 248 506)) (D 264 378 (U 114 388 (d 100 502))))) (d 100 500)))) (U 102 264 (P 40609)))) (D 96 248 (U 96 264 (O 70 [1] (B 71 (B 79 (B 304 (P 367) (B 372 (B 324 (B 500 (B 388 (P 991) (U 388 96 (B 255 (O 254 [1] (P 1686) (d 248 254)) (d 63 255)))) (d 96 500)) (U 324 152 (d 92 476))) (d 96 372))) (B 324 (B 500 (B 388 (B 372 (P 991) (D 96 372 (B 295 (O 294 [1] (P 342) (U 294 152 (P 40662))) (U 295 152 (d 63 447))))) (U 388 96 (B 255 (O 254 [1] (P 1686) (d 248 254)) (d 63 255)))) (d 96 500)) (U 324 152 (d 92 476)))) (U 71 152 (U 71 264 (D 92 223 (U 131 264 (U 131 360 (P 187975))))))) (U 70 152 (U 70 264 (D 92 222 (U 130 264 (U 130 360 (P 7351))))))))))) (B 96 (B 87 (B 424 (P 175) (B 272 (B 79 (B 304 (P 55) (O 378 [1] (O 506 [1] (P 5047) (d 464 506)) (d 304 378))) (O 102 [1] (B 100 (P 289) (O 378 [1] (B 288 (O 506 [1] (P 5047) (d 464 506)) (u 288 92)) (d 328 378))) (P 40609))) (D 272 464 (d 192 248)))) (B 272 (B 304 (P 55) (O 102 [1] (B 100 (P 289) (O 378 [1] (O 506 [1] (P 5047) (d 464 506)) (d 304 378))) (P 40609))) (D 272 464 (d 192 248)))) (D 96 248 (B 260 (B 500 (B 388 (B 372 (P 991) (D 96 372 (B 492 (B 460 (P 1711) (D 328 460 (U 132 96 (B 295 (B 312 (O 294 [1] (P 342) (U 294 152 (D 132 446 (P 13129)))) (U 312 132 (d 152 444))) (U 295 152 (d 63 447)))))) (D 96 492 (D 328 492 (B 255 (O 254 [1] (P 990) (d 92 254)) (d 63 255))))))) (U 388 96 (B 255 (O 254 [1] (P 1686) (d 248 254)) (d 63 255)))) (d 96 500)) (u 260 248))))) (D 92 380 (B 328 (O 506 [1] (O 114 [1] (P 5311) (P 45631)) (d 248 506)) (d 328 380))))) (B 380 (B 456 (B 328 (B 264 (P 271) (O 506 [1] (O 74 [1] (B 79 (O 378 [1] (B 368 (P 5089) (B 96 (P 5167) (d 96 248))) (D 264 378 (P 45409))) (U 79 400 (D 92 479 (D 264 479 (O 474 [1] (O 466 [1] (O 130 [1] (P 7355) (u 130 92)) (d 466 479)) (d 400 474)))))) (U 74 400 (D 264 474 (B 370 (P 6031) (B 130 (P 6035) (u 130 92)))))) (d 248 506))) (B 96 (B 87 (B 424 (P 175) (B 192 (O 302 [1] (B 316 (P 258) (O 378 [1] (O 506 [1] (P 5298) (D 248 506 (D 424 506 (U 258 92 (d 328 350))))) (d 328 378))) (P 40578)) (d 192 248))) (O 102 [1] (B 100 (P 295) (U 100 400 (O 378 [1] (O 506 [1] (O 114 [1] (P 5335) (P 45655)) (D 248 506 (U 258 92 (d 328 350)))) (d 328 378)))) (U 102 400 (P 40615)))) (d 96 248))) (B 96 (B 264 (B 87 (B 296 (P 175) (O 506 [1] (O 378 [1] (P 5167) (D 296 378 (P 45487))) (d 456 506))) (O 102 [1] (B 100 (P 295) (U 100 400 (B 364 (B 260 (P 1711) (u 260 248)) (d 100 364)))) (U 102 400 (P 40615)))) (D 264 456 (d 192 248))) (d 96 248))) (D 92 380 (B 328 (O 506 [1] (O 114 [1] (B 456 (P 5311) (O 82 [1] (B 87 (P 5215) (U 87 288 (O 102 [1] (O 98 [1] (P 5335) (U 98 400 (D 288 498 (P 12391)))) (d 102 375)))) (U 82 288 (B 445 (P 5921) (d 400 445))))) (B 456 (P 45631) (B 87 (B 81 (P 45535) (U 81 288 (B 446 (P 30239) (d 400 446)))) (U 87 288 (D 114 375 (u 261 248)))))) (d 248 506)) (d 328 380))))) (D 63 383 (D 92 383 (O 254 [1] (O 208 [31] (O 144 [31] (O 464 [31] (O 500 [31] (O 400 [31] (B 100 (P 750) (D 100 383 (O 238 [1,31] (O 494 [1,31] (O 239 [31] (P 249) (D 100 239 (U 139 320 (P 273)))) (D 100 494 (D 320 494 (P 40569)))) (D 100 238 (U 138 320 (B 480 (P 15993) (D 320 480 (u 160 92)))))))) (B 100 (P 1470) (u 100 400))) (D 320 500 (B 100 (B 392 (P 1470) (B 91 (B 132 (P 1614) (d 132 180)) (D 91 383 (d 292 500)))) (D 100 383 (D 100 500 (B 247 (P 2192) (D 100 247 (D 180 247 (U 147 320 (D 67 383 (B 132 (P 1830) (d 132 180)))))))))))) (d 320 464)) (d 144 248)) (d 208 248)) (d 248 254))))) (D 92 508 (D 248 508 (B 383 (O 464 [31] (O 106 [1,31] (O 336 [31] (O 378 [1] (P 5287) (P 45607)) (D 336 508 (O 378 [1] (P 5311) (d 336 378)))) (U 106 260 (B 328 (P 5311) (d 328 366)))) (d 464 508)) (d 63 383))))) (U 384 63 (U 384 92 (O 464 [31] (O 328 [31] (O 366 [1,31] (O 360 [31] (O 364 [31] (O 367 [31] (P 250) (P 274)) (B 375 (P 274) (B 324 (B 452 (O 378 [1] (P 994) (P 41314)) (d 452 476)) (d 324 364)))) (B 372 (B 375 (P 274) (O 342 [1] (P 10090) (d 342 375))) (O 302 [1] (B 304 (B 208 (P 42) (d 208 248)) (D 304 372 (d 68 92))) (D 302 447 (U 145 360 (d 248 505)))))) (B 360 (P 40570) (d 360 366))) (D 328 476 (D 148 447 (B 316 (B 300 (B 312 (P 258) (D 312 447 (U 135 328 (D 384 463 (O 254 [1] (P 804) (d 248 254)))))) (D 300 447 (U 147 328 (D 384 475 (O 378 [1] (P 5298) (d 328 378)))))) (D 316 447 (U 131 92 (U 131 328 (D 148 223 (P 34094))))))))) (d 384 464))))) (D 104 248 (B 383 (B 508 (B 380 (B 264 (B 456 (B 392 (P 271) (B 288 (O 286 [1] (B 480 (B 316 (B 312 (P 138) (B 364 (B 492 (P 1458) (d 104 492)) (u 364 144))) (B 320 (O 350 [1] (B 351 (P 140) (D 92 351 (U 259 104 (U 259 248 (D 392 507 (B 368 (P 5047) (P 5202))))))) (D 92 350 (U 258 104 (U 258 248 (P 40460))))) (u 320 63))) (B 500 (B 372 (B 336 (P 751) (B 68 (B 79 (P 775) (U 79 144 (D 92 223 (U 131 104 (B 196 (P 870) (d 196 223)))))) (d 68 92))) (B 304 (B 312 (P 162) (B 292 (B 492 (P 1482) (d 104 492)) (u 292 144))) (D 304 372 (d 68 92)))) (d 144 500))) (B 480 (B 312 (P 40458) (B 276 (B 476 (P 2202) (d 92 476)) (u 276 104))) (B 300 (B 304 (B 312 (P 102) (B 476 (B 336 (P 2178) (P 2202)) (d 92 476))) (P 258)) (U 300 144 (d 392 444))))) (u 288 92))) (O 102 [1] (B 103 (B 280 (P 295) (B 500 (B 372 (B 368 (P 751) (B 68 (B 468 (P 967) (D 144 468 (B 71 (B 87 (P 391) (B 420 (P 895) (B 75 (P 1087) (U 75 420 (d 456 495))))) (U 71 280 (d 324 351))))) (d 68 92))) (B 288 (O 302 [1] (B 300 (P 42) (U 300 144 (D 280 444 (O 378 [1] (O 506 [1] (P 5047) (d 456 506)) (d 104 378))))) (U 302 144 (P 40362))) (u 288 92))) (D 144 500 (O 370 [1] (O 114 [1] (P 10831) (P 51151)) (B 68 (P 1729) (d 68 92)))))) (U 103 144 (B 416 (B 500 (P 10086) (D 144 500 (B 288 (P 178) (u 288 92)))) (u 416 92)))) (U 102 144 (B 280 (P 40615) (u 280 102))))) (U 264 144 (B 500 (B 372 (B 368 (B 336 (P 751) (B 68 (B 79 (P 775) (U 79 144 (D 92 223 (U 131 336 (P 20910))))) (d 68 92))) (B 68 (B 468 (P 967) (D 144 468 (O 286 [1] (B 316 (P 858) (d 264 316)) (d 264 286)))) (d 68 92))) (O 286 [1] (B 304 (B 480 (P 18) (O 302 [1] (B 300 (B 336 (P 42) (d 336 372)) (d 264 300)) (d 264 302))) (D 304 372 (d 68 92))) (d 264 286))) (D 144 500 (O 286 [1] (B 316 (B 304 (P 18) (D 304 500 (U 196 264 (O 302 [1] (P 2298) (d 264 302))))) (d 264 316)) (d 264 286)))))) (D 92 380 (D 104 380 (U 288 144 (O 502 [1] (O 102 [1] (P 10111) (U 102 144 (P 50431))) (D 144 502 (D 276 502 (D 432 502 (P 5791))))))))) (D 92 508 (D 104 508 (D 144 508 (D 248 508 (B 456 (O 378 [1] (O 114 [1] (P 5311) (U 114 260 (P 45631))) (D 104 378 (P 20887))) (d 456 508))))))) (D 63 383 (D 92 383 (D 104 383 (U 320 144 (U 291 144 (B 416 (O 502 [1] (O 506 [1] (B 304 (P 5207) (D 304 383 (D 304 435 (U 79 144 (U 131 104 (U 131 320 (P 6527))))))) (d 104 506)) (d 464 502)) (d 416 435)))))))))) (B 384 (B 383 (B 508 (B 112 (B 380 (B 392 (B 328 (B 456 (B 264 (P 271) (B 104 (B 400 (B 464 (B 336 (P 40567) (B 96 (B 432 (P 40375) (B 378 (B 506 (P 5047) (d 248 506)) (d 336 378))) (d 96 110))) (B 96 (B 304 (P 40375) (B 378 (B 506 (P 5047) (d 248 506)) (D 304 378 (d 74 110)))) (d 96 110))) (u 400 110)) (d 104 110))) (B 100 (B 96 (B 264 (B 280 (P 295) (B 104 (P 40567) (d 104 110))) (D 264 456 (d 192 248))) (d 96 110)) (d 100 110))) (B 96 (B 424 (B 87 (P 175) (B 100 (B 408 (P 295) (B 272 (P 40567) (u 272 110))) (d 100 110))) (B 100 (P 295) (d 100 110))) (d 96 110))) (B 104 (B 272 (B 464 (B 336 (P 40567) (B 96 (B 432 (P 40375) (B 100 (B 101 (P 40609) (U 101 392 (B 377 (B 288 (P 45367) (u 288 92)) (d 336 377)))) (d 100 110))) (d 96 110))) (B 96 (B 304 (P 40375) (B 378 (B 506 (P 5047) (d 464 506)) (D 304 378 (d 74 110)))) (d 96 110))) (u 272 110)) (d 104 110))) (D 92 380 (B 328 (B 506 (B 392 (B 456 (B 114 (P 5311) (B 505 (B 117 (P 45631) (B 507 (B 379 (P 85951) (D 114 379 (D 288 379 (B 478 (B 474 (P 20911) (B 360 (B 494 (B 136 (P 15874) (u 136 114)) (d 110 494)) (d 288 360))) (D 92 478 (U 386 117 (D 114 503 (B 324 (B 333 (P 9870) (D 265 333 (d 68 92))) (d 324 380))))))))) (D 114 507 (D 248 507 (D 288 507 (U 259 92 (B 346 (P 20911) (d 346 351)))))))) (d 248 505))) (B 98 (B 280 (B 114 (P 5335) (B 367 (B 152 (B 144 (B 359 (P 5346) (D 288 359 (B 298 (B 336 (B 208 (P 5300) (d 208 248)) (d 336 380)) (d 288 298)))) (U 144 110 (d 248 254))) (d 152 248)) (d 110 367))) (D 280 380 (d 100 110))) (d 98 110))) (B 460 (B 507 (B 132 (B 379 (B 452 (P 2435) (B 104 (B 336 (P 2339) (d 336 380)) (d 104 110))) (D 288 379 (B 114 (B 104 (B 255 (B 254 (P 1734) (d 248 254)) (d 248 255)) (d 104 110)) (d 114 379)))) (U 132 288 (B 310 (B 494 (P 15378) (d 110 494)) (d 288 310)))) (D 248 507 (U 259 92 (B 464 (B 144 (B 493 (P 42491) (D 288 493 (D 392 493 (P 196524)))) (U 144 110 (d 248 254))) (d 464 507))))) (D 392 460 (d 68 92)))) (d 248 506)) (d 328 380)))) (D 112 248 (B 272 (B 400 (B 380 (B 464 (P 40567) (B 101 (B 280 (P 40609) (B 492 (B 360 (P 1471) (B 68 (B 460 (P 1687) (D 136 460 (B 71 (P 40687) (U 71 280 (d 324 351))))) (d 68 92))) (D 136 492 (B 378 (B 506 (P 6511) (d 464 506)) (d 112 378))))) (U 101 136 (B 328 (B 360 (P 1471) (B 68 (P 40687) (d 68 92))) (B 385 (B 481 (P 35271) (B 68 (P 35205) (d 68 92))) (U 385 92 (d 464 477))))))) (D 92 380 (D 112 380 (U 288 136 (B 506 (B 490 (P 6511) (D 424 490 (d 66 110))) (d 112 506)))))) (u 400 110)) (u 272 110)))) (D 92 508 (D 248 508 (B 456 (B 112 (B 114 (B 328 (B 378 (P 5311) (B 82 (P 20911) (d 82 378))) (B 105 (B 377 (B 464 (P 45607) (d 464 508)) (d 328 377)) (U 105 260 (d 328 365)))) (U 114 260 (B 328 (B 474 (B 346 (P 20911) (B 377 (B 117 (P 45631) (B 379 (B 507 (P 85951) (d 346 507)) (d 346 379))) (B 81 (B 117 (P 61231) (B 507 (B 475 (P 101551) (D 346 475 (U 129 374 (d 117 503)))) (d 346 507))) (d 81 377)))) (B 70 (B 460 (P 22327) (d 460 508)) (d 70 110))) (D 328 508 (B 130 (B 466 (B 450 (P 6034) (B 96 (B 274 (P 6058) (D 274 374 (d 100 110))) (d 96 110))) (B 96 (P 5914) (d 96 110))) (U 130 92 (U 130 260 (U 130 328 (P 7351))))))))) (D 112 248 (U 112 260 (D 112 508 (B 286 (B 360 (P 15138) (D 360 508 (B 377 (B 464 (P 45607) (d 464 508)) (d 360 377)))) (d 260 286)))))) (d 456 508))))) (D 63 383 (D 92 383 (D 110 383 (B 254 (B 200 (B 136 (B 140 (B 172 (B 310 (B 446 (P 35569) (B 168 (B 196 (B 132 (P 255926) (U 132 320 (D 132 446 (D 314 383 (B 492 (B 392 (P 1686) (d 392 446)) (d 320 492)))))) (U 196 273 (U 196 291 (D 320 469 (D 320 487 (P 260966)))))) (d 168 248))) (D 310 383 (B 446 (B 196 (B 132 (P 35575) (U 132 291 (U 132 320 (B 166 (B 386 (P 27654) (d 386 423)) (d 132 166))))) (U 196 273 (U 196 291 (D 320 469 (D 320 487 (P 39770)))))) (d 310 446)))) (U 172 273 (U 172 320 (B 251 (B 196 (P 109754) (U 196 291 (D 196 492 (D 320 487 (D 296 383 (P 27606)))))) (d 248 251))))) (U 140 273 (U 140 291 (U 140 320 (B 408 (B 67 (P 25566) (D 67 383 (B 442 (P 25974) (B 114 (P 7230) (u 114 140))))) (d 408 413)))))) (D 136 248 (U 136 291 (U 136 320 (B 481 (B 506 (P 40309) (d 112 506)) (D 320 481 (U 161 92 (d 248 253)))))))) (d 200 248)) (d 248 254)))))) (U 384 63 (U 384 92 (U 384 110 (B 74 (B 200 (B 224 (B 480 (B 202 (B 223 (P 6488) (B 196 (B 452 (P 22352) (d 452 476)) (d 196 223))) (D 202 494 (D 292 447 (B 152 (B 223 (P 5175) (d 202 223)) (d 152 155))))) (d 480 494)) (d 224 248)) (d 200 248)) (d 74 110))))))) (D 92 382 (O 336 [31] (O 104 [31] (B 384 (O 272 [31] (O 464 [31] (O 109 [31] (O 400 [31] (P 40567) (P 40591)) (B 392 (P 40591) (B 507 (B 106 (P 80887) (D 106 382 (B 505 (B 377 (P 85927) (B 368 (B 432 (B 91 (P 80689) (B 479 (B 474 (P 202327) (D 392 474 (d 82 91))) (d 91 479))) (B 96 (B 91 (P 80647) (B 495 (B 492 (P 161287) (D 392 492 (d 100 109))) (d 109 495))) (d 96 106))) (d 368 377))) (D 248 505 (U 257 92 (D 276 349 (d 73 109))))))) (d 248 507)))) (B 117 (B 392 (P 40591) (B 96 (B 79 (B 109 (P 40375) (B 505 (B 377 (P 45367) (B 507 (B 91 (P 80647) (B 74 (B 106 (P 80695) (B 495 (B 492 (P 161287) (D 392 492 (d 100 109))) (d 109 495))) (d 74 91))) (d 248 507))) (d 464 505))) (B 507 (P 80647) (d 248 507))) (d 96 248))) (B 96 (B 79 (P 40375) (B 507 (P 80647) (d 248 507))) (d 96 117)))) (D 272 382 (B 456 (B 392 (B 117 (P 40591) (B 507 (B 114 (P 80911) (D 114 382 (B 505 (B 377 (P 85951) (D 272 377 (B 424 (B 91 (P 80809) (B 479 (B 474 (P 202351) (D 272 474 (B 130 (P 6755) (u 130 92)))) (d 91 479))) (B 96 (B 91 (P 80647) (B 493 (B 492 (P 55447) (D 268 492 (d 224 248))) (d 105 493))) (d 96 105))))) (d 248 505)))) (d 248 507))) (B 458 (B 474 (B 130 (B 450 (P 7475) (B 346 (B 479 (B 160 (P 5051) (u 160 92)) (d 92 479)) (d 346 382))) (U 130 92 (U 130 272 (B 253 (P 21159) (d 248 253))))) (D 272 474 (D 392 474 (D 82 382 (B 130 (P 6755) (u 130 92)))))) (D 392 458 (d 66 110)))) (B 474 (B 130 (B 466 (P 7355) (D 272 466 (B 507 (P 83071) (d 248 507)))) (U 130 92 (U 130 272 (B 346 (B 479 (P 5051) (d 92 479)) (d 346 382))))) (d 272 474))))) (U 384 63 (U 384 92 (D 290 447 (O 200 [31] (B 251 (O 307 [31] (B 196 (P 114776) (U 196 290 (D 196 476 (D 384 486 (D 280 447 (O 247 [31] (P 155222) (d 167 247))))))) (d 290 307)) (d 248 251)) (d 200 248)))))) (D 104 248 (D 104 382 (U 144 290 (B 447 (B 312 (B 280 (B 480 (P 5059) (B 320 (P 6035) (u 320 63))) (D 280 382 (U 102 144 (B 456 (B 424 (P 5203) (B 117 (P 40591) (B 316 (P 40482) (d 280 316)))) (B 490 (P 6499) (d 104 490)))))) (D 312 382 (U 70 144 (B 255 (B 170 (P 8160) (P 13254)) (d 63 255))))) (d 63 447)))))) (d 336 382)))) (D 92 510 (D 248 510 (O 176 [31] (B 160 (B 320 (O 144 [31] (B 152 (B 288 (B 352 (B 444 (B 157 (B 445 (P 40333) (O 208 [31] (B 192 (B 476 (O 464 [31] (B 221 (B 223 (P 40335) (D 92 223 (B 412 (B 408 (O 400 [31] (B 384 (B 96 (P 40337) (d 96 248)) (u 384 63)) (d 400 445)) (d 408 445)) (d 412 445)))) (D 92 221 (U 129 262 (D 129 445 (D 316 510 (B 408 (O 400 [31] (B 96 (P 40337) (d 96 248)) (d 400 445)) (d 408 445))))))) (d 464 510)) (d 476 510)) (u 192 63)) (d 208 248))) (B 445 (B 224 (B 192 (O 304 [31] (O 272 [31] (B 316 (B 280 (B 312 (P 40339) (D 312 510 (B 351 (B 380 (B 96 (B 349 (B 381 (O 336 [31] (P 40340) (P 40460)) (D 92 381 (D 312 381 (U 289 198 (D 262 487 (O 336 [31] (B 476 (O 464 [31] (P 40341) (d 464 510)) (d 476 510)) (d 336 381))))))) (D 92 349 (U 257 198 (U 257 248 (D 262 455 (B 415 (O 400 [31] (P 40342) (P 40462)) (d 157 415))))))) (d 96 248)) (d 92 380)) (d 92 351)))) (D 280 510 (O 464 [31] (O 172 [31] (P 40357) (P 40477)) (d 464 510)))) (D 316 510 (B 280 (B 351 (B 96 (B 381 (B 349 (O 368 [31] (O 336 [31] (P 40340) (P 40460)) (D 368 510 (B 477 (B 476 (P 40341) (d 476 510)) (d 157 477)))) (D 92 349 (U 257 194 (U 257 248 (B 415 (O 400 [31] (B 408 (P 40342) (D 408 505 (D 408 510 (U 97 262 (P 127604))))) (P 40462)) (d 157 415)))))) (D 92 381 (D 316 381 (U 65 262 (P 309782))))) (d 96 248)) (d 92 351)) (d 280 316)))) (D 272 510 (B 172 (B 431 (B 464 (B 428 (B 429 (B 493 (P 40361) (B 301 (B 208 (B 300 (P 40366) (D 300 493 (P 40459))) (d 208 248)) (d 301 493))) (B 300 (B 208 (B 364 (B 367 (B 360 (P 40365) (D 360 510 (B 79 (B 200 (B 460 (B 463 (P 40385) (D 262 463 (U 201 272 (P 40461)))) (d 460 510)) (d 200 238)) (U 79 272 (d 92 351))))) (D 262 367 (U 105 272 (B 79 (B 200 (B 460 (B 456 (P 40385) (d 456 510)) (d 460 510)) (d 200 238)) (u 79 272))))) (D 364 510 (P 41779))) (d 208 248)) (D 300 429 (u 129 92)))) (D 428 510 (B 493 (B 367 (B 360 (B 365 (P 40365) (B 79 (B 200 (B 456 (B 463 (P 40385) (D 262 463 (U 201 272 (P 45401)))) (d 456 510)) (d 200 238)) (U 79 272 (d 92 351)))) (D 360 510 (P 40459))) (D 262 367 (U 105 272 (P 45401)))) (D 428 493 (U 65 272 (U 65 418 (P 46086))))))) (d 272 464)) (d 418 431)) (u 172 272)))) (D 304 510 (B 351 (B 381 (B 380 (B 96 (B 349 (P 40340) (D 92 349 (U 257 206 (U 257 248 (B 408 (P 40342) (D 408 505 (D 408 510 (U 97 262 (P 241922))))))))) (d 96 248)) (d 92 380)) (d 92 381)) (d 92 351)))) (u 192 63)) (d 224 248)) (d 157 445))) (D 444 510 (O 208 [31] (O 464 [31] (B 221 (B 477 (B 157 (B 223 (P 40335) (d 66 223)) (U 157 66 (D 92 223 (B 312 (O 304 [31] (B 224 (O 368 [31] (B 280 (O 272 [31] (B 381 (P 40338) (D 92 381 (U 289 66 (O 336 [31] (P 40341) (d 336 381))))) (D 272 444 (D 272 510 (B 431 (P 162013) (d 131 431))))) (U 280 66 (D 280 444 (P 42492)))) (U 368 131 (D 368 510 (D 418 499 (P 42492))))) (d 224 248)) (U 304 131 (d 418 435))) (U 312 131 (d 418 443)))))) (D 92 477 (U 385 66 (B 285 (B 224 (O 272 [31] (O 336 [31] (B 280 (O 368 [31] (P 40340) (P 40460)) (U 280 66 (D 280 444 (P 80581)))) (D 336 477 (D 336 510 (U 141 66 (P 41772))))) (D 272 444 (D 272 477 (D 272 510 (P 41774))))) (d 224 248)) (u 285 66))))) (D 92 221 (U 129 66 (U 129 262 (B 415 (B 408 (O 400 [31] (P 40337) (d 400 444)) (d 408 444)) (d 391 415)))))) (d 464 510)) (d 208 248)))) (D 352 510 (B 192 (O 272 [31] (B 316 (B 280 (B 312 (B 444 (B 285 (B 445 (P 40339) (B 351 (B 349 (B 476 (O 464 [31] (P 40341) (d 464 510)) (d 476 510)) (D 92 349 (u 257 158))) (d 92 351))) (B 381 (B 380 (O 464 [31] (B 384 (O 400 [31] (O 109 [31] (P 40351) (P 40471)) (D 400 510 (B 300 (P 40362) (D 300 510 (B 492 (B 239 (B 493 (B 237 (P 166326) (B 431 (P 40361) (d 418 431))) (D 300 493 (D 352 493 (U 193 262 (P 40436))))) (D 110 239 (U 129 92 (U 129 300 (U 129 352 (P 55446)))))) (d 300 492)))))) (u 384 63)) (d 464 510)) (d 92 380)) (d 92 381))) (D 444 510 (B 285 (B 351 (O 464 [31] (B 349 (B 477 (P 40341) (D 92 477 (U 385 66 (O 109 [31] (P 40351) (P 40471))))) (D 92 349 (U 257 66 (U 257 158 (U 257 248 (D 262 415 (U 153 66 (O 400 [31] (O 109 [31] (P 40351) (P 40471)) (d 400 415))))))))) (d 464 510)) (d 66 351)) (U 285 66 (d 92 351))))) (D 312 510 (B 351 (B 476 (O 464 [31] (B 349 (B 477 (B 285 (P 40341) (O 431 [31] (B 384 (O 492 [31] (O 208 [31] (O 493 [31] (O 429 [31] (O 428 [31] (P 40367) (P 40487)) (P 41863)) (D 352 493 (P 42492))) (d 208 248)) (d 492 510)) (u 384 63)) (d 418 431))) (D 92 477 (B 285 (B 444 (P 40342) (D 312 444 (d 132 158))) (d 285 477)))) (D 92 349 (U 257 158 (U 257 198 (U 257 248 (D 262 415 (D 262 455 (O 400 [31] (O 109 [31] (P 40351) (P 40381)) (d 400 415))))))))) (d 464 510)) (d 476 510)) (d 92 351)))) (D 280 510 (B 381 (B 380 (O 464 [31] (B 384 (O 109 [31] (P 40351) (P 40471)) (u 384 63)) (d 464 510)) (d 92 380)) (d 92 381)))) (D 316 510 (B 280 (B 351 (B 476 (O 464 [31] (B 349 (B 477 (P 40341) (D 92 477 (B 408 (P 40342) (D 408 477 (D 408 510 (U 69 418 (D 194 487 (D 352 487 (P 44070))))))))) (D 92 349 (U 257 158 (U 257 194 (U 257 248 (D 262 415 (P 44132))))))) (d 464 510)) (d 476 510)) (d 92 351)) (d 280 316)))) (D 272 510 (B 431 (B 464 (B 493 (B 173 (B 172 (B 428 (B 429 (P 40361) (B 79 (B 205 (B 200 (B 460 (B 456 (B 463 (P 40385) (D 262 463 (U 201 272 (P 55449)))) (d 456 510)) (d 460 510)) (d 200 238)) (U 205 272 (D 92 477 (d 385 429)))) (U 79 272 (d 92 351)))) (D 428 510 (B 79 (B 200 (B 456 (B 205 (B 463 (B 461 (P 40385) (B 271 (P 162019) (d 262 271))) (D 262 463 (U 201 272 (P 45401)))) (U 205 272 (D 92 477 (U 385 82 (D 272 467 (P 42318)))))) (d 456 510)) (d 200 238)) (U 79 272 (d 92 351))))) (D 172 238 (U 172 272 (D 172 510 (B 301 (B 208 (P 40367) (d 208 248)) (U 301 66 (d 352 367))))))) (U 173 272 (P 55446))) (D 352 493 (U 141 272 (P 79909)))) (d 272 464)) (d 418 431)))) (u 192 63)))) (U 288 92 (D 288 418 (D 288 510 (O 464 [31] (B 415 (O 400 [31] (B 412 (B 408 (B 157 (B 477 (B 413 (P 40337) (B 351 (O 336 [31] (B 224 (B 280 (P 40341) (U 280 130 (D 280 380 (D 280 413 (D 280 510 (U 133 288 (O 109 [31] (O 239 [31] (O 237 [31] (O 493 [31] (P 40353) (d 421 493)) (d 100 237)) (d 130 239)) (d 100 109)))))))) (d 224 248)) (d 336 380)) (d 92 351))) (D 92 477 (B 285 (B 224 (B 280 (P 40342) (U 280 130 (D 280 380 (D 280 477 (U 100 385 (P 230456)))))) (d 224 248)) (u 285 130)))) (U 157 288 (B 224 (B 280 (P 40343) (U 280 130 (D 280 380 (D 280 445 (D 280 510 (O 428 [31] (P 40361) (d 428 445))))))) (d 224 248)))) (D 408 510 (B 285 (B 351 (O 336 [31] (B 224 (B 477 (P 40341) (D 92 477 (D 408 477 (U 385 102 (U 69 288 (D 262 487 (P 41075))))))) (d 224 248)) (d 336 380)) (d 92 351)) (u 285 130)))) (D 412 510 (B 280 (B 351 (O 336 [31] (B 477 (P 40341) (D 92 477 (D 412 477 (U 65 262 (U 65 288 (P 40391)))))) (d 336 380)) (d 92 351)) (u 280 98)))) (B 285 (B 351 (B 477 (B 224 (P 40341) (d 224 248)) (d 92 477)) (d 92 351)) (u 285 130))) (D 130 415 (D 262 415 (U 153 288 (O 104 [31] (O 360 [31] (O 400 [31] (O 109 [31] (O 493 [31] (O 367 [31] (P 40355) (P 40475)) (D 288 493 (P 80232))) (U 109 130 (P 80232))) (d 400 415)) (d 288 360)) (u 104 130)))))) (d 464 510)))))) (D 152 248 (U 152 262 (D 152 510 (O 272 [31] (B 285 (O 304 [31] (B 445 (B 312 (B 316 (P 40339) (D 316 510 (B 351 (O 464 [31] (B 349 (B 477 (O 336 [31] (P 40341) (P 40461)) (D 92 477 (D 152 477 (U 385 96 (P 52918))))) (D 92 349 (U 257 96 (U 257 152 (U 257 248 (P 78600)))))) (d 464 510)) (d 92 351)))) (D 312 510 (B 351 (O 464 [31] (B 349 (B 477 (O 336 [31] (P 40341) (P 40461)) (D 152 477 (P 242862))) (D 92 349 (U 257 152 (U 257 198 (U 257 248 (D 262 455 (P 102476))))))) (d 464 510)) (d 92 351)))) (D 152 445 (B 351 (B 349 (O 464 [31] (O 336 [31] (P 40341) (P 40461)) (d 464 510)) (D 92 349 (u 257 96))) (d 92 351)))) (D 304 510 (B 351 (B 464 (B 349 (B 477 (P 40341) (D 92 477 (D 152 477 (U 385 96 (P 242762))))) (D 92 349 (U 257 96 (U 257 152 (U 257 248 (P 52748)))))) (d 464 510)) (d 92 351)))) (U 285 96 (D 92 381 (U 289 152 (O 464 [31] (O 300 [31] (P 42499) (D 300 381 (U 81 262 (P 40483)))) (d 464 510)))))) (U 272 96 (D 272 414 (D 272 510 (B 431 (B 493 (B 173 (B 429 (B 428 (P 40361) (D 428 510 (B 296 (B 367 (P 162162) (d 358 367)) (U 296 82 (d 368 378))))) (B 367 (B 300 (B 296 (P 40365) (D 296 429 (U 133 96 (U 133 368 (P 41085))))) (D 300 429 (U 129 92 (U 129 96 (U 129 358 (U 129 368 (D 152 221 (U 69 272 (P 40459))))))))) (d 358 367))) (U 173 272 (D 152 445 (B 296 (P 40367) (D 296 445 (U 149 96 (P 41087))))))) (D 96 493 (P 41773))) (d 418 431)))))))))) (D 144 248 (U 144 262 (D 144 510 (B 351 (B 349 (B 381 (B 368 (B 280 (B 336 (B 285 (P 40340) (B 464 (B 237 (B 493 (B 239 (B 173 (B 172 (P 40359) (B 288 (P 55450) (u 288 92))) (P 200570)) (D 104 239 (B 173 (B 172 (P 79910) (D 172 510 (P 73560))) (D 173 239 (u 66 285))))) (B 173 (B 444 (B 428 (B 172 (P 40360) (D 172 493 (D 172 510 (U 321 144 (P 45371))))) (D 428 493 (D 428 510 (U 65 144 (U 65 418 (P 46086)))))) (D 444 510 (u 66 285))) (d 173 493))) (D 104 237 (B 172 (P 41772) (D 172 237 (D 172 510 (U 65 144 (U 65 262 (U 65 406 (U 65 418 (P 51131)))))))))) (d 144 464))) (D 336 510 (B 288 (B 312 (B 316 (B 285 (P 40338) (B 300 (B 431 (B 493 (P 55450) (D 104 493 (P 75078))) (d 418 431)) (D 300 366 (u 66 285)))) (D 316 510 (B 415 (B 408 (B 445 (B 413 (P 40342) (D 144 413 (U 269 194 (P 40367)))) (d 144 445)) (D 144 408 (d 264 316))) (d 406 415)))) (B 415 (B 444 (B 445 (B 413 (B 285 (P 40342) (P 40453)) (D 144 413 (P 40453))) (D 144 445 (D 312 445 (U 133 336 (P 40343))))) (d 144 444)) (d 406 415))) (u 288 92)))) (D 280 510 (B 239 (B 464 (B 237 (B 493 (B 172 (B 173 (P 40359) (B 300 (B 288 (B 316 (P 40362) (d 280 316)) (u 288 92)) (D 300 366 (u 66 173)))) (D 172 510 (B 301 (B 288 (B 316 (P 40362) (d 280 316)) (u 288 92)) (U 301 144 (d 172 445))))) (D 104 493 (P 162079))) (D 104 237 (U 133 280 (D 144 413 (P 41780))))) (d 144 464)) (d 230 239)))) (D 368 510 (B 476 (B 477 (B 285 (B 280 (P 40341) (P 41780)) (P 201738)) (D 92 477 (D 144 477 (U 385 104 (P 47527))))) (d 92 476)))) (D 92 381 (D 104 381 (U 289 144 (B 336 (B 476 (B 464 (B 280 (P 40341) (D 280 381 (U 101 144 (P 41061)))) (d 144 464)) (d 92 476)) (d 336 381)))))) (D 92 349 (U 257 104 (U 257 248 (P 112014))))) (d 92 351)))))) (u 320 63)) (u 160 92)) (d 176 248))))) (d 72 92))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_9_7 : Cert := (O 188 [1,2,3,4,5,6,71] (O 184 [1,2,3,4,5,6,71] (O 190 [1,2,3,4,5,6,71] (Ms [447,479,495,503,507,509,510] (O 131 [1,2,3,4,5,6,71] (O 129 [1,2,3,4,5,6,71] (P 30240) (P 71432)) (O 352 [21,22,23,24] (O 320 [21,22,23,24] (P 117608) (U 320 131 (P 33840))) (U 352 131 (O 132 [21,22] (P 30966) (U 132 352 (P 31686))))))) (O 134 [11,12,13,14] (O 132 [11,12,13,14] (O 504 [6,11,12,13,14] (O 352 [6,11,12,13,14] (O 508 [6,11,12,13,14] (O 288 [11,12,13,14] (O 510 [6] (P 482) (D 190 510 (P 248190))) (Ms [510] (P 488))) (O 288 [21,22,23] (P 5522) (d 288 508))) (Ms [510] (O 508 [11,12,13] (O 272 [11,12,13] (P 488) (P 512)) (d 352 508)))) (B 510 (O 352 [31,32] (O 288 [31,32] (P 1202) (d 288 504)) (d 352 504)) (d 504 510))) (d 132 190)) (d 134 190))) (O 136 [31,32] (O 252 [1,2,6] (O 356 [1,2,6,31,32] (O 374 [1,2,6,31,32] (O 324 [1,2,6] (O 137 [1,2,6,31,32] (O 320 [1,2,6] (O 263 [1,2,6] (O 510 [1,2,6] (P 35282) (d 184 510)) (U 263 184 (P 35790))) (U 320 184 (O 510 [1,2] (B 263 (P 35282) (U 263 184 (P 35790))) (d 320 510)))) (O 320 [11,15] (B 510 (P 32646) (D 184 510 (U 326 137 (P 76332)))) (U 320 184 (B 510 (P 32648) (d 320 510))))) (U 324 184 (O 137 [1,31,32] (O 129 [1] (P 31950) (U 129 324 (P 36198))) (P 32670)))) (B 510 (O 324 [11,15] (O 320 [11,15] (O 145 [41] (B 129 (P 32646) (U 129 374 (O 138 [11,15] (P 72246) (P 112566)))) (P 33366)) (d 320 374)) (d 324 374)) (d 374 510))) (O 510 [1] (O 374 [1,31] (O 320 [24] (O 137 [1,31] (O 129 [1] (P 32046) (U 129 356 (P 54366))) (P 32766)) (d 320 356)) (d 356 374)) (d 184 510))) (d 184 252)) (d 136 184))) (O 152 [21,22,23] (O 144 [21,22,23] (O 216 [1,6,21,22,23] (O 504 [1,6,21,22,23] (O 222 [1,6,21,22,23] (O 432 [21,22,23] (O 510 [1,6] (O 508 [1,6] (O 416 [21,22,23] (O 288 [21,22,23] (P 362) (P 368)) (O 272 [21,22] (P 368) (P 392))) (D 188 508 (O 416 [21,22,23] (P 25922) (d 416 508)))) (D 188 510 (O 288 [21,22,23] (O 416 [21,22,23] (P 40682) (d 416 510)) (d 288 510)))) (O 510 [1,6] (O 508 [1,6] (O 288 [41] (P 386) (d 288 432)) (d 432 508)) (d 432 510))) (O 400 [21,22] (O 432 [21,22] (O 508 [15] (B 510 (O 272 [21,22] (P 368) (P 392)) (D 188 510 (D 222 510 (O 344 [15,21,22] (O 472 [15,21,22] (O 464 [15,21,22] (O 496 [15,21,22] (O 480 [15] (O 477 [15] (O 348 [15] (O 349 [15] (P 40331) (P 236312)) (D 348 510 (P 226952))) (P 45363)) (d 480 510)) (d 496 510)) (d 464 510)) (d 472 510)) (d 344 510))))) (D 188 508 (P 25928))) (B 510 (O 508 [15] (O 264 [21] (P 392) (P 410)) (d 432 508)) (d 432 510))) (O 200 [15,21] (B 510 (O 508 [15] (P 374) (d 400 508)) (d 400 510)) (d 200 222)))) (O 510 [1] (O 420 [31,32] (B 388 (B 260 (P 1112) (O 416 [31,32] (O 222 [1,31,32] (P 1106) (P 1130)) (d 416 504))) (O 288 [31,32] (O 222 [1,31,32] (P 1106) (P 1130)) (d 288 504))) (B 260 (P 1136) (d 260 420))) (d 504 510))) (O 510 [1] (O 238 [1,31] (O 504 [23] (B 508 (O 400 [31] (O 272 [31] (P 410) (P 416)) (B 264 (P 416) (O 206 [1,23] (O 207 [23] (P 374) (P 2556)) (P 40694)))) (D 188 508 (D 216 508 (O 222 [1,23] (O 214 [1,23,31] (P 10466) (P 10472)) (d 216 222))))) (D 216 504 (O 400 [31] (P 2522) (d 400 504)))) (O 504 [23] (B 508 (B 392 (B 264 (P 416) (B 400 (P 40730) (B 500 (P 1082) (d 400 500)))) (O 288 [23] (P 1802) (u 288 216))) (D 188 508 (D 216 508 (O 214 [23] (P 10466) (P 10472))))) (D 216 504 (B 392 (P 2528) (d 392 504))))) (D 188 510 (D 216 510 (O 288 [23] (O 504 [23] (O 496 [23,31] (O 480 [23] (B 192 (O 304 [23,31] (O 368 [23,31] (O 376 [23] (O 312 [23] (B 380 (B 317 (P 40324) (O 416 [23] (P 40330) (d 416 510))) (D 380 510 (O 432 [23,31] (O 416 [23] (B 445 (P 40325) (D 188 445 (U 257 216 (P 40331)))) (d 416 510)) (d 432 510)))) (D 312 510 (B 380 (B 416 (B 349 (P 40330) (P 42628)) (d 416 510)) (d 312 380)))) (D 376 510 (O 432 [31] (B 416 (B 445 (B 317 (P 40325) (P 42620)) (D 188 445 (U 257 216 (P 40331)))) (d 416 510)) (d 432 510)))) (D 368 510 (B 416 (B 445 (B 317 (P 40325) (B 348 (P 40450) (D 348 510 (P 242068)))) (D 188 445 (U 257 216 (P 45386)))) (d 416 510)))) (D 304 510 (B 349 (B 348 (B 477 (P 40331) (D 216 477 (B 380 (B 376 (P 40330) (d 304 376)) (d 304 380)))) (D 348 510 (B 159 (P 201722) (P 201605)))) (P 43203)))) (d 192 216)) (d 480 510)) (d 496 510)) (d 216 504)) (d 288 294)))))) (d 144 188)) (d 152 188)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def cert_9_8 : Cert := (O 376 [1,2,3,4,5,6,7] (O 380 [1,2,3,4,5,6,7] (O 368 [1,2,3,4,5,6,7] (O 352 [1,2,3,4,5,6,7] (O 382 [1,2,3,4,5,6,7] (O 320 [1,2,3,4,5,6,7] (I 8) (P 5)) (O 320 [11,12,13,14,15] (P 13) (d 320 382))) (O 508 [1,2,3,4,7] (O 384 [1,2,3,4,7] (P 25) (P 39)) (d 352 508))) (O 288 [41,42] (O 508 [1,2,3,7] (O 416 [1,2,3,7,41,42] (O 446 [1,2,3,7,41,42] (P 13) (P 15)) (P 121)) (d 368 508)) (d 288 368))) (O 320 [21,22,23,24] (O 352 [21,22,23,24] (O 368 [21,22,23,24] (O 446 [1,7,21,22,23,24] (P 481) (P 483)) (d 368 380)) (d 352 380)) (d 320 380))) (O 304 [31,32,33] (O 288 [31,32,33] (O 508 [1,2,7] (O 444 [1,2,7,31,32,33] (O 432 [1,2,7,31,32,33] (O 446 [1,2,7,31,32,33] (P 73) (P 75)) (O 478 [1,2,41] (P 75) (P 81))) (O 432 [25,31,32] (P 5113) (d 432 444))) (d 376 508)) (d 288 376)) (d 304 376)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_4_3 : runCert 4 3 cert_4_3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_5_3 : runCert 5 3 cert_5_3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_5_4 : runCert 5 4 cert_5_4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_6_3 : runCert 6 3 cert_6_3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_6_4 : runCert 6 4 cert_6_4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_6_5 : runCert 6 5 cert_6_5 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_7_3 : runCert 7 3 cert_7_3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_7_4 : runCert 7 4 cert_7_4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_7_5 : runCert 7 5 cert_7_5 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_7_6 : runCert 7 6 cert_7_6 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_8_3 : runCert 8 3 cert_8_3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_8_4 : runCert 8 4 cert_8_4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_8_5 : runCert 8 5 cert_8_5 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_8_6 : runCert 8 6 cert_8_6 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_8_7 : runCert 8 7 cert_8_7 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_9_3 : runCert 9 3 cert_9_3 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_9_4 : runCert 9 4 cert_9_4 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_9_5 : runCert 9 5 cert_9_5 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_9_6 : runCert 9 6 cert_9_6 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_9_7 : runCert 9 7 cert_9_7 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma cert_ok_9_8 : runCert 9 8 cert_9_8 = true := by decide +kernel

lemma diffuse_admissible_4 : ∀ P : Nat → Prop, Diffuse 4 P → Admissible 4 P :=
  diffuse_admissible_step (n := 4) (by omega)
    (fun Q hQ => admissible_three hQ)
    (fun r hr3 hr4 => by interval_cases r; exact ⟨cert_4_3, cert_ok_4_3⟩)

lemma diffuse_admissible_5 : ∀ P : Nat → Prop, Diffuse 5 P → Admissible 5 P :=
  diffuse_admissible_step (n := 5) (by omega)
    diffuse_admissible_4
    (fun r hr3 hr5 => by
      interval_cases r
      · exact ⟨cert_5_3, cert_ok_5_3⟩
      · exact ⟨cert_5_4, cert_ok_5_4⟩)

lemma diffuse_admissible_6 : ∀ P : Nat → Prop, Diffuse 6 P → Admissible 6 P :=
  diffuse_admissible_step (n := 6) (by omega)
    diffuse_admissible_5
    (fun r hr3 hr6 => by
      interval_cases r
      · exact ⟨cert_6_3, cert_ok_6_3⟩
      · exact ⟨cert_6_4, cert_ok_6_4⟩
      · exact ⟨cert_6_5, cert_ok_6_5⟩)

lemma diffuse_admissible_7 : ∀ P : Nat → Prop, Diffuse 7 P → Admissible 7 P :=
  diffuse_admissible_step (n := 7) (by omega)
    diffuse_admissible_6
    (fun r hr3 hr7 => by
      interval_cases r
      · exact ⟨cert_7_3, cert_ok_7_3⟩
      · exact ⟨cert_7_4, cert_ok_7_4⟩
      · exact ⟨cert_7_5, cert_ok_7_5⟩
      · exact ⟨cert_7_6, cert_ok_7_6⟩)

lemma diffuse_admissible_8 : ∀ P : Nat → Prop, Diffuse 8 P → Admissible 8 P :=
  diffuse_admissible_step (n := 8) (by omega)
    diffuse_admissible_7
    (fun r hr3 hr8 => by
      interval_cases r
      · exact ⟨cert_8_3, cert_ok_8_3⟩
      · exact ⟨cert_8_4, cert_ok_8_4⟩
      · exact ⟨cert_8_5, cert_ok_8_5⟩
      · exact ⟨cert_8_6, cert_ok_8_6⟩
      · exact ⟨cert_8_7, cert_ok_8_7⟩)

lemma diffuse_admissible_9 : ∀ P : Nat → Prop, Diffuse 9 P → Admissible 9 P :=
  diffuse_admissible_step (n := 9) (by omega)
    diffuse_admissible_8
    (fun r hr3 hr9 => by
      interval_cases r
      · exact ⟨cert_9_3, cert_ok_9_3⟩
      · exact ⟨cert_9_4, cert_ok_9_4⟩
      · exact ⟨cert_9_5, cert_ok_9_5⟩
      · exact ⟨cert_9_6, cert_ok_9_6⟩
      · exact ⟨cert_9_7, cert_ok_9_7⟩
      · exact ⟨cert_9_8, cert_ok_9_8⟩)

lemma diffuse_admissible_4_to_9 (n : Nat) (h4 : 4 ≤ n) (h9 : n ≤ 9) :
    ∀ P : Nat → Prop, Diffuse n P → Admissible n P := by
  interval_cases n
  · exact diffuse_admissible_4
  · exact diffuse_admissible_5
  · exact diffuse_admissible_6
  · exact diffuse_admissible_7
  · exact diffuse_admissible_8
  · exact diffuse_admissible_9

end OMA.Arxiv2203H2

theorem OMA.solution : OMA.R_arxiv_2203_16658_R1.H2 := by
  intro G _ S h0 h4 h9
  let e : Fin S.card ≃ {x : G // x ∈ S} := S.equivFin.symm
  let f : Fin S.card ↪ G := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf0 : ∀ i : Fin S.card, f i ≠ 0 := fun i hi => h0 (hi ▸ (e i).property)
  have hfS : ∀ x : G, x ∈ S ↔ ∃ i : Fin S.card, f i = x := by
    intro x
    constructor
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩; exact (e i).property
  have hD := OMA.Arxiv2203H2.diffuse_P_of f hf0
  have hadm := OMA.Arxiv2203H2.diffuse_admissible_4_to_9 S.card h4 h9 _ hD
  exact OMA.Arxiv2203H2.sequenceable_of_admissible f hfS hadm
