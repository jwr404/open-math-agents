import OMAReductions.R_Erdos78_erdos_78_R1

/-!
# Reduction `Erdos78.erdos_78.R1.H1.R1`

Splits the self-complementary clique-free core into:

* `H1` (open): weakly explicit graphs on `2 ^ k` with `NoHomogeneousSet` of order `⌈c * k⌉`
  (no self-complementarity required).
* `H2` (plumbing): a polynomial-time P4-blowup transformer that turns any such family into a
  self-complementary `CliqueFree (2 * m)` family on `4 * n` vertices.

`H2` packages the abstract `p4_blowup_selfComp_and_cliqueFree` of the parent reduction as an
`IsPolyTime` adjacency oracle; proving it is engineering. `H1` is the remaining Ramsey core.
-/

-- Credit: @jwr404

namespace OMA.R_Erdos78_erdos_78_R1_H1_R1

open Filter Real ComplexityTheory Erdos78

/-- Open core: weakly explicit graphs on powers of two with no homogeneous set of size `⌈c * k⌉`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ k : ℕ in atTop,
      NoHomogeneousSet (explicitGraph adj (2 ^ k)) ⌈c * (k : ℝ)⌉₊

/-- Plumbing: every poly-time adjacency oracle has a poly-time P4-blowup whose `4 * n`-vertex
graph is self-complementary and `CliqueFree (2 * m)` whenever the original `n`-vertex graph has
`NoHomogeneousSet m`. -/
def H2 : Prop :=
  ∀ (adj : List Bool × ℕ × ℕ → Bool), IsPolyTime adj →
    ∃ adj4 : List Bool × ℕ × ℕ → Bool, IsPolyTime adj4 ∧
      ∀ n m : ℕ, NoHomogeneousSet (explicitGraph adj n) m →
        Nonempty (explicitGraph adj4 (4 * n) ≃g (explicitGraph adj4 (4 * n))ᶜ) ∧
          (explicitGraph adj4 (4 * n)).CliqueFree (2 * m)

lemma pow_four_shift (k : ℕ) (hk : 2 ≤ k) : 4 * 2 ^ (k - 2) = 2 ^ k := by
  have : 4 * 2 ^ (k - 2) = 2 ^ 2 * 2 ^ (k - 2) := by norm_num
  rw [this, ← pow_add]
  congr 1
  omega

/-- Identify the `4 * 2^(k-2)`-vertex explicit graph with the `2^k`-vertex one. -/
lemma explicitGraph_cast (adj4 : List Bool × ℕ × ℕ → Bool) (k : ℕ) (hk : 2 ≤ k) :
    Nonempty (explicitGraph adj4 (4 * 2 ^ (k - 2)) ≃g explicitGraph adj4 (2 ^ k)) := by
  let e := finCongr (pow_four_shift k hk)
  refine ⟨{ toEquiv := e
            map_rel_iff' := ?_ }⟩
  intro a b
  have hlist : List.replicate (4 * 2 ^ (k - 2)) true = List.replicate (2 ^ k) true := by
    rw [pow_four_shift k hk]
  simp [explicitGraph, SimpleGraph.fromRel_adj, Fin.ext_iff, e, finCongr, hlist]

/-- Bound used to absorb the factor-two blowup and the `k ↦ k - 2` shift. -/
lemma two_ceil_le_four (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      2 * ⌈c * ((k : ℝ) - 2)⌉₊ ≤ ⌈(4 * c) * (k : ℝ)⌉₊ := by
  refine eventually_atTop.2 ⟨max 3 ⌈(1 : ℝ) / c + 2⌉₊, fun k hk => ?_⟩
  have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := by omega
  have hkc : (1 : ℝ) / c + 2 ≤ k := by
    have := le_trans (le_max_right 3 ⌈(1 : ℝ) / c + 2⌉₊) hk
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hx0 : 0 ≤ c * ((k : ℝ) - 2) := by
    have : (0 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    exact mul_nonneg hc.le this
  have hceil : (⌈c * ((k : ℝ) - 2)⌉₊ : ℝ) ≤ c * ((k : ℝ) - 2) + 1 :=
    (Nat.ceil_lt_add_one hx0).le
  have hmul : (2 * ⌈c * ((k : ℝ) - 2)⌉₊ : ℝ) ≤ 2 * c * ((k : ℝ) - 2) + 2 := by
    nlinarith
  have hmain : 2 * c * ((k : ℝ) - 2) + 2 ≤ 4 * c * (k : ℝ) := by
    have : (1 : ℝ) ≤ c * ((k : ℝ) + 2) := by
      have hle : (1 : ℝ) / c + 2 ≤ k := hkc
      have := mul_le_mul_of_nonneg_left hle hc.le
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp [hcne] at this
      linarith
    nlinarith
  have hgoalR : (2 * ⌈c * ((k : ℝ) - 2)⌉₊ : ℝ) ≤ (4 * c) * (k : ℝ) :=
    hmul.trans hmain
  have : (2 * ⌈c * ((k : ℝ) - 2)⌉₊ : ℝ) ≤ ⌈(4 * c) * (k : ℝ)⌉₊ :=
    hgoalR.trans (Nat.le_ceil _)
  exact_mod_cast this

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R1.H1 := by
  intro h1 h2
  obtain ⟨c, hc, adj, hadj, hev⟩ := h1
  obtain ⟨adj4, hadj4, hblow⟩ := h2 adj hadj
  refine ⟨4 * c, by positivity, adj4, hadj4, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  obtain ⟨K2, hK2⟩ := eventually_atTop.1 (two_ceil_le_four c hc)
  refine eventually_atTop.2 ⟨max (K + 2) K2, fun k hk => ?_⟩
  have hkK : K + 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkK2 : K2 ≤ k := le_trans (le_max_right _ _) hk
  have hk2 : 2 ≤ k := by omega
  have hKm : K ≤ k - 2 := by omega
  have hcore := hK (k - 2) hKm
  have hsc_cf := hblow (2 ^ (k - 2)) ⌈c * ((k - 2 : ℕ) : ℝ)⌉₊ hcore
  obtain ⟨e⟩ := explicitGraph_cast adj4 k hk2
  refine ⟨?_, ?_⟩
  · -- Self-complementarity transports along the identification.
    obtain ⟨esc⟩ := hsc_cf.1
    refine ⟨e.symm.trans (esc.trans ?_)⟩
    exact
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro x y
          simp [SimpleGraph.compl_adj, e.map_rel_iff] }
  · -- Clique-freeness transports, then weakens the size bound.
    have hcf0 : (explicitGraph adj4 (2 ^ k)).CliqueFree (2 * ⌈c * ((k - 2 : ℕ) : ℝ)⌉₊) :=
      hsc_cf.2.comap ⟨e.symm.toEmbedding.toCopy⟩
    have hm : 2 * ⌈c * ((k - 2 : ℕ) : ℝ)⌉₊ ≤ ⌈(4 * c) * (k : ℝ)⌉₊ := by
      have := hK2 k hkK2
      have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk2]; simp
      simpa [hcast] using this
    exact hcf0.mono hm

end OMA.R_Erdos78_erdos_78_R1_H1_R1
