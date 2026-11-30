import Mathlib

/-!
# Positive $p$-summing operators and disjoint $p$-summing operators

Source: https://mathoverflow.net/questions/326975
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_326975

open scoped BigOperators

/-- A real Banach space `X` equipped with a lattice order is a Banach lattice if the order is
translation-invariant, positive scalar multiplication preserves nonnegativity, and the norm is
a lattice norm: `|x| ≤ |y| → ‖x‖ ≤ ‖y‖` where `|x| = x ⊔ (-x)`. -/
def IsBanachLattice (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] : Prop :=
  (∀ x y z : X, x ≤ y → x + z ≤ y + z) ∧
  (∀ (c : ℝ) (x : X), 0 ≤ c → 0 ≤ x → 0 ≤ c • x) ∧
  (∀ x y : X, x ⊔ (-x) ≤ y ⊔ (-y) → ‖x‖ ≤ ‖y‖)

/-- The weak `ℓ_p` norm of a finite tuple `x : Fin n → X`:
`sup_{x* ∈ B_{X*}} (∑_i |x*(x_i)|^p)^{1/p}`. -/
noncomputable def weakLpNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (p : ℝ) (x : Fin n → X) : ℝ :=
  sSup {r : ℝ | ∃ xStar : StrongDual ℝ X,
    ‖xStar‖ ≤ 1 ∧ r = (∑ i : Fin n, |xStar (x i)| ^ p) ^ (1 / p)}

/-- A bounded linear operator `T : X →L[ℝ] E` from a Banach lattice `X` to a Banach space `E`
is positive `p`-summing (Blasco 1987) if there exists `C > 0` such that
`(∑_i ‖T(x_i)‖^p)^{1/p} ≤ C * sup_{x* ∈ B_{X*}} (∑_i |x*(x_i)|^p)^{1/p}`
for all finite tuples of positive vectors `x_1, ..., x_n ≥ 0` in `X`. -/
def IsPositivePSumming {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (T : X →L[ℝ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → X), (∀ i, 0 ≤ x i) →
    (∑ i : Fin n, ‖T (x i)‖ ^ p) ^ (1 / p) ≤ C * weakLpNorm p x

/-- A bounded linear operator `T : X →L[ℝ] E` from a Banach lattice `X` to a Banach space `E`
is disjoint `p`-summing if there exists `C > 0` such that the same inequality holds for all
finite tuples of pairwise disjoint positive vectors `x_1, ..., x_n ≥ 0` (`x_i ⊓ x_j = 0` for
`i ≠ j`). -/
def IsDisjointPSumming {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (T : X →L[ℝ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → X),
    (∀ i, 0 ≤ x i) → (∀ i j, i ≠ j → x i ⊓ x j = 0) →
    (∑ i : Fin n, ‖T (x i)‖ ^ p) ^ (1 / p) ≤ C * weakLpNorm p x

/-- Do positive `p`-summing operators and disjoint `p`-summing operators coincide (for `1 ≤ p < ∞`)?
Since every positive `p`-summing operator is trivially disjoint `p`-summing, this asks whether
every disjoint `p`-summing operator from a Banach lattice to a Banach space is positive
`p`-summing. -/
theorem main :
    ∀ (p : ℝ), 1 ≤ p →
      ∀ {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
        [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        IsBanachLattice X →
        ∀ T : X →L[ℝ] E, IsDisjointPSumming p T → IsPositivePSumming p T := by
  sorry

end OMA.S_mo_326975
