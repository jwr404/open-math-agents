import Mathlib

/-!
# Norm-controlled inverses vs uniform openness of multiplication

Source: https://mathoverflow.net/questions/353324
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_353324

/-- A unital commutative complex Banach algebra `A` is semisimple if its Gelfand transform
`a ↦ (φ ↦ φ a)` on the character space `A →ₐ[ℂ] ℂ` is injective. -/
def IsSemisimple (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] : Prop :=
  ∀ a : A, (∀ φ : A →ₐ[ℂ] ℂ, φ a = 0) → a = 0

/-- The sup-norm `‖â‖_∞` of the Gelfand transform of `a ∈ A`. -/
noncomputable def gelfandNorm {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] (a : A) : ℝ :=
  sSup (Set.range fun φ : A →ₐ[ℂ] ℂ => ‖φ a‖)

/-- A unital commutative complex Banach algebra `A` has norm-controlled inverses if there exists
`h : ℝ → ℝ → ℝ` (mapping `[0, ∞)²` into `[0, ∞)`) such that
`‖a⁻¹‖ ≤ h ‖a‖ ‖(a⁻¹)^‖_∞` for every invertible element `a ∈ Aˣ`. -/
def HasNormControlledInverses (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] : Prop :=
  ∃ h : ℝ → ℝ → ℝ,
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ h x y) ∧
    ∀ a : Aˣ, ‖(a⁻¹ : Aˣ).val‖ ≤ h ‖a.val‖ (gelfandNorm (a⁻¹ : Aˣ).val)

/-- Multiplication in `A` is uniformly open if for every `ε > 0` there is `δ > 0` such that
for all `x, y, z ∈ A` with `‖z - x * y‖ < δ`, there exist `x', y' ∈ A` with `‖x' - x‖ < ε`,
`‖y' - y‖ < ε`, and `x' * y' = z`. -/
def HasUniformlyOpenMul (A : Type*) [NormedCommRing A] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y z : A, ‖z - x * y‖ < δ →
      ∃ x' y' : A, ‖x' - x‖ < ε ∧ ‖y' - y‖ < ε ∧ x' * y' = z

/-- Suppose `A` is a unital semisimple commutative complex Banach algebra whose multiplication
is uniformly open. Does `A` necessarily have norm-controlled inverses? -/
theorem main :
    ∀ {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      IsSemisimple A → HasUniformlyOpenMul A → HasNormControlledInverses A := by
  sorry

end OMA.S_mo_353324
