import Mathlib

/-!
# Projective tensor squares of uniform algebras

Source: https://mathoverflow.net/questions/258717
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_258717

open scoped BigOperators TensorProduct

/-- The `n`-dimensional torus `𝕋ⁿ = Fin n → Circle`. -/
abbrev Torus (n : ℕ) : Type := Fin n → Circle

/-- The `i`-th coordinate function `z ↦ z_i` in `C(𝕋ⁿ, ℂ)`. -/
def coordFunc (n : ℕ) (i : Fin n) : C(Torus n, ℂ) :=
  ⟨fun z => (z i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩

/-- The polydisc algebra `A(𝔻ⁿ)` realized as the closed `ℂ`-subalgebra of `C(𝕋ⁿ, ℂ)` generated
by the coordinate functions `z₁, ..., z_n`. -/
noncomputable def polydiscAlg (n : ℕ) : Subalgebra ℂ C(Torus n, ℂ) :=
  (Algebra.adjoin ℂ (Set.range (coordFunc n))).topologicalClosure

/-- The projective tensor norm `π` on `X ⊗_ℂ X`. -/
noncomputable def projNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : TensorProduct ℂ X X) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (x y : Fin m → X),
    u = ∑ k : Fin m, x k ⊗ₜ[ℂ] y k ∧ r = ∑ k : Fin m, ‖x k‖ * ‖y k‖}

/-- The induced map `ι ⊗ ι : A(𝔻ⁿ) ⊗_ℂ A(𝔻ⁿ) → C(𝕋ⁿ) ⊗_ℂ C(𝕋ⁿ)` from the canonical isometric
embedding `ι : A(𝔻ⁿ) ↪ C(𝕋ⁿ)`. -/
noncomputable def iotaTensor (n : ℕ) :
    TensorProduct ℂ (polydiscAlg n) (polydiscAlg n) →ₗ[ℂ]
      TensorProduct ℂ C(Torus n, ℂ) C(Torus n, ℂ) :=
  TensorProduct.map (polydiscAlg n).val.toLinearMap (polydiscAlg n).val.toLinearMap

/-- Question 1 of MO 258717 (polydisc algebra case):
For `n ≥ 2`, does the induced projective tensor product map
`ι ⊗̂ ι : A(𝔻ⁿ) ⊗̂_π A(𝔻ⁿ) → C(𝕋ⁿ) ⊗̂_π C(𝕋ⁿ)` have closed range?
(Since `A(𝔻ⁿ)` has the approximation property, `ι ⊗̂ ι` is injective, so closed range is
equivalent to being bounded below on the algebraic tensor product `A(𝔻ⁿ) ⊗_ℂ A(𝔻ⁿ)`.) -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ c : ℝ, 0 < c ∧
        ∀ u : TensorProduct ℂ (polydiscAlg n) (polydiscAlg n),
          c * projNorm u ≤ projNorm (iotaTensor n u) := by
  sorry

end OMA.S_mo_258717
