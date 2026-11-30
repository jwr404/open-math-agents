import Mathlib

/-!
# Ultrapowers and complemented subspaces

Source: https://mathoverflow.net/questions/161863
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_161863

open Filter

/-- A closed subspace `Y` of a real Banach space `X` is complemented in `X` if there exists a
bounded linear projection `P : X →L[ℝ] Y` with `P y = y` for all `y ∈ Y`. -/
def IsComplemented {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∃ P : X →L[ℝ] Y, ∀ y : Y, P (y : X) = y

/-- The ultrapower `Y_𝒰` is complemented in `X_𝒰` (for an ultrafilter `𝒰` on `ℕ`) if there is a
linear lift `P : ℓ_∞(ℕ, X) →ₗ[ℝ] ℓ_∞(ℕ, X)` landing in `ℓ_∞(ℕ, Y)`, bounded with respect to the
ultrapower seminorm `lim_{n → 𝒰} ‖x_n‖` (hence descending to a bounded linear operator `X_𝒰 → Y_𝒰`),
and fixing `Y_𝒰` modulo `𝒰`-null sequences. -/
def IsUltrapowerComplemented {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (U : Ultrafilter ℕ) : Prop :=
  ∃ (P : lp (fun _ : ℕ => X) ⊤ →ₗ[ℝ] lp (fun _ : ℕ => X) ⊤) (C : ℝ),
    0 < C ∧
    (∀ x n, (P x : ℕ → X) n ∈ Y) ∧
    (∀ x, limUnder (U : Filter ℕ) (fun n => ‖(P x : ℕ → X) n‖) ≤
      C * limUnder (U : Filter ℕ) (fun n => ‖(x : ℕ → X) n‖)) ∧
    (∀ x : lp (fun _ : ℕ => X) ⊤, (∀ n, (x : ℕ → X) n ∈ Y) →
      Tendsto (fun n => ‖(P x : ℕ → X) n - (x : ℕ → X) n‖) (U : Filter ℕ) (nhds 0))

/-- Question 1 of MO 161863:
Let `Y` be a closed subspace of a real Banach space `X`, and let `𝒰` be a nontrivial (nonprincipal)
ultrafilter on `ℕ`. If the natural copy of the ultrapower `Y_𝒰` is complemented in `X_𝒰`, must
`Y` be complemented in `X`? -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Y : Submodule ℝ X), IsClosed (Y : Set X) →
      ∀ (U : Ultrafilter ℕ), (∀ s : Set ℕ, s.Finite → s ∉ U) →
        IsUltrapowerComplemented Y U → IsComplemented Y := by
  sorry

end OMA.S_mo_161863
