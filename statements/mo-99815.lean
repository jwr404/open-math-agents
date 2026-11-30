import Mathlib

/-!
# What is the intersection of the closures of left invertible operators and right invertible operators?

Source: https://mathoverflow.net/questions/99815
Credit: @jwr404

For a complex Banach space `X`, let `G_l(X)`, `G_r(X)`, and `G(X)` denote the sets of
left-invertible, right-invertible, and invertible bounded linear operators in `B(X) = X →L[ℂ] X`.
We formalize the main `X = Y` question of the post: does
`closure (G_l X) ∩ closure (G_r X) = closure (G X)` hold for every complex Banach space `X`?
(We leave out the follow-up question replacing `B(X)` by a general unital Banach algebra.)
-/

namespace OMA.S_mo_99815

/-- Left-invertible bounded linear operators on `X`. -/
def leftInvertible (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set (X →L[ℂ] X) :=
  {T | ∃ S : X →L[ℂ] X, S * T = 1}

/-- Right-invertible bounded linear operators on `X`. -/
def rightInvertible (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set (X →L[ℂ] X) :=
  {T | ∃ S : X →L[ℂ] X, T * S = 1}

/-- Invertible bounded linear operators on `X`. -/
def invertible (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Set (X →L[ℂ] X) :=
  {T | IsUnit T}

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      closure (leftInvertible X) ∩ closure (rightInvertible X) = closure (invertible X) := by
  sorry

end OMA.S_mo_99815
