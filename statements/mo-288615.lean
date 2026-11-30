import Mathlib

/-!
# Is every weakly Lindelof Banach space a $D$-space?

Source: https://mathoverflow.net/questions/288615
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_288615

/-- A topological space `T` is a `D`-space if for every open neighborhood assignment `U`
(i.e., `U x` is open and `x ∈ U x` for every `x : T`), there is a closed discrete subset `D ⊆ T`
such that `⋃ x ∈ D, U x = Set.univ`. -/
def IsDSpace (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ U : T → Set T, (∀ x : T, IsOpen (U x) ∧ x ∈ U x) →
    ∃ D : Set T, IsClosed D ∧ DiscreteTopology D ∧ (⋃ x ∈ D, U x) = Set.univ

/-- Is every real Banach space that is Lindelöf in its weak topology a `D`-space in its weak
topology? -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      LindelofSpace (WeakSpace ℝ X) → IsDSpace (WeakSpace ℝ X) := by
  sorry

end OMA.S_mo_288615
