import Mathlib

/-!
# Isomorphic copies of $c_0$ in the projective tensor products

Source: https://mathoverflow.net/questions/461792
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_461792

open scoped BigOperators TensorProduct

/-- A real normed space `Y` is reflexive if the canonical evaluation map `Y → Y**` is surjective. -/
def IsReflexiveSpace (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)

/-- The projective tensor norm `π` on the algebraic tensor product `Y ⊗_ℝ Y`:
`π(u) = inf { ∑_k ‖x_k‖ * ‖y_k‖ : u = ∑_k x_k ⊗ y_k }`. -/
noncomputable def projNorm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : TensorProduct ℝ Y Y) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (x y : Fin m → Y),
    u = ∑ k : Fin m, x k ⊗ₜ[ℝ] y k ∧ r = ∑ k : Fin m, ‖x k‖ * ‖y k‖}

/-- A normed space `(V, n)` (equivalently its Banach space completion) contains an isomorphic
copy of `c₀` if there is a sequence `(u_k)` in `V` equivalent to the unit vector basis of `c₀`. -/
def ContainsC0 {V : Type*} [AddCommGroup V] [Module ℝ V] (n : V → ℝ) : Prop :=
  ∃ (u : ℕ → V) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      c * ((s.sup (fun i => ‖a i‖₊) : NNReal) : ℝ) ≤ n (∑ i ∈ s, a i • u i) ∧
      n (∑ i ∈ s, a i • u i) ≤ C * ((s.sup (fun i => ‖a i‖₊) : NNReal) : ℝ)

/-- Does there exist a reflexive real Banach space `Y` such that the projective tensor product
`Y ⊗̂_π Y` contains an isomorphic copy of `c₀`? -/
theorem main :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      IsReflexiveSpace Y ∧ ContainsC0 (projNorm (Y := Y)) := by
  sorry

end OMA.S_mo_461792
