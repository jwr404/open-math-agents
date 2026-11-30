import Mathlib

/-!
# Weakly null sequences in projective tensor products

Source: https://mathoverflow.net/questions/439122
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_439122

open Filter

/-- An element of the projective tensor product `E ⊗̂_π E*`, represented as an absolutely
convergent series `∑_{k=0}^∞ e_k ⊗ f_k` with `∑_k ‖e_k‖ * ‖f_k‖ < ∞`. -/
structure ProjTensorElem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  vec : ℕ → E
  dual : ℕ → StrongDual ℝ E
  summable_norm : Summable fun k : ℕ => ‖vec k‖ * ‖dual k‖

/-- The canonical duality pairing `⟨u, T⟩ = ∑_{k=0}^∞ (T f_k)(e_k)` between
`u ∈ E ⊗̂_π E*` and `T ∈ B(E*) ≅ (E ⊗̂_π E*)*`. -/
noncomputable def pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ProjTensorElem E) (T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) : ℝ :=
  ∑' k : ℕ, (T (u.dual k)) (u.vec k)

/-- Question 2 of MO 439122:
Let `E` be a real Banach space, `(u_n)` a weakly null sequence in the projective tensor product
`E ⊗̂_π E*`, and `(x_n)` a bounded sequence in `B(E*) = (E ⊗̂_π E*)*` such that `x_n → 0` in the
strong operator topology (SOT) and `x_n^* → 0` in SOT. Does it follow that `⟨u_n, x_n⟩ → 0`? -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (u : ℕ → ProjTensorElem E)
      (_hu_weak : ∀ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E,
        Tendsto (fun n : ℕ => pair (u n) T) atTop (nhds 0))
      (x : ℕ → (StrongDual ℝ E →L[ℝ] StrongDual ℝ E))
      (_hx_bdd : ∃ M : ℝ, ∀ n : ℕ, ‖x n‖ ≤ M)
      (_hx_sot : ∀ φ : StrongDual ℝ E, Tendsto (fun n : ℕ => x n φ) atTop (nhds 0))
      (_hx_dual_sot : ∀ ψ : StrongDual ℝ (StrongDual ℝ E),
        Tendsto (fun n : ℕ => ψ.comp (x n)) atTop (nhds 0)),
      Tendsto (fun n : ℕ => pair (u n) (x n)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_439122
