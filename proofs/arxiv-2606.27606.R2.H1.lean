import OMAReductions.R_arxiv_2606_27606_R2

open scoped BigOperators
open Finset OMA.S_arxiv_2606_27606

namespace OMA.P_arxiv_2606_27606_R2_H1

private def K (a b : ℕ) : ℝ :=
  ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2)

private lemma K_symm (a b : ℕ) : K a b = K b a := by
  unfold K
  ring

private lemma triple_polarize
    (e v d : ℕ → ℝ)
    (he : ∀ k, k % 2 = 1 → e k = 0)
    (hv : ∀ k, k % 2 = 0 → v k = 0)
    (hd : ∀ k, k % 2 = 0 → d k = 0)
    (p q : ℕ) :
    (e p + (v p + d p)) * (e q + (v q + d q)) * (e (p + q) + (v (p + q) + d (p + q))) -
        (e p + v p) * (e q + v q) * (e (p + q) + v (p + q)) -
        (e p + d p) * (e q + d q) * (e (p + q) + d (p + q)) +
        e p * e q * e (p + q) =
      e (p + q) * (v p * d q + d p * v q) +
        e q * (v p * d (p + q) + d p * v (p + q)) +
        e p * (v q * d (p + q) + d q * v (p + q)) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · have hpq : (p + q) % 2 = 0 := by omega
    simp [hv p hp, hv q hq, hv (p + q) hpq, hd p hp, hd q hq, hd (p + q) hpq]
  · have hpq : (p + q) % 2 = 1 := by omega
    simp [he q hq, he (p + q) hpq, hv p hp, hd p hp]
    ring
  · have hpq : (p + q) % 2 = 1 := by omega
    simp [he p hp, he (p + q) hpq, hv q hq, hd q hq]
    ring
  · have hpq : (p + q) % 2 = 0 := by omega
    simp [he p hp, he q hq, hv (p + q) hpq, hd (p + q) hpq]
    ring

private lemma E3_polarize
    (N i : ℕ) (hi : i ∈ Icc 1 N) (v : ℕ → ℝ) :
    let d : ℕ → ℝ := fun j => if j = i then 1 else 0
    E3 N (fun j => v j + d j) - E3 N v - E3 N d = 2 * (i : ℝ) ^ 3 * v i := by
  intro d
  have hterm : ∀ n : ℕ,
      (n : ℝ) ^ 3 * (v n + d n) ^ 2 - (n : ℝ) ^ 3 * v n ^ 2 - (n : ℝ) ^ 3 * d n ^ 2 =
        if n = i then 2 * (i : ℝ) ^ 3 * v i else 0 := by
    intro n
    by_cases hni : n = i
    · subst hni
      simp [d]
      ring
    · simp [d, hni]
  simp only [E3, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', if_pos hi]

private lemma sum_input_first
    (N i : ℕ) (hi : i ∈ Icc 1 N) (f g : ℕ → ℝ) :
    (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
        K p q * (f p * (if q = i then (1 : ℝ) else 0) * g (p + q))) =
      ∑ j ∈ Icc 1 N, K i j * f j * g (i + j) := by
  have hinner : ∀ p : ℕ,
      (∑ q ∈ Icc 1 N, K p q * (f p * (if q = i then (1 : ℝ) else 0) * g (p + q))) =
        K p i * f p * g (p + i) := by
    intro p
    rw [Finset.sum_eq_single i]
    · simp [mul_assoc]
    · intro q _ hqi
      simp [hqi]
    · intro hnot
      exact absurd hi hnot
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [K_symm j i, Nat.add_comm j i]

private lemma sum_input_second
    (N i : ℕ) (hi : i ∈ Icc 1 N) (f g : ℕ → ℝ) :
    (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
        K p q * ((if p = i then (1 : ℝ) else 0) * f q * g (p + q))) =
      ∑ j ∈ Icc 1 N, K i j * f j * g (i + j) := by
  rw [Finset.sum_eq_single i]
  · simp [mul_assoc]
  · intro p _ hpi
    simp [hpi]
  · intro hnot
    exact absurd hi hnot

private lemma sum_output_collapse
    (N i : ℕ) (hi : i ∈ Icc 1 N) (e v : ℕ → ℝ) :
    (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
        K p q * (e p * v q * (if p + q = i then (1 : ℝ) else 0))) =
      ∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j) := by
  have hi_le : i ≤ N := (Finset.mem_Icc.mp hi).2
  have hinner : ∀ p ∈ Icc 1 N,
      (∑ q ∈ Icc 1 N, K p q * (e p * v q * (if p + q = i then (1 : ℝ) else 0))) =
        if p ∈ Icc 1 (i - 1) then K p (i - p) * e p * v (i - p) else 0 := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    by_cases hpi : p ≤ i - 1
    · have hmem : p ∈ Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨hp1, hpi⟩
      have hqmem : i - p ∈ Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [if_pos hmem, Finset.sum_eq_single (i - p)]
      · have hadd : p + (i - p) = i := by omega
        simp [hadd, mul_assoc]
      · intro q _ hqne
        have hne : p + q ≠ i := by omega
        simp [hne]
      · intro hnot
        exact absurd hqmem hnot
    · have hnot : p ∉ Icc 1 (i - 1) := by
        intro hmem
        exact hpi (Finset.mem_Icc.mp hmem).2
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hne : p + q ≠ i := by omega
      simp [hne]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_filter]
  have hfilt : (Icc 1 N).filter (fun p => p ∈ Icc 1 (i - 1)) = Icc 1 (i - 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]

private lemma sum_output_swap
    (N i : ℕ) (hi : i ∈ Icc 1 N) (e v : ℕ → ℝ) :
    (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
        K p q * (e q * v p * (if p + q = i then (1 : ℝ) else 0))) =
      ∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j) := by
  rw [Finset.sum_comm]
  have hrew :
      (∑ q ∈ Icc 1 N, ∑ p ∈ Icc 1 N,
          K p q * (e q * v p * (if p + q = i then (1 : ℝ) else 0))) =
        ∑ q ∈ Icc 1 N, ∑ p ∈ Icc 1 N,
          K q p * (e q * v p * (if q + p = i then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [K_symm p q, Nat.add_comm p q]
  rw [hrew]
  exact sum_output_collapse N i hi e v

end OMA.P_arxiv_2606_27606_R2_H1

theorem OMA.solution : OMA.R_arxiv_2606_27606_R2.H1 := by
  intro N e v a he hv Q K_def L i hi hi_odd
  dsimp only [Q, K_def, L]
  set d : ℕ → ℝ := fun j => if j = i then (1 : ℝ) else 0
  have hd : ∀ k, k % 2 = 0 → d k = 0 := by
    intro k hk
    have hki : k ≠ i := by omega
    simp [d, hki]
  have he' : ∀ k, k % 2 = 1 → e k = 0 := fun k hk => he k (Or.inl hk)
  have hv' : ∀ k, k % 2 = 0 → v k = 0 := fun k hk => hv k (Or.inl hk)
  have hE3 := OMA.P_arxiv_2606_27606_R2_H1.E3_polarize N i hi v
  dsimp only at hE3
  have hC_step :
      C N (fun j => e j + (v j + d j)) - C N (fun j => e j + v j) - C N (fun j => e j + d j) + C N e =
        ∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
          OMA.P_arxiv_2606_27606_R2_H1.K p q *
            (e (p + q) * (v p * d q + d p * v q) +
              e q * (v p * d (p + q) + d p * v (p + q)) +
              e p * (v q * d (p + q) + d q * v (p + q))) := by
    simp only [C]
    have hadd1 : ∀ f g : ℕ → ℕ → ℝ,
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N, f p q) + (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N, g p q) =
          ∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N, (f p q + g p q) := by
      intro f g
      simp_rw [← Finset.sum_add_distrib]
    have hsub1 : ∀ f g : ℕ → ℕ → ℝ,
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N, f p q) - (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N, g p q) =
          ∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N, (f p q - g p q) := by
      intro f g
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub1, hsub1, hadd1]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hpol := OMA.P_arxiv_2606_27606_R2_H1.triple_polarize e v d he' hv' hd p q
    have hK :
        ((p : ℝ) + q) * ((p : ℝ) ^ 2 + p * q + (q : ℝ) ^ 2) =
          OMA.P_arxiv_2606_27606_R2_H1.K p q := rfl
    calc
      ((p : ℝ) + q) * ((p : ℝ) ^ 2 + p * q + (q : ℝ) ^ 2) *
          (e p + (v p + d p)) * (e q + (v q + d q)) * (e (p + q) + (v (p + q) + d (p + q))) -
        ((p : ℝ) + q) * ((p : ℝ) ^ 2 + p * q + (q : ℝ) ^ 2) *
          (e p + v p) * (e q + v q) * (e (p + q) + v (p + q)) -
        ((p : ℝ) + q) * ((p : ℝ) ^ 2 + p * q + (q : ℝ) ^ 2) *
          (e p + d p) * (e q + d q) * (e (p + q) + d (p + q)) +
        ((p : ℝ) + q) * ((p : ℝ) ^ 2 + p * q + (q : ℝ) ^ 2) *
          e p * e q * e (p + q)
          = OMA.P_arxiv_2606_27606_R2_H1.K p q *
              ((e p + (v p + d p)) * (e q + (v q + d q)) * (e (p + q) + (v (p + q) + d (p + q))) -
                (e p + v p) * (e q + v q) * (e (p + q) + v (p + q)) -
                (e p + d p) * (e q + d q) * (e (p + q) + d (p + q)) +
                e p * e q * e (p + q)) := by
            rw [hK]; ring
      _ = OMA.P_arxiv_2606_27606_R2_H1.K p q *
            (e (p + q) * (v p * d q + d p * v q) +
              e q * (v p * d (p + q) + d p * v (p + q)) +
              e p * (v q * d (p + q) + d q * v (p + q))) := by
            rw [hpol]
  have hsplit :
      (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
          OMA.P_arxiv_2606_27606_R2_H1.K p q *
            (e (p + q) * (v p * d q + d p * v q) +
              e q * (v p * d (p + q) + d p * v (p + q)) +
              e p * (v q * d (p + q) + d q * v (p + q)))) =
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
            OMA.P_arxiv_2606_27606_R2_H1.K p q * (v p * d q * e (p + q))) +
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
            OMA.P_arxiv_2606_27606_R2_H1.K p q * (d p * v q * e (p + q))) +
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
            OMA.P_arxiv_2606_27606_R2_H1.K p q * (d p * e q * v (p + q))) +
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
            OMA.P_arxiv_2606_27606_R2_H1.K p q * (e p * d q * v (p + q))) +
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
            OMA.P_arxiv_2606_27606_R2_H1.K p q * (e p * v q * d (p + q))) +
        (∑ p ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
            OMA.P_arxiv_2606_27606_R2_H1.K p q * (e q * v p * d (p + q))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have h1 := OMA.P_arxiv_2606_27606_R2_H1.sum_input_first N i hi v e
  have h2 := OMA.P_arxiv_2606_27606_R2_H1.sum_input_second N i hi v e
  have h3 := OMA.P_arxiv_2606_27606_R2_H1.sum_input_second N i hi e v
  have h4 := OMA.P_arxiv_2606_27606_R2_H1.sum_input_first N i hi e v
  have h5 := OMA.P_arxiv_2606_27606_R2_H1.sum_output_collapse N i hi e v
  have h6 := OMA.P_arxiv_2606_27606_R2_H1.sum_output_swap N i hi e v
  have hsum_combine :
      (∑ j ∈ Icc 1 N, OMA.P_arxiv_2606_27606_R2_H1.K i j * v j * e (i + j)) +
        (∑ j ∈ Icc 1 N, OMA.P_arxiv_2606_27606_R2_H1.K i j * e j * v (i + j)) =
      ∑ j ∈ Icc 1 N,
        ((i : ℝ) + j) * ((i : ℝ) ^ 2 + i * j + (j : ℝ) ^ 2) *
          (e j * v (i + j) + v j * e (i + j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change OMA.P_arxiv_2606_27606_R2_H1.K i j * v j * e (i + j) +
        OMA.P_arxiv_2606_27606_R2_H1.K i j * e j * v (i + j) =
      OMA.P_arxiv_2606_27606_R2_H1.K i j * (e j * v (i + j) + v j * e (i + j))
    ring
  have hQ_eq :
      (C N (fun j => e j + (v j + d j)) - C N e - 2 * a * E3 N (fun j => v j + d j)) -
        (C N (fun j => e j + v j) - C N e - 2 * a * E3 N v) -
        (C N (fun j => e j + d j) - C N e - 2 * a * E3 N d) =
      (C N (fun j => e j + (v j + d j)) - C N (fun j => e j + v j) -
          C N (fun j => e j + d j) + C N e) -
        2 * a * (E3 N (fun j => v j + d j) - E3 N v - E3 N d) := by
    ring
  rw [hQ_eq, hC_step, hsplit]
  dsimp only [d] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, h5, h6, hE3]
  have hK_out :
      ∑ j ∈ Icc 1 (i - 1), OMA.P_arxiv_2606_27606_R2_H1.K j (i - j) * e j * v (i - j) =
        ∑ j ∈ Icc 1 (i - 1),
          ((j : ℝ) + ↑(i - j)) * ((j : ℝ) ^ 2 + j * ↑(i - j) + (↑(i - j) : ℝ) ^ 2) *
            e j * v (i - j) := rfl
  rw [hK_out] at *
  linear_combination 2 * hsum_combine
