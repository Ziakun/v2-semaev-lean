-- SPDX-License-Identifier: Apache-2.0
import EllipticCoverage.M1TwoTorsionSemaev.SemaevNorm

/-!
# Coefficient `ℓ¹`-norm bound for the resultant

For `P, Q : Polynomial (MvPolynomial σ ℤ)` we bound the `ℓ¹` coefficient norm of
the resultant by a product of the coefficient norms of `P` and `Q`, directly from
the Leibniz expansion of the Sylvester determinant.

If `P` has at most `m` coefficients with total `ℓ¹` norm `A` and `Q` at most `n`
coefficients with total `ℓ¹` norm `B`, then

  `l1Norm (resultant P Q m n) ≤ A ^ n * B ^ m`.

The proof uses the fact that the determinant can be expanded along columns: there
are `n` columns built from the coefficients of `P` and `m` columns built from the
coefficients of `Q`.
-/

namespace EllipticCoverage.M1SemaevSn

open MvPolynomial
open scoped BigOperators

open EllipticCoverage.M1TwoTorsionSemaev
  (l1Norm l1Norm_add_le l1Norm_neg l1Norm_sub_le l1Norm_mul_le l1Norm_prod_le
   l1Norm_sum_le l1Norm_zero l1Norm_one l1Norm_ite l1Norm_C l1Norm_natCast)

/-- Sum of the `ℓ¹` coefficient norms of the coefficients of `f` in degrees
`0, …, m`. -/
noncomputable def coeffL1Sum {σ : Type*} (f : Polynomial (MvPolynomial σ ℤ)) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), l1Norm (f.coeff k)

/-- The cast of a unit `±1` into `MvPolynomial σ ℤ` has `ℓ¹` norm at most `1`. -/
lemma l1Norm_intCast_units_le {σ : Type*} [DecidableEq σ] (u : ℤˣ) :
    l1Norm ((u : ℤ) : MvPolynomial σ ℤ) ≤ 1 := by
  rcases Int.units_eq_one_or u with h | h
  · subst h
    simp [l1Norm_one]
  · subst h
    simp [l1Norm_neg, l1Norm_one]

/-- The Leibniz expansion bound: the `ℓ¹` norm of a determinant is at most the
product of the `ℓ¹` norms of the column sums. -/
theorem l1Norm_det_le {σ : Type*} [DecidableEq σ] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)) :
    l1Norm M.det ≤ ∏ j : Fin N, ∑ i : Fin N, l1Norm (M i j) := by
  classical
  rw [Matrix.det_apply']
  calc
    l1Norm (∑ σ' : Equiv.Perm (Fin N),
        (↑(↑(Equiv.Perm.sign σ') : ℤ) : MvPolynomial σ ℤ) *
          ∏ i, M (σ' i) i)
        ≤ ∑ σ' : Equiv.Perm (Fin N),
            l1Norm ((↑(↑(Equiv.Perm.sign σ') : ℤ) : MvPolynomial σ ℤ) *
              ∏ i, M (σ' i) i) := l1Norm_sum_le _ _
    _ ≤ ∑ σ' : Equiv.Perm (Fin N), l1Norm (∏ i, M (σ' i) i) := by
      apply Finset.sum_le_sum
      intro σ' _
      calc
        l1Norm ((↑(↑(Equiv.Perm.sign σ') : ℤ) : MvPolynomial σ ℤ) *
            ∏ i, M (σ' i) i)
            ≤ l1Norm ((↑(↑(Equiv.Perm.sign σ') : ℤ) : MvPolynomial σ ℤ)) *
                l1Norm (∏ i, M (σ' i) i) := l1Norm_mul_le _ _
        _ ≤ 1 * l1Norm (∏ i, M (σ' i) i) := by
          exact Nat.mul_le_mul_right _ (l1Norm_intCast_units_le (Equiv.Perm.sign σ'))
        _ = l1Norm (∏ i, M (σ' i) i) := one_mul _
    _ ≤ ∑ σ' : Equiv.Perm (Fin N), ∏ i : Fin N, l1Norm (M (σ' i) i) := by
      apply Finset.sum_le_sum
      intro σ' _
      exact l1Norm_prod_le _ _
    _ ≤ ∑ f : Fin N → Fin N, ∏ i : Fin N, l1Norm (M (f i) i) := by
      have hinj : ∀ σ' ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
          ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
          (σ' : Fin N → Fin N) = (τ : Fin N → Fin N) → σ' = τ := by
        intro σ' _ τ _ h
        exact Equiv.coe_fn_injective h
      calc
        ∑ σ' : Equiv.Perm (Fin N), ∏ i : Fin N, l1Norm (M (σ' i) i)
            = ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).image
                (fun σ' : Equiv.Perm (Fin N) => (σ' : Fin N → Fin N)),
                ∏ i : Fin N, l1Norm (M (f i) i) := by
              exact (Finset.sum_image
                (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
                (f := fun f : Fin N → Fin N => ∏ i : Fin N, l1Norm (M (f i) i))
                (g := fun σ' : Equiv.Perm (Fin N) => (σ' : Fin N → Fin N))
                hinj).symm
        _ ≤ ∑ f : Fin N → Fin N, ∏ i : Fin N, l1Norm (M (f i) i) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro f _
                exact Finset.mem_univ f
              · intro f _ _
                exact Nat.zero_le _
    _ = ∏ i : Fin N, ∑ j : Fin N, l1Norm (M j i) := by
      rw [Finset.prod_univ_sum]
      simp

/-- The sum of `ℓ¹` norms over one `Q`-column of the Sylvester matrix is bounded
by the coefficient norm sum of `Q`. -/
lemma sum_l1Norm_sylvester_col_left {σ : Type*} [DecidableEq σ]
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) (j₁ : Fin m) :
    ∑ i : Fin (m + n), l1Norm (Polynomial.sylvester f g m n i (Fin.castAdd n j₁))
      ≤ ∑ k ∈ Finset.range (n + 1), l1Norm (g.coeff k) := by
  classical
  have hterm : ∀ i : Fin (m + n),
      l1Norm (Polynomial.sylvester f g m n i (Fin.castAdd n j₁)) =
        if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n) then
          l1Norm (g.coeff ((i : ℕ) - (j₁ : ℕ))) else 0 := by
    intro i
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, l1Norm_ite]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  let s : Finset (Fin (m + n)) :=
    Finset.univ.filter (fun i => (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n))
  have hsum_eq : (∑ i : Fin (m + n),
        if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n) then
          l1Norm (g.coeff ((i : ℕ) - (j₁ : ℕ))) else 0)
      = ∑ i ∈ s, l1Norm (g.coeff ((i : ℕ) - (j₁ : ℕ))) := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have hmem : ∀ i ∈ s, (i : ℕ) - (j₁ : ℕ) ∈ Finset.range (n + 1) := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  have hinj : ∀ i ∈ s, ∀ i' ∈ s,
      (i : ℕ) - (j₁ : ℕ) = (i' : ℕ) - (j₁ : ℕ) → i = i' := by
    intro i hi i' hi' h
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi hi'
    exact Fin.ext (by omega)
  calc
    ∑ i ∈ s, l1Norm (g.coeff ((i : ℕ) - (j₁ : ℕ)))
        = ∑ k ∈ s.image (fun i : Fin (m + n) => (i : ℕ) - (j₁ : ℕ)),
            l1Norm (g.coeff k) := by
          exact (Finset.sum_image (s := s)
            (f := fun k : ℕ => l1Norm (g.coeff k))
            (g := fun i : Fin (m + n) => (i : ℕ) - (j₁ : ℕ)) hinj).symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), l1Norm (g.coeff k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨i, hi, hik⟩
            rw [← hik]
            exact hmem i hi
          · intro k _ _
            exact Nat.zero_le _

/-- The sum of `ℓ¹` norms over one `P`-column of the Sylvester matrix is bounded
by the coefficient norm sum of `P`. -/
lemma sum_l1Norm_sylvester_col_right {σ : Type*} [DecidableEq σ]
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) (j₁ : Fin n) :
    ∑ i : Fin (m + n), l1Norm (Polynomial.sylvester f g m n i (Fin.natAdd m j₁))
      ≤ ∑ k ∈ Finset.range (m + 1), l1Norm (f.coeff k) := by
  classical
  have hterm : ∀ i : Fin (m + n),
      l1Norm (Polynomial.sylvester f g m n i (Fin.natAdd m j₁)) =
        if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + m) then
          l1Norm (f.coeff ((i : ℕ) - (j₁ : ℕ))) else 0 := by
    intro i
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, l1Norm_ite]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  let s : Finset (Fin (m + n)) :=
    Finset.univ.filter (fun i => (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + m))
  have hsum_eq : (∑ i : Fin (m + n),
        if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + m) then
          l1Norm (f.coeff ((i : ℕ) - (j₁ : ℕ))) else 0)
      = ∑ i ∈ s, l1Norm (f.coeff ((i : ℕ) - (j₁ : ℕ))) := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have hmem : ∀ i ∈ s, (i : ℕ) - (j₁ : ℕ) ∈ Finset.range (m + 1) := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  have hinj : ∀ i ∈ s, ∀ i' ∈ s,
      (i : ℕ) - (j₁ : ℕ) = (i' : ℕ) - (j₁ : ℕ) → i = i' := by
    intro i hi i' hi' h
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi hi'
    exact Fin.ext (by omega)
  calc
    ∑ i ∈ s, l1Norm (f.coeff ((i : ℕ) - (j₁ : ℕ)))
        = ∑ k ∈ s.image (fun i : Fin (m + n) => (i : ℕ) - (j₁ : ℕ)),
            l1Norm (f.coeff k) := by
          exact (Finset.sum_image (s := s)
            (f := fun k : ℕ => l1Norm (f.coeff k))
            (g := fun i : Fin (m + n) => (i : ℕ) - (j₁ : ℕ)) hinj).symm
    _ ≤ ∑ k ∈ Finset.range (m + 1), l1Norm (f.coeff k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨i, hi, hik⟩
            rw [← hik]
            exact hmem i hi
          · intro k _ _
            exact Nat.zero_le _

/-- **Resultant coefficient norm bound.** The `ℓ¹` coefficient norm of the
resultant of `f` and `g` (with Sylvester parameters `m` and `n`) is at most
`A ^ n * B ^ m`, where `A` bounds the total `ℓ¹` norm of the first `m + 1`
coefficients of `f` and `B` that of the first `n + 1` coefficients of `g`. -/
theorem l1Norm_resultant_le {σ : Type*} [DecidableEq σ]
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) :
    l1Norm (Polynomial.resultant f g m n)
      ≤ (coeffL1Sum f m) ^ n * (coeffL1Sum g n) ^ m := by
  classical
  rw [Polynomial.resultant]
  calc
    l1Norm (Polynomial.sylvester f g m n).det
        ≤ ∏ j : Fin (m + n),
            ∑ i : Fin (m + n), l1Norm (Polynomial.sylvester f g m n i j) :=
          l1Norm_det_le _
    _ = (∏ j : Fin m,
            ∑ i : Fin (m + n),
              l1Norm (Polynomial.sylvester f g m n i (Fin.castAdd n j))) *
          (∏ j : Fin n,
            ∑ i : Fin (m + n),
              l1Norm (Polynomial.sylvester f g m n i (Fin.natAdd m j))) := by
          rw [Fin.prod_univ_add]
    _ ≤ (∑ k ∈ Finset.range (n + 1), l1Norm (g.coeff k)) ^ m *
          (∑ k ∈ Finset.range (m + 1), l1Norm (f.coeff k)) ^ n := by
          apply Nat.mul_le_mul
          · simpa using Finset.prod_le_pow_card
              (Finset.univ : Finset (Fin m))
              (fun j : Fin m => ∑ i : Fin (m + n),
                l1Norm (Polynomial.sylvester f g m n i (Fin.castAdd n j)))
              (∑ k ∈ Finset.range (n + 1), l1Norm (g.coeff k))
              (fun j _ => sum_l1Norm_sylvester_col_left f g m n j)
          · simpa using Finset.prod_le_pow_card
              (Finset.univ : Finset (Fin n))
              (fun j : Fin n => ∑ i : Fin (m + n),
                l1Norm (Polynomial.sylvester f g m n i (Fin.natAdd m j)))
              (∑ k ∈ Finset.range (m + 1), l1Norm (f.coeff k))
              (fun j _ => sum_l1Norm_sylvester_col_right f g m n j)
    _ = (coeffL1Sum f m) ^ n * (coeffL1Sum g n) ^ m := by
          unfold coeffL1Sum
          rw [Nat.mul_comm]

end EllipticCoverage.M1SemaevSn
