-- SPDX-License-Identifier: Apache-2.0
/-
  Recursive integral Semaev polynomials `S_n` and their `ℓ¹`-norm recurrence.

  `S_n` lives in `ℤ[x_0, …, x_{n-1}, a, b]` (`Fin (n+2)`), agrees with
  `SemaevNorm.S3` at `n = 3`, and is obtained from `S_{n-1}` by a resultant
  in the last abscissa.  The main result is the norm bound
  `l1Norm (Sn n) ≤ H n`.
-/
import EllipticCoverage.M1SemaevSn.ResultantNorm

set_option maxHeartbeats 1000000

namespace EllipticCoverage.M1SemaevSn

open MvPolynomial
open scoped BigOperators
open EllipticCoverage.M1TwoTorsionSemaev
  (l1Norm polyL1Norm l1Norm_add_le l1Norm_mul_le l1Norm_sum_le l1Norm_zero
   l1Norm_one l1Norm_C l1Norm_X l1Norm_pow_le)

variable {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]

omit [DecidableEq σ] in
lemma sum_l1Norm_coeff_le_polyL1Norm
    (p : Polynomial (MvPolynomial σ ℤ)) (s : Finset ℕ) :
    (∑ k ∈ s, l1Norm (p.coeff k)) ≤ polyL1Norm p := by
  classical
  unfold polyL1Norm
  calc
    (∑ k ∈ s, l1Norm (p.coeff k))
        = ∑ k ∈ s ∩ p.support, l1Norm (p.coeff k) := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro k hk hknot
          have hks : k ∉ p.support := fun h => hknot (Finset.mem_inter.mpr ⟨hk, h⟩)
          rw [Polynomial.notMem_support_iff.mp hks, l1Norm_zero]
    _ ≤ ∑ k ∈ p.support, l1Norm (p.coeff k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          intro k _ _
          exact Nat.zero_le _

omit [DecidableEq σ] in
lemma polyL1Norm_C (a : MvPolynomial σ ℤ) :
    polyL1Norm (Polynomial.C a : Polynomial (MvPolynomial σ ℤ)) = l1Norm a := by
  classical
  by_cases ha : a = 0
  · simp [polyL1Norm, ha]
  · unfold polyL1Norm
    rw [Polynomial.support_C ha]
    simp

omit [DecidableEq σ] in
lemma polyL1Norm_X_pow (n : ℕ) :
    polyL1Norm ((Polynomial.X : Polynomial (MvPolynomial σ ℤ)) ^ n) = 1 := by
  classical
  unfold polyL1Norm
  rw [Polynomial.support_X_pow]
  simp [l1Norm_one]

omit [DecidableEq σ] in
lemma polyL1Norm_X :
    polyL1Norm (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) = 1 := by
  simpa using polyL1Norm_X_pow (σ := σ) 1

lemma polyL1Norm_add_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  classical
  unfold polyL1Norm
  calc
    (∑ k ∈ (p + q).support, l1Norm ((p + q).coeff k))
        = ∑ k ∈ (p + q).support, l1Norm (p.coeff k + q.coeff k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Polynomial.coeff_add]
    _ ≤ ∑ k ∈ (p + q).support,
          (l1Norm (p.coeff k) + l1Norm (q.coeff k)) := by
          apply Finset.sum_le_sum
          intro k _
          exact l1Norm_add_le _ _
    _ = (∑ k ∈ (p + q).support, l1Norm (p.coeff k)) +
          (∑ k ∈ (p + q).support, l1Norm (q.coeff k)) := by
          rw [Finset.sum_add_distrib]
    _ ≤ polyL1Norm p + polyL1Norm q := by
          apply Nat.add_le_add
          · exact sum_l1Norm_coeff_le_polyL1Norm p _
          · exact sum_l1Norm_coeff_le_polyL1Norm q _

lemma polyL1Norm_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (polyL1Norm_add_le (f a) (∑ i ∈ s, f i)).trans
        (Nat.add_le_add_left ih _)

lemma polyL1Norm_C_mul_le (a : MvPolynomial σ ℤ)
    (q : Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm (Polynomial.C a * q) ≤ l1Norm a * polyL1Norm q := by
  classical
  unfold polyL1Norm
  calc
    (∑ k ∈ (Polynomial.C a * q).support,
        l1Norm ((Polynomial.C a * q).coeff k))
        = ∑ k ∈ (Polynomial.C a * q).support,
            l1Norm (a * q.coeff k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Polynomial.coeff_C_mul]
    _ ≤ ∑ k ∈ (Polynomial.C a * q).support,
          l1Norm a * l1Norm (q.coeff k) := by
          apply Finset.sum_le_sum
          intro k _
          exact l1Norm_mul_le _ _
    _ = l1Norm a * ∑ k ∈ (Polynomial.C a * q).support,
          l1Norm (q.coeff k) := by
          rw [Finset.mul_sum]
    _ ≤ l1Norm a * polyL1Norm q := by
          exact Nat.mul_le_mul_left _ (sum_l1Norm_coeff_le_polyL1Norm q _)

omit [DecidableEq σ] in
lemma support_X_mul (q : Polynomial (MvPolynomial σ ℤ)) :
    (Polynomial.X * q).support = q.support.image (fun k => k + 1) := by
  classical
  ext k
  cases k with
  | zero => simp
  | succ j =>
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_X_mul,
        Finset.mem_image]
      constructor
      · intro h
        exact ⟨j, h, rfl⟩
      · rintro ⟨i, hi, hji⟩
        injection hji with hji
        simpa [hji] using hi

omit [DecidableEq σ] in
lemma polyL1Norm_X_mul_le (q : Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm (Polynomial.X * q) ≤ polyL1Norm q := by
  classical
  unfold polyL1Norm
  rw [support_X_mul]
  rw [Finset.sum_image]
  · apply Finset.sum_le_sum
    intro k _
    rw [Polynomial.coeff_X_mul]
  · intro x _ y _ h
    exact Nat.succ.inj h

omit [DecidableEq σ] in
lemma polyL1Norm_X_pow_mul_le (n : ℕ)
    (q : Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm ((Polynomial.X : Polynomial (MvPolynomial σ ℤ)) ^ n * q)
      ≤ polyL1Norm q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact (ih (Polynomial.X * q)).trans (polyL1Norm_X_mul_le q)

lemma polyL1Norm_mul_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  classical
  conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq p, Polynomial.sum, Finset.sum_mul]
  calc
    polyL1Norm (∑ n ∈ p.support,
        Polynomial.C (p.coeff n) * Polynomial.X ^ n * q)
        ≤ ∑ n ∈ p.support,
            polyL1Norm (Polynomial.C (p.coeff n) * Polynomial.X ^ n * q) :=
          polyL1Norm_sum_le _ _
    _ ≤ ∑ n ∈ p.support,
          l1Norm (p.coeff n) * polyL1Norm q := by
          apply Finset.sum_le_sum
          intro n _
          calc
            polyL1Norm (Polynomial.C (p.coeff n) * Polynomial.X ^ n * q)
                = polyL1Norm (Polynomial.C (p.coeff n) *
                    (Polynomial.X ^ n * q)) := by rw [mul_assoc]
            _ ≤ l1Norm (p.coeff n) *
                  polyL1Norm (Polynomial.X ^ n * q) :=
                  polyL1Norm_C_mul_le _ _
            _ ≤ l1Norm (p.coeff n) * polyL1Norm q :=
                  Nat.mul_le_mul_left _ (polyL1Norm_X_pow_mul_le n q)
    _ = (∑ n ∈ p.support, l1Norm (p.coeff n)) *
          polyL1Norm q := by rw [Finset.sum_mul]
    _ = polyL1Norm p * polyL1Norm q := rfl

omit [DecidableEq σ] in
lemma polyL1Norm_one : polyL1Norm (1 : Polynomial (MvPolynomial σ ℤ)) = 1 := by
  simpa [l1Norm_one] using polyL1Norm_C (σ := σ) (1 : MvPolynomial σ ℤ)

lemma polyL1Norm_prod_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (polyL1Norm_mul_le (f a) (∏ i ∈ s, f i)).trans
        (Nat.mul_le_mul_left _ ih)

lemma polyL1Norm_pow_le (p : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) :
    polyL1Norm (p ^ n) ≤ (polyL1Norm p) ^ n := by
  induction n with
  | zero => simp [polyL1Norm_one]
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (polyL1Norm_mul_le _ _).trans
        (Nat.mul_le_mul ih (le_refl _))

omit [DecidableEq σ] in
lemma polyL1Norm_eval₂Hom_le
    (g : σ → Polynomial (MvPolynomial τ ℤ))
    (hg : ∀ i, polyL1Norm (g i) ≤ 1)
    (p : MvPolynomial σ ℤ) :
    polyL1Norm (MvPolynomial.eval₂Hom
      ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial τ ℤ)) g p)
      ≤ l1Norm p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  calc
    polyL1Norm (∑ v ∈ p.support,
        MvPolynomial.eval₂Hom
          ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial τ ℤ)) g
          (MvPolynomial.monomial v (p.coeff v)))
        ≤ ∑ v ∈ p.support,
            polyL1Norm (MvPolynomial.eval₂Hom
              ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial τ ℤ))
              g (MvPolynomial.monomial v (p.coeff v))) :=
          polyL1Norm_sum_le _ _
    _ ≤ ∑ v ∈ p.support, (p.coeff v).natAbs := by
          apply Finset.sum_le_sum
          intro v _
          rw [MvPolynomial.eval₂Hom_monomial]
          simp only [RingHom.comp_apply]
          calc
            polyL1Norm (Polynomial.C (MvPolynomial.C (p.coeff v)) *
                v.prod (fun i k => g i ^ k))
                ≤ l1Norm (MvPolynomial.C (p.coeff v)) *
                    polyL1Norm (v.prod (fun i k => g i ^ k)) :=
                  polyL1Norm_C_mul_le _ _
            _ = (p.coeff v).natAbs *
                  polyL1Norm (v.prod (fun i k => g i ^ k)) := by
                  rw [l1Norm_C]
            _ ≤ (p.coeff v).natAbs *
                  ∏ i ∈ v.support, polyL1Norm (g i ^ v i) := by
                  apply Nat.mul_le_mul_left
                  rw [Finsupp.prod]
                  exact polyL1Norm_prod_le _ _
            _ ≤ (p.coeff v).natAbs *
                  ∏ i ∈ v.support, (polyL1Norm (g i)) ^ (v i) := by
                  apply Nat.mul_le_mul_left
                  apply Finset.prod_le_prod
                  intro i _
                  exact polyL1Norm_pow_le _ _
            _ ≤ (p.coeff v).natAbs *
                  ∏ i ∈ v.support, (1 : ℕ) ^ (v i) := by
                  apply Nat.mul_le_mul_left
                  apply Finset.prod_le_prod
                  intro i _
                  exact pow_le_pow_left' (hg i) _
            _ = (p.coeff v).natAbs := by simp
    _ = l1Norm p := rfl


open EllipticCoverage.M1TwoTorsionSemaev
  (S3 S3_l1Norm_le H H_three H_rec)

noncomputable def embedPVar (N : ℕ) (i : Fin (N+1)) :
    Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  if h : (i : ℕ) < N - 2 then
    Polynomial.C (MvPolynomial.X (Fin.castLE (by omega) i))
  else if h2 : (i : ℕ) = N - 2 then
    Polynomial.X
  else if h3 : (i : ℕ) = N - 1 then
    Polynomial.C (MvPolynomial.X ⟨N, by omega⟩)
  else
    Polynomial.C (MvPolynomial.X ⟨N+1, by omega⟩)

noncomputable def embedQVar (N : ℕ) :
    Fin 5 → Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  ![
    Polynomial.C (MvPolynomial.X ⟨N-2, by omega⟩),
    Polynomial.C (MvPolynomial.X ⟨N-1, by omega⟩),
    Polynomial.X,
    Polynomial.C (MvPolynomial.X ⟨N, by omega⟩),
    Polynomial.C (MvPolynomial.X ⟨N+1, by omega⟩)
  ]

noncomputable def embedP (N : ℕ) (p : MvPolynomial (Fin (N+1)) ℤ) :
    Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N+2)) ℤ))
    (embedPVar N) p

noncomputable def embedQ (N : ℕ) :
    Polynomial (MvPolynomial (Fin (N+2)) ℤ) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N+2)) ℤ))
    (embedQVar N) S3

lemma polyL1Norm_embedPVar_le (N : ℕ) (i : Fin (N+1)) :
    polyL1Norm (embedPVar N i) ≤ 1 := by
  unfold embedPVar
  split_ifs with h1 h2 h3
  · simp [polyL1Norm_C, l1Norm_X]
  · simp [polyL1Norm_X]
  · simp [polyL1Norm_C, l1Norm_X]
  · simp [polyL1Norm_C, l1Norm_X]

lemma polyL1Norm_embedQVar_le (N : ℕ) (i : Fin 5) :
    polyL1Norm (embedQVar N i) ≤ 1 := by
  fin_cases i <;> simp [embedQVar, polyL1Norm_C, l1Norm_X, polyL1Norm_X]

lemma coeffL1Sum_embedP_le (N : ℕ) (p : MvPolynomial (Fin (N+1)) ℤ) (m : ℕ) :
    coeffL1Sum (embedP N p) m ≤ l1Norm p := by
  calc
    coeffL1Sum (embedP N p) m ≤ polyL1Norm (embedP N p) :=
      sum_l1Norm_coeff_le_polyL1Norm (embedP N p) (Finset.range (m + 1))
    _ ≤ l1Norm p := polyL1Norm_eval₂Hom_le (embedPVar N) (polyL1Norm_embedPVar_le N) p

lemma coeffL1Sum_embedQ_le (N : ℕ) :
    coeffL1Sum (embedQ N) 2 ≤ l1Norm S3 := by
  calc
    coeffL1Sum (embedQ N) 2 ≤ polyL1Norm (embedQ N) :=
      sum_l1Norm_coeff_le_polyL1Norm (embedQ N) (Finset.range (2 + 1))
    _ ≤ l1Norm S3 := polyL1Norm_eval₂Hom_le (embedQVar N) (polyL1Norm_embedQVar_le N) S3

noncomputable def Sn : (n : ℕ) → MvPolynomial (Fin (n+2)) ℤ
| 0 => 0
| 1 => 0
| 2 => 0
| 3 => S3
| n+4 =>
    Polynomial.resultant (embedP (n+4) (Sn (n+3))) (embedQ (n+4))
      (2 ^ ((n+4)-3)) 2
termination_by n => n
decreasing_by omega

theorem l1Norm_Sn_le : ∀ n, 3 ≤ n → l1Norm (Sn n) ≤ H n
| 0, h => by omega
| 1, h => by omega
| 2, h => by omega
| 3, _ => by simpa [Sn, H_three] using S3_l1Norm_le
| n+4, _ => by
    have ih := l1Norm_Sn_le (n+3) (by omega)
    have hres := l1Norm_resultant_le
      (embedP (n+4) (Sn (n+3))) (embedQ (n+4)) (2 ^ ((n+4)-3)) 2
    have hP : coeffL1Sum (embedP (n+4) (Sn (n+3))) (2 ^ ((n+4)-3))
        ≤ l1Norm (Sn (n+3)) :=
      coeffL1Sum_embedP_le (n+4) (Sn (n+3)) (2 ^ ((n+4)-3))
    have hQ : coeffL1Sum (embedQ (n+4)) 2 ≤ 28 :=
      (coeffL1Sum_embedQ_le (n+4)).trans S3_l1Norm_le
    calc
      l1Norm (Sn (n+4))
          = l1Norm (Polynomial.resultant
              (embedP (n+4) (Sn (n+3))) (embedQ (n+4))
              (2 ^ ((n+4)-3)) 2) := by simp only [Sn]
      _ ≤ (coeffL1Sum (embedP (n+4) (Sn (n+3))) (2 ^ ((n+4)-3)))^2 *
            (coeffL1Sum (embedQ (n+4)) 2)^(2 ^ ((n+4)-3)) := hres
      _ ≤ (l1Norm (Sn (n+3)))^2 * 28^(2 ^ ((n+4)-3)) := by
            apply Nat.mul_le_mul
            · exact pow_le_pow_left' hP 2
            · exact pow_le_pow_left' hQ _
      _ ≤ (H (n+3))^2 * 28^(2 ^ ((n+4)-3)) := by
            apply Nat.mul_le_mul
            · exact pow_le_pow_left' ih 2
            · exact le_refl _
      _ = H (n+4) := by
            have hrec := H_rec (n+4) (by omega)
            rw [show (n+4)-1 = n+3 by omega,
                show (n+4)-3 = n+1 by omega] at hrec
            rw [show (n+4)-3 = n+1 by omega]
            rw [hrec]

end EllipticCoverage.M1SemaevSn
