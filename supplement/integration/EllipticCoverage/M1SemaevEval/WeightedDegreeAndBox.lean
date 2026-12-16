-- SPDX-License-Identifier: Apache-2.0
import EllipticCoverage.M1SemaevSn.SemaevRecursive
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted degree of the recursive Semaev polynomials and box evaluation bounds

We define the Semaev weight `wt(x_i) = 1`, `wt(a) = 2`, `wt(b) = 3`, a
ℕ-valued weighted total degree on multivariate polynomials, prove a general
weighted-degree bound for resultants, deduce that `Sn n` has weighted degree
`W n`, and finally bound `|eval (Sn n) v|` on a box.
-/

namespace EllipticCoverage.M1SemaevEval

open MvPolynomial
open EllipticCoverage.M1TwoTorsionSemaev
open EllipticCoverage.M1SemaevSn
open scoped BigOperators

variable {σ : Type*}

/-- The Semaev weight `wt(x_i) = 1` for `i < n`, `wt(a) = 2`, `wt(b) = 3`. -/
def semaevWeight (n : ℕ) : Fin (n + 2) → ℕ :=
  fun i => if (i : ℕ) < n then 1 else if (i : ℕ) = n then 2 else 3

@[simp] lemma semaevWeight_of_lt {n : ℕ} (i : Fin (n + 2)) (h : (i : ℕ) < n) :
    semaevWeight n i = 1 := by
  simp [semaevWeight, h]

@[simp] lemma semaevWeight_of_eq {n : ℕ} (i : Fin (n + 2)) (h : (i : ℕ) = n) :
    semaevWeight n i = 2 := by
  simp [semaevWeight, h]

lemma semaevWeight_of_gt {n : ℕ} (i : Fin (n + 2)) (h1 : ¬ (i : ℕ) < n) (h2 : (i : ℕ) ≠ n) :
    semaevWeight n i = 3 := by
  simp [semaevWeight, h1, h2]

/-- The weighted total degree of a multivariate polynomial with respect to a
natural-valued weight, taking values in `ℕ`.  The zero polynomial has degree `0`. -/
noncomputable def wdeg (w : σ → ℕ) (p : MvPolynomial σ ℤ) : ℕ :=
  p.support.sup (fun s => Finsupp.weight w s)

@[simp] lemma wdeg_zero (w : σ → ℕ) : wdeg w (0 : MvPolynomial σ ℤ) = 0 := by
  simp [wdeg]

lemma wdeg_C (w : σ → ℕ) (c : ℤ) : wdeg w (C c : MvPolynomial σ ℤ) = 0 := by
  classical
  rw [wdeg, MvPolynomial.support_C]
  split_ifs with hc
  · simp
  · rw [Finset.sup_singleton]
    exact map_zero _

lemma wdeg_one (w : σ → ℕ) : wdeg w (1 : MvPolynomial σ ℤ) = 0 := by
  rw [show (1 : MvPolynomial σ ℤ) = C 1 by simp]
  exact wdeg_C w 1

lemma wdeg_intCast (w : σ → ℕ) (z : ℤ) :
    wdeg w (z : MvPolynomial σ ℤ) = 0 := by
  rw [show (z : MvPolynomial σ ℤ) = C z from
    (map_intCast (C : ℤ →+* MvPolynomial σ ℤ) z).symm]
  exact wdeg_C w z

lemma wdeg_X (w : σ → ℕ) (i : σ) : wdeg w (X i : MvPolynomial σ ℤ) = w i := by
  classical
  unfold wdeg
  rw [MvPolynomial.support_X]
  simp [Finsupp.weight_single]

lemma wdeg_monomial_le (w : σ → ℕ) (s : σ →₀ ℕ) (r : ℤ) :
    wdeg w ((monomial s) r : MvPolynomial σ ℤ) ≤ Finsupp.weight w s := by
  classical
  rw [wdeg, MvPolynomial.support_monomial]
  split_ifs with hr
  · simp
  · rw [Finset.sup_singleton]

lemma wdeg_neg (w : σ → ℕ) (p : MvPolynomial σ ℤ) : wdeg w (-p) = wdeg w p := by
  unfold wdeg
  rw [MvPolynomial.support_neg]

variable [DecidableEq σ]

lemma wdeg_add_le (w : σ → ℕ) (p q : MvPolynomial σ ℤ) :
    wdeg w (p + q) ≤ max (wdeg w p) (wdeg w q) := by
  classical
  unfold wdeg
  rw [Finset.sup_le_iff]
  intro s hs
  rcases Finset.mem_union.mp
    (MvPolynomial.support_add (p := p) (q := q) hs) with h | h
  · exact le_trans (Finset.le_sup h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup h) (le_max_right _ _)

lemma wdeg_sub_le (w : σ → ℕ) (p q : MvPolynomial σ ℤ) :
    wdeg w (p - q) ≤ max (wdeg w p) (wdeg w q) := by
  rw [sub_eq_add_neg]
  refine (wdeg_add_le w p (-q)).trans ?_
  rw [wdeg_neg]

lemma wdeg_mul_le (w : σ → ℕ) (p q : MvPolynomial σ ℤ) :
    wdeg w (p * q) ≤ wdeg w p + wdeg w q := by
  classical
  unfold wdeg
  rw [Finset.sup_le_iff]
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hu)
  rw [map_add]
  exact add_le_add (Finset.le_sup ha) (Finset.le_sup hb)

lemma wdeg_sum_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) :
    wdeg w (∑ i ∈ s, f i) ≤ s.sup (fun i => wdeg w (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      refine (wdeg_add_le w (f a) (∑ i ∈ s, f i)).trans ?_
      exact max_le_max le_rfl ih

lemma wdeg_pow_le (w : σ → ℕ) (p : MvPolynomial σ ℤ) (k : ℕ) :
    wdeg w (p ^ k) ≤ k * wdeg w p := by
  induction k with
  | zero => simp [wdeg_one]
  | succ k ih =>
      rw [pow_succ]
      calc wdeg w (p ^ k * p) ≤ wdeg w (p ^ k) + wdeg w p := wdeg_mul_le w _ _
        _ ≤ k * wdeg w p + wdeg w p := Nat.add_le_add_right ih _
        _ = (k + 1) * wdeg w p := (Nat.succ_mul k (wdeg w p)).symm

lemma wdeg_prod_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) :
    wdeg w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, wdeg w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact (wdeg_one w).le
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (wdeg_mul_le w (f a) (∏ i ∈ s, f i)).trans
        (add_le_add le_rfl ih)

/-! ### Column bounds for the Sylvester matrix -/

omit [DecidableEq σ] in
lemma wdeg_sylvester_left_le (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) (Wg : ℕ)
    (hg : ∀ k, g.coeff k ≠ 0 → wdeg w (g.coeff k) + k ≤ Wg)
    (j : Fin m) (i : Fin (m + n))
    (hne : Polynomial.sylvester f g m n i (Fin.castAdd n j) ≠ 0) :
    wdeg w (Polynomial.sylvester f g m n i (Fin.castAdd n j))
      ≤ Wg - ((i : ℕ) - (j : ℕ)) := by
  classical
  rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
  split_ifs at hne ⊢ with hmem
  · have := hg ((i : ℕ) - (j : ℕ)) hne
    omega
  · simp

omit [DecidableEq σ] in
lemma wdeg_sylvester_right_le (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) (Wf : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → wdeg w (f.coeff k) + k ≤ Wf)
    (j : Fin n) (i : Fin (m + n))
    (hne : Polynomial.sylvester f g m n i (Fin.natAdd m j) ≠ 0) :
    wdeg w (Polynomial.sylvester f g m n i (Fin.natAdd m j))
      ≤ Wf - ((i : ℕ) - (j : ℕ)) := by
  classical
  rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
  split_ifs at hne ⊢ with hmem
  · have := hf ((i : ℕ) - (j : ℕ)) hne
    omega
  · simp

lemma arith_budget {m n Wf Wg A B : ℕ} (hAm : A ≤ m * Wg) (hBn : B ≤ n * Wf)
    (hAB : A + B = m * n) :
    (m * Wg - A) + (n * Wf - B) = m * Wg + n * Wf - m * n := by
  omega

lemma diff_sum_eq {m n : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (hL : ∀ c : Fin m, (c : ℕ) ≤ (σ (Fin.castAdd n c) : ℕ))
    (hR : ∀ c : Fin n, (c : ℕ) ≤ (σ (Fin.natAdd m c) : ℕ)) :
    (∑ c : Fin m, ((σ (Fin.castAdd n c) : ℕ) - (c : ℕ)))
      + (∑ c : Fin n, ((σ (Fin.natAdd m c) : ℕ) - (c : ℕ))) = m * n := by
  classical
  rw [Finset.sum_tsub_distrib _ (fun c _ => hL c),
      Finset.sum_tsub_distrib _ (fun c _ => hR c)]
  have hperm : (∑ c : Fin m, (σ (Fin.castAdd n c) : ℕ))
      + (∑ c : Fin n, (σ (Fin.natAdd m c) : ℕ)) = ∑ c : Fin (m + n), (c : ℕ) := by
    rw [← Equiv.sum_comp σ (fun c : Fin (m+n) => (c : ℕ)), Fin.sum_univ_add]
  have hid : (∑ c : Fin (m + n), (c : ℕ))
      = (∑ c : Fin m, (c : ℕ)) + (m * n + ∑ c : Fin n, (c : ℕ)) := by
    have h1 : (∑ c : Fin m, ((Fin.castAdd n c : Fin (m+n)) : ℕ)) = ∑ c : Fin m, (c : ℕ) := by
      simp
    have hc : (∑ _c : Fin n, m) = m * n := by
      simp [Finset.sum_const, Nat.mul_comm]
    have h2 : (∑ c : Fin n, ((Fin.natAdd m c : Fin (m+n)) : ℕ))
        = m * n + ∑ c : Fin n, (c : ℕ) := by
      have : (∑ c : Fin n, ((Fin.natAdd m c : Fin (m+n)) : ℕ))
          = ∑ c : Fin n, (m + (c : ℕ)) := by simp
      rw [this, Finset.sum_add_distrib, hc]
    rw [Fin.sum_univ_add, h1, h2]
  have hA : (∑ c : Fin m, (c : ℕ)) ≤ (∑ c : Fin m, (σ (Fin.castAdd n c) : ℕ)) := by
    exact Finset.sum_le_sum (fun c _ => hL c)
  have hB : (∑ c : Fin n, (c : ℕ)) ≤ (∑ c : Fin n, (σ (Fin.natAdd m c) : ℕ)) := by
    exact Finset.sum_le_sum (fun c _ => hR c)
  omega

lemma sum_budget_eq {m n Wf Wg : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (hL : ∀ c : Fin m, (c : ℕ) ≤ (σ (Fin.castAdd n c) : ℕ))
    (hR : ∀ c : Fin n, (c : ℕ) ≤ (σ (Fin.natAdd m c) : ℕ))
    (hWgc : ∀ c : Fin m, (σ (Fin.castAdd n c) : ℕ) - (c : ℕ) ≤ Wg)
    (hWfc : ∀ c : Fin n, (σ (Fin.natAdd m c) : ℕ) - (c : ℕ) ≤ Wf) :
    (∑ c : Fin m, (Wg - ((σ (Fin.castAdd n c) : ℕ) - (c : ℕ))))
      + (∑ c : Fin n, (Wf - ((σ (Fin.natAdd m c) : ℕ) - (c : ℕ))))
      = m * Wg + n * Wf - m * n := by
  classical
  have hLsum : (∑ c : Fin m, ((σ (Fin.castAdd n c) : ℕ) - (c : ℕ)))
      = (∑ c : Fin m, (σ (Fin.castAdd n c) : ℕ)) - (∑ c : Fin m, (c : ℕ)) := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hL c)]
  have hRsum : (∑ c : Fin n, ((σ (Fin.natAdd m c) : ℕ) - (c : ℕ)))
      = (∑ c : Fin n, (σ (Fin.natAdd m c) : ℕ)) - (∑ c : Fin n, (c : ℕ)) := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hR c)]
  have hWgsum : (∑ c : Fin m, (Wg - ((σ (Fin.castAdd n c) : ℕ) - (c : ℕ))))
      = m * Wg - (∑ c : Fin m, ((σ (Fin.castAdd n c) : ℕ) - (c : ℕ))) := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hWgc c)]
    simp
  have hWfsum : (∑ c : Fin n, (Wf - ((σ (Fin.natAdd m c) : ℕ) - (c : ℕ))))
      = n * Wf - (∑ c : Fin n, ((σ (Fin.natAdd m c) : ℕ) - (c : ℕ))) := by
    rw [Finset.sum_tsub_distrib _ (fun c _ => hWfc c)]
    simp
  rw [hWgsum, hWfsum]
  have hAm : (∑ c : Fin m, ((σ (Fin.castAdd n c) : ℕ) - (c : ℕ))) ≤ m * Wg := by
    calc _ ≤ ∑ _c : Fin m, Wg := Finset.sum_le_sum (fun c _ => hWgc c)
      _ = m * Wg := by simp
  have hBn : (∑ c : Fin n, ((σ (Fin.natAdd m c) : ℕ) - (c : ℕ))) ≤ n * Wf := by
    calc _ ≤ ∑ _c : Fin n, Wf := Finset.sum_le_sum (fun c _ => hWfc c)
      _ = n * Wf := by simp
  have hAB := diff_sum_eq σ hL hR
  exact arith_budget hAm hBn hAB

/-- For a fixed permutation `τ`, if none of the selected Sylvester entries vanish,
the weighted degree of the corresponding product is bounded by
`m * Wg + n * Wf - m * n`. -/
lemma wdeg_sylvester_prod_le (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n Wf Wg : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → wdeg w (f.coeff k) + k ≤ Wf)
    (hg : ∀ k, g.coeff k ≠ 0 → wdeg w (g.coeff k) + k ≤ Wg)
    (τ : Equiv.Perm (Fin (m + n)))
    (hne : ∀ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c ≠ 0) :
    wdeg w (∏ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c)
      ≤ m * Wg + n * Wf - m * n := by
  classical
  have hL : ∀ c : Fin m, (c : ℕ) ≤ (τ (Fin.castAdd n c) : ℕ) := by
    intro c
    have h := hne (Fin.castAdd n c)
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at h
    split_ifs at h with hmem
    · have := hmem
      simp only [Set.mem_Icc] at this
      exact this.1
    · exact absurd rfl h
  have hR : ∀ c : Fin n, (c : ℕ) ≤ (τ (Fin.natAdd m c) : ℕ) := by
    intro c
    have h := hne (Fin.natAdd m c)
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at h
    split_ifs at h with hmem
    · have := hmem
      simp only [Set.mem_Icc] at this
      exact this.1
    · exact absurd rfl h
  have hWgc : ∀ c : Fin m, (τ (Fin.castAdd n c) : ℕ) - (c : ℕ) ≤ Wg := by
    intro c
    have h := hne (Fin.castAdd n c)
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at h
    split_ifs at h with hmem
    · have := hg ((τ (Fin.castAdd n c) : ℕ) - (c : ℕ)) h
      omega
    · exact absurd rfl h
  have hWfc : ∀ c : Fin n, (τ (Fin.natAdd m c) : ℕ) - (c : ℕ) ≤ Wf := by
    intro c
    have h := hne (Fin.natAdd m c)
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at h
    split_ifs at h with hmem
    · have := hf ((τ (Fin.natAdd m c) : ℕ) - (c : ℕ)) h
      omega
    · exact absurd rfl h
  rw [Fin.prod_univ_add]
  have hleft : wdeg w (∏ c : Fin m,
      Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c))
      ≤ ∑ c : Fin m, (Wg - ((τ (Fin.castAdd n c) : ℕ) - (c : ℕ))) := by
    calc wdeg w (∏ c : Fin m,
            Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c))
        ≤ ∑ c : Fin m,
            wdeg w (Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c)) :=
          wdeg_prod_le w Finset.univ _
      _ ≤ ∑ c : Fin m, (Wg - ((τ (Fin.castAdd n c) : ℕ) - (c : ℕ))) :=
          Finset.sum_le_sum (fun c _ =>
            wdeg_sylvester_left_le w f g m n Wg hg c (τ (Fin.castAdd n c)) (hne _))
  have hright : wdeg w (∏ c : Fin n,
      Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c))
      ≤ ∑ c : Fin n, (Wf - ((τ (Fin.natAdd m c) : ℕ) - (c : ℕ))) := by
    calc wdeg w (∏ c : Fin n,
            Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c))
        ≤ ∑ c : Fin n,
            wdeg w (Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c)) :=
          wdeg_prod_le w Finset.univ _
      _ ≤ ∑ c : Fin n, (Wf - ((τ (Fin.natAdd m c) : ℕ) - (c : ℕ))) :=
          Finset.sum_le_sum (fun c _ =>
            wdeg_sylvester_right_le w f g m n Wf hf c (τ (Fin.natAdd m c)) (hne _))
  calc wdeg w ((∏ c : Fin m,
          Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c)) *
        (∏ c : Fin n,
          Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c)))
      ≤ wdeg w (∏ c : Fin m,
            Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c))
          + wdeg w (∏ c : Fin n,
            Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c)) :=
        wdeg_mul_le w _ _
    _ ≤ (∑ c : Fin m, (Wg - ((τ (Fin.castAdd n c) : ℕ) - (c : ℕ))))
          + (∑ c : Fin n, (Wf - ((τ (Fin.natAdd m c) : ℕ) - (c : ℕ)))) :=
        add_le_add hleft hright
    _ = m * Wg + n * Wf - m * n := sum_budget_eq τ hL hR hWgc hWfc

/-- **Weighted-degree bound for resultants.**  If every nonzero coefficient `k`
of `f` (resp. `g`) satisfies `wdeg (f.coeff k) + k ≤ Wf` (resp. `Wg`), then the
weighted degree of `resultant f g m n` is at most `m * Wg + n * Wf - m * n`. -/
theorem wdeg_resultant_le (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n Wf Wg : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → wdeg w (f.coeff k) + k ≤ Wf)
    (hg : ∀ k, g.coeff k ≠ 0 → wdeg w (g.coeff k) + k ≤ Wg) :
    wdeg w (Polynomial.resultant f g m n) ≤ m * Wg + n * Wf - m * n := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply']
  refine (wdeg_sum_le w (Finset.univ : Finset (Equiv.Perm (Fin (m + n))))
    (fun τ => (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ ℤ) *
      ∏ i, Polynomial.sylvester f g m n (τ i) i)).trans ?_
  rw [Finset.sup_le_iff]
  intro τ _
  refine (wdeg_mul_le w _ _).trans ?_
  rw [wdeg_intCast, zero_add]
  by_cases hall : ∀ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c ≠ 0
  · exact wdeg_sylvester_prod_le w f g m n Wf Wg hf hg τ hall
  · push Not at hall
    obtain ⟨c, hc⟩ := hall
    have hprod : (∏ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c) = 0 := by
      simpa using (Finset.prod_eq_zero_iff (s := Finset.univ)
        (f := fun i : Fin (m + n) => Polynomial.sylvester f g m n (τ i) i)).mpr
        ⟨c, Finset.mem_univ c, hc⟩
    rw [hprod, wdeg_zero]
    exact Nat.zero_le _

/-- The base weighted-degree bound: `wdeg (S_3) ≤ 4` under the Semaev weight. -/
theorem s3_wdeg_le : wdeg (semaevWeight 3) S3 ≤ 4 := by
  have h2 : wdeg (semaevWeight 3) (2 : MvPolynomial (Fin 5) ℤ) = 0 := by
    simpa using wdeg_C (semaevWeight 3) (2 : ℤ)
  have h4 : wdeg (semaevWeight 3) (4 : MvPolynomial (Fin 5) ℤ) = 0 := by
    simpa using wdeg_C (semaevWeight 3) (4 : ℤ)
  have hX0 : wdeg (semaevWeight 3) (X (0 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 1 := by
    rw [wdeg_X]; decide
  have hX1 : wdeg (semaevWeight 3) (X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 1 := by
    rw [wdeg_X]; decide
  have hX2 : wdeg (semaevWeight 3) (X (2 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 1 := by
    rw [wdeg_X]; decide
  have hX3 : wdeg (semaevWeight 3) (X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 2 := by
    rw [wdeg_X]; decide
  have hX4 : wdeg (semaevWeight 3) (X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 3 := by
    rw [wdeg_X]; decide
  rw [S3, X0, X1, X2, X3, X4]
  have t1 : wdeg (semaevWeight 3)
      (((X (0 : Fin 5) - X (1 : Fin 5))^2) * (X (2 : Fin 5))^2 : MvPolynomial (Fin 5) ℤ) ≤ 4 := by
    refine (wdeg_mul_le _ _ _).trans ?_
    have hsub : wdeg (semaevWeight 3) ((X (0 : Fin 5) - X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
      refine (wdeg_sub_le _ _ _).trans ?_
      simp [hX0, hX1]
    have hsq1 : wdeg (semaevWeight 3) (((X (0 : Fin 5) - X (1 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
      calc wdeg (semaevWeight 3) (((X (0 : Fin 5) - X (1 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ)
          ≤ 2 * wdeg (semaevWeight 3) ((X (0 : Fin 5) - X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) := wdeg_pow_le _ _ 2
        _ ≤ 2 * 1 := Nat.mul_le_mul_left _ hsub
        _ = 2 := by norm_num
    have hsq2 : wdeg (semaevWeight 3) ((X (2 : Fin 5))^2 : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
      calc wdeg (semaevWeight 3) ((X (2 : Fin 5))^2 : MvPolynomial (Fin 5) ℤ)
          ≤ 2 * wdeg (semaevWeight 3) (X (2 : Fin 5) : MvPolynomial (Fin 5) ℤ) := wdeg_pow_le _ _ 2
        _ = 2 * 1 := by rw [hX2]
        _ = 2 := by norm_num
    exact (Nat.add_le_add hsq1 hsq2).trans (by norm_num)
  have t2 : wdeg (semaevWeight 3)
      ((2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5))) * X (2 : Fin 5)
        : MvPolynomial (Fin 5) ℤ) ≤ 4 := by
    refine (wdeg_mul_le _ _ _).trans ?_
    have hsum0 : wdeg (semaevWeight 3) ((X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
      refine (wdeg_add_le _ _ _).trans ?_
      simp [hX0, hX1]
    have hprod01 : wdeg (semaevWeight 3) (X (0 : Fin 5) * X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      simp [hX0, hX1]
    have hsum3 : wdeg (semaevWeight 3) (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
      refine (wdeg_add_le _ _ _).trans ?_
      rw [hX3]; exact max_le hprod01 (le_refl 2)
    have hAB : wdeg (semaevWeight 3)
        ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5))
          : MvPolynomial (Fin 5) ℤ) ≤ 3 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      exact (Nat.add_le_add hsum0 hsum3).trans (by norm_num)
    have hBX : wdeg (semaevWeight 3) (2 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 3 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      rw [h2, zero_add, hX4]
    have hinner : wdeg (semaevWeight 3)
        ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5)
          : MvPolynomial (Fin 5) ℤ) ≤ 3 := by
      refine (wdeg_add_le _ _ _).trans ?_
      exact max_le hAB hBX
    have h2inner : wdeg (semaevWeight 3)
        (2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5))
          : MvPolynomial (Fin 5) ℤ) ≤ 3 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      rw [h2, zero_add]
      exact hinner
    exact (Nat.add_le_add h2inner (le_of_eq hX2)).trans (by norm_num)
  have t3 : wdeg (semaevWeight 3)
      (((X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ) ≤ 4 := by
    have hprod01 : wdeg (semaevWeight 3) (X (0 : Fin 5) * X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      simp [hX0, hX1]
    have hd : wdeg (semaevWeight 3) (X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
      refine (wdeg_sub_le _ _ _).trans ?_
      rw [hX3]; exact max_le hprod01 (le_refl 2)
    calc wdeg (semaevWeight 3) (((X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ)
        ≤ 2 * wdeg (semaevWeight 3) (X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) := wdeg_pow_le _ _ 2
      _ ≤ 2 * 2 := Nat.mul_le_mul_left _ hd
      _ = 4 := by norm_num
  have t4 : wdeg (semaevWeight 3)
      (4 * X (4 : Fin 5) * (X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ 4 := by
    refine (wdeg_mul_le _ _ _).trans ?_
    have h4X4 : wdeg (semaevWeight 3) (4 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 3 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      rw [h4, zero_add, hX4]
    have hsum0 : wdeg (semaevWeight 3) ((X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
      refine (wdeg_add_le _ _ _).trans ?_
      simp [hX0, hX1]
    exact (Nat.add_le_add h4X4 hsum0).trans (by norm_num)
  have hab : wdeg (semaevWeight 3)
      ((((X (0 : Fin 5) - X (1 : Fin 5))^2) * (X (2 : Fin 5))^2
        - 2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5)) * X (2 : Fin 5)
        + (X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ) ≤ 4 := by
    refine (wdeg_add_le _ _ _).trans ?_
    exact max_le ((wdeg_sub_le _ _ _).trans (max_le t1 t2)) t3
  exact (wdeg_sub_le _ _ _).trans (max_le hab t4)


noncomputable def polyWdeg (w : σ → ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  q.support.sup (fun k => wdeg w (q.coeff k) + k)

omit [DecidableEq σ] in
lemma polyWdeg_zero (w : σ → ℕ) :
    polyWdeg w (0 : Polynomial (MvPolynomial σ ℤ)) = 0 := by
  simp [polyWdeg]

omit [DecidableEq σ] in
lemma polyWdeg_le_iff (w : σ → ℕ) (q : Polynomial (MvPolynomial σ ℤ)) (W : ℕ) :
    polyWdeg w q ≤ W ↔ ∀ k, q.coeff k ≠ 0 → wdeg w (q.coeff k) + k ≤ W := by
  rw [polyWdeg, Finset.sup_le_iff]
  exact ⟨fun h k hk => h k (Polynomial.mem_support_iff.mpr hk),
         fun h k hk => h k (Polynomial.mem_support_iff.mp hk)⟩

lemma polyWdeg_C (w : σ → ℕ) (a : MvPolynomial σ ℤ) :
    polyWdeg w (Polynomial.C a) = wdeg w a := by
  classical
  by_cases ha : a = 0
  · subst a
    simp [polyWdeg, wdeg_zero]
  · unfold polyWdeg
    rw [Polynomial.support_C ha, Finset.sup_singleton]
    simp [Polynomial.coeff_C]

lemma polyWdeg_one (w : σ → ℕ) :
    polyWdeg w (1 : Polynomial (MvPolynomial σ ℤ)) = 0 := by
  have h : (1 : Polynomial (MvPolynomial σ ℤ)) = Polynomial.C (1 : MvPolynomial σ ℤ) := by simp
  rw [h, polyWdeg_C, wdeg_one]


omit [DecidableEq σ] in
lemma polyWdeg_X (w : σ → ℕ) :
    polyWdeg w (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) = 1 := by
  classical
  unfold polyWdeg
  rw [Polynomial.support_X, Finset.sup_singleton]
  simp [Polynomial.coeff_X, wdeg_one]

lemma polyWdeg_add_le (w : σ → ℕ) (p q : Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg w (p + q) ≤ max (polyWdeg w p) (polyWdeg w q) := by
  classical
  rw [polyWdeg_le_iff]
  intro k hk
  rw [Polynomial.coeff_add] at hk
  set M := max (polyWdeg w p) (polyWdeg w q) with hM
  have h1 : wdeg w (p.coeff k) + k ≤ M := by
    by_cases hp : p.coeff k = 0
    · rw [hp, wdeg_zero, zero_add]
      have hq : q.coeff k ≠ 0 := by
        intro hq; exact hk (by rw [hp, hq, add_zero])
      exact le_trans
        (le_trans (Nat.le_add_left k (wdeg w (q.coeff k)))
          (Finset.le_sup (f := fun k => wdeg w (q.coeff k) + k)
            (Polynomial.mem_support_iff.mpr hq)))
        (le_max_right _ _)
    · exact le_trans
        (Finset.le_sup (f := fun k => wdeg w (p.coeff k) + k)
          (Polynomial.mem_support_iff.mpr hp))
        (le_max_left _ _)
  have h2 : wdeg w (q.coeff k) + k ≤ M := by
    by_cases hq : q.coeff k = 0
    · rw [hq, wdeg_zero, zero_add]
      have hp : p.coeff k ≠ 0 := by
        intro hp; exact hk (by rw [hp, hq, add_zero])
      exact le_trans
        (le_trans (Nat.le_add_left k (wdeg w (p.coeff k)))
          (Finset.le_sup (f := fun k => wdeg w (p.coeff k) + k)
            (Polynomial.mem_support_iff.mpr hp)))
        (le_max_left _ _)
    · exact le_trans
        (Finset.le_sup (f := fun k => wdeg w (q.coeff k) + k)
          (Polynomial.mem_support_iff.mpr hq))
        (le_max_right _ _)
  calc wdeg w (p.coeff k + q.coeff k) + k
      ≤ max (wdeg w (p.coeff k)) (wdeg w (q.coeff k)) + k :=
        Nat.add_le_add_right (wdeg_add_le w _ _) k
    _ = max (wdeg w (p.coeff k) + k) (wdeg w (q.coeff k) + k) := max_add _ _ _
    _ ≤ M := max_le h1 h2

lemma polyWdeg_sum_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg w (∑ i ∈ s, f i) ≤ s.sup (fun i => polyWdeg w (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWdeg_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      refine (polyWdeg_add_le w (f a) (∑ i ∈ s, f i)).trans ?_
      exact max_le_max le_rfl ih

lemma polyWdeg_mul_le (w : σ → ℕ) (p q : Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg w (p * q) ≤ polyWdeg w p + polyWdeg w q := by
  classical
  rw [polyWdeg_le_iff]
  intro n hn
  rw [Polynomial.coeff_mul] at hn ⊢
  set R := polyWdeg w p + polyWdeg w q with hR
  have hnR : n ≤ R := by
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxmem
    have hp : p.coeff x.1 ≠ 0 := by
      intro hp; exact hxne (by rw [hp, zero_mul])
    have hq : q.coeff x.2 ≠ 0 := by
      intro hq; exact hxne (by rw [hq, mul_zero])
    have hp1 : x.1 ≤ polyWdeg w p :=
      le_trans (Nat.le_add_left x.1 (wdeg w (p.coeff x.1)))
        (Finset.le_sup (f := fun k => wdeg w (p.coeff k) + k)
          (Polynomial.mem_support_iff.mpr hp))
    have hq1 : x.2 ≤ polyWdeg w q :=
      le_trans (Nat.le_add_left x.2 (wdeg w (q.coeff x.2)))
        (Finset.le_sup (f := fun k => wdeg w (q.coeff k) + k)
          (Polynomial.mem_support_iff.mpr hq))
    calc n = x.1 + x.2 := hxmem.symm
      _ ≤ polyWdeg w p + polyWdeg w q := Nat.add_le_add hp1 hq1
      _ = R := hR.symm
  have hsum_le : wdeg w (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff x.1 * q.coeff x.2) ≤ R - n := by
    refine le_trans (wdeg_sum_le w _ _) ?_
    rw [Finset.sup_le_iff]
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Nat.le_sub_iff_add_le hnR]
    by_cases hp : p.coeff x.1 = 0
    · rw [hp, zero_mul, wdeg_zero, zero_add]; exact hnR
    · by_cases hq : q.coeff x.2 = 0
      · rw [hq, mul_zero, wdeg_zero, zero_add]; exact hnR
      · have hp1 : wdeg w (p.coeff x.1) + x.1 ≤ polyWdeg w p :=
          Finset.le_sup (f := fun k => wdeg w (p.coeff k) + k)
            (Polynomial.mem_support_iff.mpr hp)
        have hq1 : wdeg w (q.coeff x.2) + x.2 ≤ polyWdeg w q :=
          Finset.le_sup (f := fun k => wdeg w (q.coeff k) + k)
            (Polynomial.mem_support_iff.mpr hq)
        have hmul : wdeg w (p.coeff x.1 * q.coeff x.2)
            ≤ wdeg w (p.coeff x.1) + wdeg w (q.coeff x.2) := wdeg_mul_le w _ _
        rw [← hx]
        calc wdeg w (p.coeff x.1 * q.coeff x.2) + (x.1 + x.2)
            ≤ (wdeg w (p.coeff x.1) + wdeg w (q.coeff x.2)) + (x.1 + x.2) :=
              Nat.add_le_add_right hmul _
          _ = (wdeg w (p.coeff x.1) + x.1) + (wdeg w (q.coeff x.2) + x.2) := by ring
          _ ≤ polyWdeg w p + polyWdeg w q := Nat.add_le_add hp1 hq1
          _ = R := hR.symm
  have := Nat.add_le_add_right hsum_le n
  rwa [Nat.sub_add_cancel hnR] at this

lemma polyWdeg_pow_le (w : σ → ℕ) (p : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    polyWdeg w (p ^ k) ≤ k * polyWdeg w p := by
  induction k with
  | zero => simp [polyWdeg_one]
  | succ k ih =>
      rw [pow_succ]
      calc polyWdeg w (p ^ k * p) ≤ polyWdeg w (p ^ k) + polyWdeg w p := polyWdeg_mul_le w _ _
        _ ≤ k * polyWdeg w p + polyWdeg w p := Nat.add_le_add_right ih _
        _ = (k + 1) * polyWdeg w p := (Nat.succ_mul k (polyWdeg w p)).symm

lemma polyWdeg_prod_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, polyWdeg w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWdeg_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (polyWdeg_mul_le w _ _).trans (Nat.add_le_add_left ih _)

lemma polyWdeg_eval₂Hom_monomial_le {τ : Type*} (w : σ → ℕ) (ws : τ → ℕ)
    (φ : τ → Polynomial (MvPolynomial σ ℤ))
    (hφ : ∀ i, polyWdeg w (φ i) ≤ ws i) (d : τ →₀ ℕ) (r : ℤ) :
    polyWdeg w (MvPolynomial.eval₂Hom
        ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)) φ
        ((MvPolynomial.monomial d) r)) ≤ Finsupp.weight ws d := by
  rw [MvPolynomial.eval₂Hom_monomial]
  have hconst : polyWdeg w (((Polynomial.C).comp (MvPolynomial.C)) r) = 0 := by
    show polyWdeg w (Polynomial.C (MvPolynomial.C r)) = 0
    rw [polyWdeg_C]
    exact wdeg_C w r
  have hprod : polyWdeg w (d.prod (fun i k => φ i ^ k)) ≤ ∑ i ∈ d.support, d i * ws i := by
    rw [Finsupp.prod]
    refine (polyWdeg_prod_le w d.support (fun i => φ i ^ d i)).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    exact (polyWdeg_pow_le w (φ i) (d i)).trans (Nat.mul_le_mul_left _ (hφ i))
  calc polyWdeg w (((Polynomial.C).comp (MvPolynomial.C)) r * d.prod (fun i k => φ i ^ k))
      ≤ polyWdeg w (((Polynomial.C).comp (MvPolynomial.C)) r)
          + polyWdeg w (d.prod (fun i k => φ i ^ k)) := polyWdeg_mul_le w _ _
    _ ≤ 0 + ∑ i ∈ d.support, d i * ws i := Nat.add_le_add hconst.le hprod
    _ = Finsupp.weight ws d := by
          rw [zero_add, Finsupp.weight_apply, Finsupp.sum]
          simp

lemma polyWdeg_eval₂Hom_le {τ : Type*} [DecidableEq τ] (w : σ → ℕ) (ws : τ → ℕ)
    (φ : τ → Polynomial (MvPolynomial σ ℤ))
    (hφ : ∀ i, polyWdeg w (φ i) ≤ ws i) (p : MvPolynomial τ ℤ) :
    polyWdeg w (MvPolynomial.eval₂Hom
        ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)) φ p) ≤ wdeg ws p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine (polyWdeg_sum_le w p.support
    (fun v => MvPolynomial.eval₂Hom
      ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)) φ
      ((MvPolynomial.monomial v) (p.coeff v)))).trans ?_
  rw [Finset.sup_le_iff]
  intro v hv
  exact (polyWdeg_eval₂Hom_monomial_le w ws φ hφ v (p.coeff v)).trans
    (Finset.le_sup (f := fun v => Finsupp.weight ws v) hv)


def semaevWeightNat (n k : ℕ) : ℕ := if k < n then 1 else if k = n then 2 else 3

lemma polyWdeg_embedPVar_le (n : ℕ) (i : Fin ((n+3)+2)) :
    polyWdeg (semaevWeight (n+4)) (embedPVar (n+4) i) ≤ semaevWeight (n+3) i := by
  unfold embedPVar
  split_ifs with h1 h2 h3
  · rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) ((i:ℕ)) ≤ semaevWeightNat (n+3) ((i:ℕ))
    simp only [semaevWeightNat]
    split_ifs <;> omega
  · rw [polyWdeg_X]
    change 1 ≤ semaevWeightNat (n+3) ((i:ℕ))
    simp only [semaevWeightNat]
    split_ifs <;> omega
  · rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) (n+4) ≤ semaevWeightNat (n+3) ((i:ℕ))
    simp only [semaevWeightNat]
    split_ifs <;> omega
  · rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) (n+4+1) ≤ semaevWeightNat (n+3) ((i:ℕ))
    simp only [semaevWeightNat]
    split_ifs <;> omega

lemma polyWdeg_embedQ_le (n : ℕ) (i : Fin 5) :
    polyWdeg (semaevWeight (n+4)) (embedQVar (n+4) i) ≤ semaevWeight 3 i := by
  fin_cases i
  · simp [embedQVar]
    rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) ((n+4)-2) ≤ semaevWeightNat 3 0
    simp only [semaevWeightNat]
    split_ifs <;> omega
  · simp [embedQVar]
    rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) ((n+4)-1) ≤ semaevWeightNat 3 1
    simp only [semaevWeightNat]
    split_ifs <;> omega
  · simp [embedQVar]
    rw [polyWdeg_X]
  · simp [embedQVar]
    rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) (n+4) ≤ semaevWeightNat 3 3
    simp only [semaevWeightNat]
    split_ifs <;> omega
  · simp [embedQVar]
    rw [polyWdeg_C, wdeg_X]
    change semaevWeightNat (n+4) (n+4+1) ≤ semaevWeightNat 3 4
    simp only [semaevWeightNat]
    split_ifs <;> omega


theorem weightedDeg_Sn_le : ∀ n, 3 ≤ n → wdeg (semaevWeight n) (Sn n) ≤ W n
| 0, h => by omega
| 1, h => by omega
| 2, h => by omega
| 3, _ => by simpa [Sn, W_three] using s3_wdeg_le
| n+4, _ => by
    have hPpoly : polyWdeg (semaevWeight (n+4)) (embedP (n+4) (Sn (n+3))) ≤ W (n+3) := by
      refine (polyWdeg_eval₂Hom_le (semaevWeight (n+4)) (semaevWeight (n+3))
        (embedPVar (n+4)) (polyWdeg_embedPVar_le n) (Sn (n+3))).trans ?_
      exact weightedDeg_Sn_le (n+3) (by omega)
    have hQpoly : polyWdeg (semaevWeight (n+4)) (embedQ (n+4)) ≤ 4 := by
      refine (polyWdeg_eval₂Hom_le (semaevWeight (n+4)) (semaevWeight 3)
        (embedQVar (n+4)) (polyWdeg_embedQ_le n) S3).trans ?_
      exact s3_wdeg_le
    have hf := (polyWdeg_le_iff (semaevWeight (n+4)) (embedP (n+4) (Sn (n+3))) (W (n+3))).mp hPpoly
    have hg := (polyWdeg_le_iff (semaevWeight (n+4)) (embedQ (n+4)) 4).mp hQpoly
    have hres := wdeg_resultant_le (semaevWeight (n+4))
      (embedP (n+4) (Sn (n+3))) (embedQ (n+4)) (2 ^ ((n+4)-3)) 2 (W (n+3)) 4 hf hg
    have hrec := W_rec (n+4) (by omega)
    rw [show (n+4)-1 = n+3 by omega, W_three] at hrec
    calc wdeg (semaevWeight (n+4)) (Sn (n+4))
        = wdeg (semaevWeight (n+4)) (Polynomial.resultant
            (embedP (n+4) (Sn (n+3))) (embedQ (n+4)) (2 ^ ((n+4)-3)) 2) := by
              simp only [Sn]
      _ ≤ (2 ^ ((n+4)-3)) * 4 + 2 * W (n+3) - (2 ^ ((n+4)-3)) * 2 := hres
      _ = W (n+4) := by
            rw [hrec]; omega


theorem Sn_eval_box_bound (n : ℕ) (hn : 3 ≤ n) (X K : ℝ) (hX : 1 ≤ X) (hK : 1 ≤ K)
    (v : Fin (n + 2) → ℝ)
    (hx : ∀ i : Fin (n + 2), (i : ℕ) < n → |v i| ≤ X)
    (ha : |v ⟨n, by omega⟩| ≤ K * X ^ 2)
    (hb : |v ⟨n + 1, by omega⟩| ≤ K * X ^ 3) :
    |MvPolynomial.aeval v (Sn n)| ≤ (H n : ℝ) * (X * Real.sqrt K) ^ (W n) := by
  classical
  have ha' : ∀ i : Fin (n + 2), (i : ℕ) = n → |v i| ≤ K * X ^ 2 := by
    intro i hi
    have hie : i = ⟨n, by omega⟩ := Fin.ext hi
    rw [hie]
    exact ha
  have hb' : ∀ i : Fin (n + 2), (i : ℕ) = n + 1 → |v i| ≤ K * X ^ 3 := by
    intro i hi
    have hie : i = ⟨n + 1, by omega⟩ := Fin.ext hi
    rw [hie]
    exact hb
  set R : ℝ := X * Real.sqrt K with hRdef
  have hK0 : (0:ℝ) ≤ K := le_trans zero_le_one hK
  have hX0 : (0:ℝ) ≤ X := le_trans zero_le_one hX
  have hsqrt1 : (1:ℝ) ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  have hsqrt0 : (0:ℝ) ≤ Real.sqrt K := le_trans zero_le_one hsqrt1
  have hR1 : (1:ℝ) ≤ R := by
    rw [hRdef]
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ X * Real.sqrt K := mul_le_mul hX hsqrt1 (by norm_num) hX0
  have hR0 : (0:ℝ) ≤ R := le_trans zero_le_one hR1
  have hR2 : R ^ 2 = K * X ^ 2 := by
    rw [hRdef, mul_pow, Real.sq_sqrt hK0]; ring
  have hR3 : R ^ 3 = X ^ 3 * (Real.sqrt K) ^ 3 := by
    rw [hRdef, mul_pow]
  have hKX3 : K * X ^ 3 ≤ R ^ 3 := by
    rw [hR3]
    have hX3 : (0:ℝ) ≤ X ^ 3 := by positivity
    have hstep : K ≤ (Real.sqrt K) ^ 3 := by
      have hcube : (Real.sqrt K) ^ 3 = K * Real.sqrt K := by
        rw [pow_succ, Real.sq_sqrt hK0]
      rw [hcube]
      calc K = K * 1 := (mul_one K).symm
        _ ≤ K * Real.sqrt K := mul_le_mul_of_nonneg_left hsqrt1 hK0
    calc K * X ^ 3 = X ^ 3 * K := by ring
      _ ≤ X ^ 3 * (Real.sqrt K) ^ 3 := mul_le_mul_of_nonneg_left hstep hX3
  have hv : ∀ i : Fin (n + 2), |v i| ≤ R ^ (semaevWeight n i) := by
    intro i
    by_cases hi : (i : ℕ) < n
    · rw [semaevWeight_of_lt i hi, pow_one]
      exact (hx i hi).trans (by
        rw [hRdef]
        calc X = X * 1 := (mul_one X).symm
          _ ≤ X * Real.sqrt K := mul_le_mul_of_nonneg_left hsqrt1 hX0)
    · by_cases heq : (i : ℕ) = n
      · rw [semaevWeight_of_eq i heq, hR2]
        exact ha' i heq
      · have hival : (i : ℕ) = n + 1 := by
          have := i.isLt; omega
        rw [semaevWeight_of_gt i (by omega) (by omega)]
        exact (hb' i hival).trans hKX3
  have hmono : ∀ m ∈ (Sn n).support,
      |MvPolynomial.aeval v (MvPolynomial.monomial m ((Sn n).coeff m))|
        ≤ (((Sn n).coeff m).natAbs : ℝ) * R ^ (W n) := by
    intro m hm
    have hmW : Finsupp.weight (semaevWeight n) m ≤ W n :=
      (Finset.le_sup hm).trans (weightedDeg_Sn_le n hn)
    rw [MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype m (fun i k => v i ^ k) (by intro i; simp)]
    rw [abs_mul]
    have hcabs : |algebraMap ℤ ℝ ((Sn n).coeff m)| = (((Sn n).coeff m).natAbs : ℝ) := by
      show |(((Sn n).coeff m : ℤ) : ℝ)| = _
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcabs]
    have hprodabs : |∏ i : Fin (n + 2), v i ^ (m i)| = ∏ i : Fin (n + 2), |v i| ^ (m i) := by
      rw [Finset.abs_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [abs_pow]
    rw [hprodabs]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc ∏ i : Fin (n + 2), |v i| ^ (m i)
        ≤ ∏ i : Fin (n + 2), (R ^ semaevWeight n i) ^ (m i) := by
          apply Finset.prod_le_prod₀
          · intro i _; exact pow_nonneg (abs_nonneg _) _
          · intro i _; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
      _ = ∏ i : Fin (n + 2), R ^ (semaevWeight n i * m i) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [pow_mul]
      _ = R ^ (∑ i : Fin (n + 2), semaevWeight n i * m i) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = R ^ (Finsupp.weight (semaevWeight n) m) := by
          congr 1
          rw [Finsupp.weight_eq_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [mul_comm]
      _ ≤ R ^ (W n) := pow_le_pow_right₀ hR1 hmW
  have hmain : |MvPolynomial.aeval v (Sn n)| ≤ (l1Norm (Sn n) : ℝ) * R ^ (W n) := by
    conv_lhs => rw [MvPolynomial.as_sum (Sn n)]
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ (Sn n).support, |MvPolynomial.aeval v (MvPolynomial.monomial m ((Sn n).coeff m))|
        ≤ ∑ m ∈ (Sn n).support, (((Sn n).coeff m).natAbs : ℝ) * R ^ (W n) := by
          apply Finset.sum_le_sum
          intro m hm
          exact hmono m hm
      _ = (∑ m ∈ (Sn n).support, (((Sn n).coeff m).natAbs : ℝ)) * R ^ (W n) := by
          rw [Finset.sum_mul]
      _ = (l1Norm (Sn n) : ℝ) * R ^ (W n) := by
          congr 1
          rw [l1Norm]
          push_cast
          rfl
  calc |MvPolynomial.aeval v (Sn n)| ≤ (l1Norm (Sn n) : ℝ) * R ^ (W n) := hmain
    _ ≤ (H n : ℝ) * R ^ (W n) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR0 _)
        exact_mod_cast l1Norm_Sn_le n hn
    _ = (H n : ℝ) * (X * Real.sqrt K) ^ (W n) := by rw [hRdef]

end EllipticCoverage.M1SemaevEval
