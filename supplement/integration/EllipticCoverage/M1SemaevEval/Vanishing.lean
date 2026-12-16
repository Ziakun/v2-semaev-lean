-- SPDX-License-Identifier: Apache-2.0
import EllipticCoverage.M1SemaevEval.WeightedDegreeAndBox
import Mathlib.Data.Finset.NatAntidiagonal

namespace EllipticCoverage.M1SemaevEval

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [DecidableEq σ]

-- constant-coefficient weighted resultant bound (copied from probe23)
omit [DecidableEq σ] in
lemma wdeg_sylvester_left_le_const (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) (Wg : ℕ)
    (hg : ∀ k, g.coeff k ≠ 0 → wdeg w (g.coeff k) ≤ Wg)
    (j : Fin m) (i : Fin (m + n))
    (hne : Polynomial.sylvester f g m n i (Fin.castAdd n j) ≠ 0) :
    wdeg w (Polynomial.sylvester f g m n i (Fin.castAdd n j)) ≤ Wg := by
  classical
  rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
  split_ifs at hne ⊢ with hmem
  · exact hg _ hne
  · simp

omit [DecidableEq σ] in
lemma wdeg_sylvester_right_le_const (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n : ℕ) (Wf : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → wdeg w (f.coeff k) ≤ Wf)
    (j : Fin n) (i : Fin (m + n))
    (hne : Polynomial.sylvester f g m n i (Fin.natAdd m j) ≠ 0) :
    wdeg w (Polynomial.sylvester f g m n i (Fin.natAdd m j)) ≤ Wf := by
  classical
  rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
  split_ifs at hne ⊢ with hmem
  · exact hf _ hne
  · simp

omit [DecidableEq σ] in
lemma wdeg_sylvester_prod_le_const (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n Wf Wg : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → wdeg w (f.coeff k) ≤ Wf)
    (hg : ∀ k, g.coeff k ≠ 0 → wdeg w (g.coeff k) ≤ Wg)
    (τ : Equiv.Perm (Fin (m + n)))
    (hne : ∀ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c ≠ 0) :
    wdeg w (∏ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c)
      ≤ m * Wg + n * Wf := by
  classical
  rw [Fin.prod_univ_add]
  have hleft : wdeg w (∏ c : Fin m,
      Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c))
      ≤ ∑ _c : Fin m, Wg := by
    calc wdeg w (∏ c : Fin m,
            Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c))
        ≤ ∑ c : Fin m,
            wdeg w (Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c)) :=
          wdeg_prod_le w Finset.univ _
      _ ≤ ∑ _c : Fin m, Wg :=
          Finset.sum_le_sum (fun c _ =>
            wdeg_sylvester_left_le_const w f g m n Wg hg c (τ (Fin.castAdd n c)) (hne _))
  have hright : wdeg w (∏ c : Fin n,
      Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c))
      ≤ ∑ _c : Fin n, Wf := by
    calc wdeg w (∏ c : Fin n,
            Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c))
        ≤ ∑ c : Fin n,
            wdeg w (Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c)) :=
          wdeg_prod_le w Finset.univ _
      _ ≤ ∑ _c : Fin n, Wf :=
          Finset.sum_le_sum (fun c _ =>
            wdeg_sylvester_right_le_const w f g m n Wf hf c (τ (Fin.natAdd m c)) (hne _))
  calc wdeg w ((∏ c : Fin m,
          Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c)) *
        (∏ c : Fin n,
          Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c)))
      ≤ wdeg w (∏ c : Fin m,
            Polynomial.sylvester f g m n (τ (Fin.castAdd n c)) (Fin.castAdd n c))
          + wdeg w (∏ c : Fin n,
            Polynomial.sylvester f g m n (τ (Fin.natAdd m c)) (Fin.natAdd m c)) :=
        wdeg_mul_le w _ _
    _ ≤ (∑ _c : Fin m, Wg) + (∑ _c : Fin n, Wf) := add_le_add hleft hright
    _ = m * Wg + n * Wf := by simp [Finset.sum_const]

theorem wdeg_resultant_le_const (w : σ → ℕ)
    (f g : Polynomial (MvPolynomial σ ℤ)) (m n Wf Wg : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → wdeg w (f.coeff k) ≤ Wf)
    (hg : ∀ k, g.coeff k ≠ 0 → wdeg w (g.coeff k) ≤ Wg) :
    wdeg w (Polynomial.resultant f g m n) ≤ m * Wg + n * Wf := by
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
  · exact wdeg_sylvester_prod_le_const w f g m n Wf Wg hf hg τ hall
  · push Not at hall
    obtain ⟨c, hc⟩ := hall
    have hprod : (∏ c : Fin (m + n), Polynomial.sylvester f g m n (τ c) c) = 0 := by
      simpa using (Finset.prod_eq_zero_iff (s := Finset.univ)
        (f := fun i : Fin (m + n) => Polynomial.sylvester f g m n (τ i) i)).mpr
        ⟨c, Finset.mem_univ c, hc⟩
    rw [hprod, wdeg_zero]
    exact Nat.zero_le _

-- polyWdeg0: weighted degree of coefficients, ignoring the polynomial degree
noncomputable def polyWdeg0 (w : σ → ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  q.support.sup (fun k => wdeg w (q.coeff k))

omit [DecidableEq σ] in
lemma polyWdeg0_zero (w : σ → ℕ) :
    polyWdeg0 w (0 : Polynomial (MvPolynomial σ ℤ)) = 0 := by
  simp [polyWdeg0]

lemma wdeg_coeff_le_polyWdeg0 (w : σ → ℕ) (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    wdeg w (q.coeff k) ≤ polyWdeg0 w q := by
  by_cases hk : q.coeff k = 0
  · rw [hk, wdeg_zero]
    exact Nat.zero_le _
  · exact Finset.le_sup (f := fun k => wdeg w (q.coeff k))
      (Polynomial.mem_support_iff.mpr hk)

lemma polyWdeg0_coeff_le (w : σ → ℕ) (q : Polynomial (MvPolynomial σ ℤ)) (W : ℕ)
    (h : polyWdeg0 w q ≤ W) : ∀ k, q.coeff k ≠ 0 → wdeg w (q.coeff k) ≤ W := by
  intro k hk
  exact (wdeg_coeff_le_polyWdeg0 w q k).trans h

lemma polyWdeg0_C (w : σ → ℕ) (a : MvPolynomial σ ℤ) :
    polyWdeg0 w (Polynomial.C a) = wdeg w a := by
  classical
  unfold polyWdeg0
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.support_C ha, Finset.sup_singleton]
    simp

lemma polyWdeg0_one (w : σ → ℕ) :
    polyWdeg0 w (1 : Polynomial (MvPolynomial σ ℤ)) = 0 := by
  rw [show (1 : Polynomial (MvPolynomial σ ℤ)) = Polynomial.C 1 by simp]
  rw [polyWdeg0_C, wdeg_one]

omit [DecidableEq σ] in
lemma polyWdeg0_X (w : σ → ℕ) :
    polyWdeg0 w (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) = 0 := by
  unfold polyWdeg0
  rw [Polynomial.support_X, Finset.sup_singleton]
  simp [wdeg_one]

lemma polyWdeg0_add_le (w : σ → ℕ) (p q : Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg0 w (p + q) ≤ max (polyWdeg0 w p) (polyWdeg0 w q) := by
  classical
  unfold polyWdeg0
  refine Finset.sup_le_iff.mpr ?_
  intro k hk
  refine (wdeg_add_le w (p.coeff k) (q.coeff k)).trans ?_
  exact max_le
    (le_trans (wdeg_coeff_le_polyWdeg0 w p k) (le_max_left _ _))
    (le_trans (wdeg_coeff_le_polyWdeg0 w q k) (le_max_right _ _))

lemma polyWdeg0_sum_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg0 w (∑ i ∈ s, f i) ≤ s.sup (fun i => polyWdeg0 w (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWdeg0_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      refine (polyWdeg0_add_le w (f a) (∑ i ∈ s, f i)).trans ?_
      exact max_le_max (le_refl _) ih

lemma polyWdeg0_mul_le (w : σ → ℕ) (p q : Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg0 w (p * q) ≤ polyWdeg0 w p + polyWdeg0 w q := by
  classical
  unfold polyWdeg0
  refine Finset.sup_le_iff.mpr ?_
  intro k hk
  rw [Polynomial.coeff_mul]
  refine (wdeg_sum_le w (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => p.coeff x.1 * q.coeff x.2)).trans ?_
  refine Finset.sup_le ?_
  intro x hx
  exact (wdeg_mul_le w _ _).trans (Nat.add_le_add
    (wdeg_coeff_le_polyWdeg0 w p x.1) (wdeg_coeff_le_polyWdeg0 w q x.2))

lemma polyWdeg0_pow_le (w : σ → ℕ) (p : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    polyWdeg0 w (p ^ k) ≤ k * polyWdeg0 w p := by
  induction k with
  | zero => simp [polyWdeg0_one]
  | succ k ih =>
      rw [pow_succ]
      calc polyWdeg0 w (p ^ k * p) ≤ polyWdeg0 w (p ^ k) + polyWdeg0 w p :=
            polyWdeg0_mul_le w _ _
        _ ≤ k * polyWdeg0 w p + polyWdeg0 w p := Nat.add_le_add_right ih _
        _ = (k + 1) * polyWdeg0 w p := (Nat.succ_mul k (polyWdeg0 w p)).symm

lemma polyWdeg0_prod_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    polyWdeg0 w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, polyWdeg0 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWdeg0_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (polyWdeg0_mul_le w _ _).trans (Nat.add_le_add_left ih _)

lemma polyWdeg0_eval₂Hom_monomial_le {τ : Type*} (w : σ → ℕ) (ws : τ → ℕ)
    (φ : τ → Polynomial (MvPolynomial σ ℤ))
    (hφ : ∀ i, polyWdeg0 w (φ i) ≤ ws i) (d : τ →₀ ℕ) (r : ℤ) :
    polyWdeg0 w (MvPolynomial.eval₂Hom
        ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)) φ
        ((MvPolynomial.monomial d) r)) ≤ Finsupp.weight ws d := by
  classical
  rw [MvPolynomial.eval₂Hom_monomial]
  have hconst : polyWdeg0 w (((Polynomial.C).comp (MvPolynomial.C)) r) = 0 := by
    show polyWdeg0 w (Polynomial.C (MvPolynomial.C r)) = 0
    rw [polyWdeg0_C]
    exact wdeg_C w r
  have hprod : polyWdeg0 w (d.prod (fun i k => φ i ^ k)) ≤ ∑ i ∈ d.support, d i * ws i := by
    rw [Finsupp.prod]
    refine (polyWdeg0_prod_le w d.support (fun i => φ i ^ d i)).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    exact (polyWdeg0_pow_le w (φ i) (d i)).trans (Nat.mul_le_mul_left _ (hφ i))
  calc polyWdeg0 w (((Polynomial.C).comp (MvPolynomial.C)) r * d.prod (fun i k => φ i ^ k))
      ≤ polyWdeg0 w (((Polynomial.C).comp (MvPolynomial.C)) r)
          + polyWdeg0 w (d.prod (fun i k => φ i ^ k)) := polyWdeg0_mul_le w _ _
    _ ≤ 0 + ∑ i ∈ d.support, d i * ws i := Nat.add_le_add hconst.le hprod
    _ = Finsupp.weight ws d := by
          rw [zero_add, Finsupp.weight_apply, Finsupp.sum]
          simp

lemma polyWdeg0_eval₂Hom_le {τ : Type*} [DecidableEq τ] (w : σ → ℕ) (ws : τ → ℕ)
    (φ : τ → Polynomial (MvPolynomial σ ℤ))
    (hφ : ∀ i, polyWdeg0 w (φ i) ≤ ws i) (p : MvPolynomial τ ℤ) :
    polyWdeg0 w (MvPolynomial.eval₂Hom
        ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)) φ p) ≤ wdeg ws p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine (polyWdeg0_sum_le w p.support
    (fun v => MvPolynomial.eval₂Hom
      ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)) φ
      ((MvPolynomial.monomial v) (p.coeff v)))).trans ?_
  rw [Finset.sup_le_iff]
  intro v hv
  exact (polyWdeg0_eval₂Hom_monomial_le w ws φ hφ v (p.coeff v)).trans
    (Finset.le_sup (f := fun v => Finsupp.weight ws v) hv)

end EllipticCoverage.M1SemaevEval

namespace EllipticCoverage.M1SemaevEval

open MvPolynomial
open EllipticCoverage.M1TwoTorsionSemaev
open EllipticCoverage.M1SemaevSn
open scoped BigOperators

lemma s3_wdeg_le_two (w : Fin 5 → ℕ)
    (h0 : w 0 = 0) (h3 : w 3 = 0) (h4 : w 4 = 0)
    (h12 : w 1 + w 2 ≤ 1) :
    wdeg w S3 ≤ 2 := by
  have h2 : wdeg w (2 : MvPolynomial (Fin 5) ℤ) = 0 := by
    simpa using wdeg_C w (2 : ℤ)
  have h4c : wdeg w (4 : MvPolynomial (Fin 5) ℤ) = 0 := by
    simpa using wdeg_C w (4 : ℤ)
  have hX0 : wdeg w (X (0 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 0 := by
    rw [wdeg_X]; exact h0
  have hX1 : wdeg w (X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ) = w 1 := by
    rw [wdeg_X]
  have hX2 : wdeg w (X (2 : Fin 5) : MvPolynomial (Fin 5) ℤ) = w 2 := by
    rw [wdeg_X]
  have hX3 : wdeg w (X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 0 := by
    rw [wdeg_X]; exact h3
  have hX4 : wdeg w (X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 0 := by
    rw [wdeg_X]; exact h4
  unfold S3 X0 X1 X2 X3 X4
  have h1le : w 1 ≤ 1 := by omega
  have h2le : w 2 ≤ 1 := by omega
  have harith1 : ∀ a b : ℕ, a + b ≤ 1 → 2 * a + 2 * b ≤ 2 := by
    intro a b hab; omega
  have harith2 : ∀ a b : ℕ, a + b ≤ 1 → 2 * a + b ≤ 2 := by
    intro a b hab; omega
  have t1 : wdeg w
      (((X (0 : Fin 5) - X (1 : Fin 5))^2) * (X (2 : Fin 5))^2 : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
    refine (wdeg_mul_le _ _ _).trans ?_
    have hsub : wdeg w ((X (0 : Fin 5) - X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_sub_le _ _ _).trans ?_
      rw [hX0, hX1]
      exact max_le (Nat.zero_le _) (le_refl _)
    have hsq1 : wdeg w (((X (0 : Fin 5) - X (1 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ) ≤ 2 * w 1 := by
      calc wdeg w (((X (0 : Fin 5) - X (1 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ)
          ≤ 2 * wdeg w ((X (0 : Fin 5) - X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) := wdeg_pow_le _ _ 2
        _ ≤ 2 * w 1 := Nat.mul_le_mul_left _ hsub
    have hsq2 : wdeg w ((X (2 : Fin 5))^2 : MvPolynomial (Fin 5) ℤ) ≤ 2 * w 2 := by
      calc wdeg w ((X (2 : Fin 5))^2 : MvPolynomial (Fin 5) ℤ)
          ≤ 2 * wdeg w (X (2 : Fin 5) : MvPolynomial (Fin 5) ℤ) := wdeg_pow_le _ _ 2
        _ = 2 * w 2 := by rw [hX2]
    exact (Nat.add_le_add hsq1 hsq2).trans (harith1 (w 1) (w 2) h12)
  have t2 : wdeg w
      ((2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5))) * X (2 : Fin 5)
        : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
    refine (wdeg_mul_le _ _ _).trans ?_
    have hsum0 : wdeg w ((X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_add_le _ _ _).trans ?_
      rw [hX0, hX1]
      exact max_le (Nat.zero_le _) (le_refl _)
    have hprod01 : wdeg w (X (0 : Fin 5) * X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      rw [hX0, hX1, zero_add]
    have hsum3 : wdeg w (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_add_le _ _ _).trans ?_
      rw [hX3]
      exact max_le hprod01 (Nat.zero_le _)
    have hAB : wdeg w
        ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5))
          : MvPolynomial (Fin 5) ℤ) ≤ 2 * w 1 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      exact (Nat.add_le_add hsum0 hsum3).trans (by omega)
    have hBX : wdeg w (2 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 0 := by
      have hle : wdeg w (2 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 0 := by
        refine (wdeg_mul_le _ _ _).trans ?_
        rw [h2, zero_add, hX4]
      exact le_antisymm hle (Nat.zero_le _)
    have hinner : wdeg w
        ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5)
          : MvPolynomial (Fin 5) ℤ) ≤ 2 * w 1 := by
      refine (wdeg_add_le _ _ _).trans ?_
      rw [hBX]
      exact max_le hAB (Nat.zero_le _)
    have h2inner : wdeg w
        (2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5))
          : MvPolynomial (Fin 5) ℤ) ≤ 2 * w 1 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      rw [h2, zero_add]
      exact hinner
    have hmid : wdeg w
        (2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5))
          : MvPolynomial (Fin 5) ℤ) + wdeg w (X (2 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 2 * w 1 + w 2 := by
      exact Nat.add_le_add h2inner (le_of_eq hX2)
    exact hmid.trans (harith2 (w 1) (w 2) h12)
  have t3 : wdeg w
      (((X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
    have hprod01 : wdeg w (X (0 : Fin 5) * X (1 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_mul_le _ _ _).trans ?_
      rw [hX0, hX1, zero_add]
    have hd : wdeg w (X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_sub_le _ _ _).trans ?_
      rw [hX3]
      exact max_le hprod01 (Nat.zero_le _)
    calc wdeg w (((X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ)
        ≤ 2 * wdeg w (X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5) : MvPolynomial (Fin 5) ℤ) := wdeg_pow_le _ _ 2
      _ ≤ 2 * w 1 := Nat.mul_le_mul_left _ hd
      _ ≤ 2 := by omega
  have t4 : wdeg w
      (4 * X (4 : Fin 5) * (X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
    refine (wdeg_mul_le _ _ _).trans ?_
    have h4X4 : wdeg w (4 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) = 0 := by
      have hle : wdeg w (4 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) ≤ 0 := by
        refine (wdeg_mul_le _ _ _).trans ?_
        rw [h4c, zero_add, hX4]
      exact le_antisymm hle (Nat.zero_le _)
    have hsum0 : wdeg w ((X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ) ≤ w 1 := by
      refine (wdeg_add_le _ _ _).trans ?_
      rw [hX0, hX1]
      exact max_le (Nat.zero_le _) (le_refl _)
    calc wdeg w (4 * X (4 : Fin 5) : MvPolynomial (Fin 5) ℤ) + wdeg w ((X (0 : Fin 5) + X (1 : Fin 5)) : MvPolynomial (Fin 5) ℤ)
        ≤ 0 + w 1 := Nat.add_le_add (le_of_eq h4X4) hsum0
      _ ≤ 2 := by omega
  have hab : wdeg w
      ((((X (0 : Fin 5) - X (1 : Fin 5))^2) * (X (2 : Fin 5))^2
        - 2 * ((X (0 : Fin 5) + X (1 : Fin 5)) * (X (0 : Fin 5) * X (1 : Fin 5) + X (3 : Fin 5)) + 2 * X (4 : Fin 5)) * X (2 : Fin 5)
        + (X (0 : Fin 5) * X (1 : Fin 5) - X (3 : Fin 5))^2) : MvPolynomial (Fin 5) ℤ) ≤ 2 := by
    refine (wdeg_add_le _ _ _).trans ?_
    exact max_le ((wdeg_sub_le _ _ _).trans (max_le t1 t2)) t3
  exact (wdeg_sub_le _ _ _).trans (max_le hab t4)

def lastWeight (n : ℕ) : Fin (n + 2) → ℕ := fun i => if (i : ℕ) = n - 1 then 1 else 0

def singleX1Weight : Fin 5 → ℕ := fun i => if (i : ℕ) = 1 then 1 else 0

lemma s3_wdeg_last_le : wdeg (lastWeight 3) S3 ≤ 2 := by
  apply s3_wdeg_le_two (lastWeight 3) <;> decide

lemma s3_wdeg_singleX1_le : wdeg singleX1Weight S3 ≤ 2 := by
  apply s3_wdeg_le_two singleX1Weight <;> decide

lemma wdeg_zero_weight {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℤ) :
    wdeg (fun _ : σ => 0) p = 0 := by
  classical
  unfold wdeg
  apply le_antisymm _ (Nat.zero_le _)
  rw [Finset.sup_le_iff]
  intro s hs
  simp [Finsupp.weight_apply]

lemma polyWdeg0_embedPVar_lastWeight (m : ℕ) (i : Fin ((m + 4) + 1)) :
    polyWdeg0 (lastWeight (m + 4)) (embedPVar (m + 4) i) ≤ 0 := by
  unfold embedPVar
  split_ifs with h1 h2 h3
  · rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight
    split_ifs with h
    · simp only [Fin.val_castLE] at h
      omega
    · rfl
  · rw [polyWdeg0_X]
  · rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight
    split_ifs with h
    · simp only at h
      omega
    · rfl
  · rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight
    split_ifs with h
    · simp only at h
      omega
    · rfl

lemma polyWdeg0_embedQVar_lastWeight (m : ℕ) (i : Fin 5) :
    polyWdeg0 (lastWeight (m + 4)) (embedQVar (m + 4) i) ≤ singleX1Weight i := by
  fin_cases i
  · simp [embedQVar]
    rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight singleX1Weight
    split_ifs with h <;> simp only at h <;> omega
  · simp [embedQVar]
    rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight singleX1Weight
    split_ifs with h <;> simp only at h <;> omega
  · simp [embedQVar, polyWdeg0_X, singleX1Weight]
  · simp [embedQVar]
    rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight singleX1Weight
    split_ifs with h <;> simp only at h <;> omega
  · simp [embedQVar]
    rw [polyWdeg0_C, wdeg_X]
    unfold lastWeight singleX1Weight
    split_ifs with h <;> simp only at h <;> omega

def singleX2Weight : Fin 5 → ℕ := fun i => if (i : ℕ) = 2 then 1 else 0

lemma s3_wdeg_singleX2_le : wdeg singleX2Weight S3 ≤ 2 := by
  apply s3_wdeg_le_two singleX2Weight <;> decide

lemma natDegree_le_polyWdeg {σ : Type*} [DecidableEq σ] (w : σ → ℕ)
    (q : Polynomial (MvPolynomial σ ℤ)) :
    q.natDegree ≤ polyWdeg w q := by
  classical
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  by_contra hc
  have hmem : N ∈ q.support := Polynomial.mem_support_iff.mpr hc
  have hle : wdeg w (q.coeff N) + N ≤ polyWdeg w q := by
    unfold polyWdeg
    exact Finset.le_sup (f := fun k => wdeg w (q.coeff k) + k) hmem
  omega

lemma polyWdeg_embedPVar_zero_lastWeight (m : ℕ) (i : Fin ((m + 4) + 1)) :
    polyWdeg (fun _ : Fin (m + 6) => 0) (embedPVar (m + 4) i) ≤ lastWeight (m + 3) i := by
  unfold embedPVar
  split_ifs with h1 h2 h3
  · rw [polyWdeg_C, wdeg_X]
    unfold lastWeight
    split_ifs <;> omega
  · rw [polyWdeg_X]
    unfold lastWeight
    split_ifs with h
    · rfl
    · omega
  · rw [polyWdeg_C, wdeg_X]
    unfold lastWeight
    split_ifs <;> omega
  · rw [polyWdeg_C, wdeg_X]
    unfold lastWeight
    split_ifs <;> omega

lemma polyWdeg_embedQVar_zero_singleX2 (m : ℕ) (i : Fin 5) :
    polyWdeg (fun _ : Fin (m + 6) => 0) (embedQVar (m + 4) i) ≤ singleX2Weight i := by
  fin_cases i <;> simp [embedQVar, singleX2Weight, polyWdeg_C, polyWdeg_X, wdeg_X]

end EllipticCoverage.M1SemaevEval

namespace EllipticCoverage.M1SemaevEval

open MvPolynomial
open EllipticCoverage.M1TwoTorsionSemaev
open EllipticCoverage.M1SemaevSn
open scoped BigOperators

lemma wdeg_Sn_lastWeight (n : ℕ) (hn : 3 ≤ n) :
    wdeg (lastWeight n) (Sn n) ≤ 2 ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | n
    · omega
    · omega
    · omega
    · rcases n with _ | m
      · simpa [Sn] using s3_wdeg_last_le
      · have hrec : wdeg (lastWeight (m + 3)) (Sn (m + 3)) ≤ 2 ^ (m + 1) := by
          simpa [show (m + 3) - 2 = m + 1 by omega] using
            ih (m + 3) (by omega) (by omega)
        have hP : polyWdeg0 (lastWeight (m + 4)) (embedP (m + 4) (Sn (m + 3))) ≤ 0 := by
          refine (polyWdeg0_eval₂Hom_le (lastWeight (m + 4)) (fun _ => 0)
            (embedPVar (m + 4)) (polyWdeg0_embedPVar_lastWeight m) (Sn (m + 3))).trans ?_
          rw [wdeg_zero_weight]
        have hQ : polyWdeg0 (lastWeight (m + 4)) (embedQ (m + 4)) ≤ 2 := by
          refine (polyWdeg0_eval₂Hom_le (lastWeight (m + 4)) singleX1Weight
            (embedQVar (m + 4)) (polyWdeg0_embedQVar_lastWeight m) S3).trans ?_
          exact s3_wdeg_singleX1_le
        have hf : ∀ k, (embedP (m + 4) (Sn (m + 3))).coeff k ≠ 0 →
            wdeg (lastWeight (m + 4)) ((embedP (m + 4) (Sn (m + 3))).coeff k) ≤ 0 := by
          intro k hk
          exact polyWdeg0_coeff_le (lastWeight (m + 4)) _ 0 hP k hk
        have hg : ∀ k, (embedQ (m + 4)).coeff k ≠ 0 →
            wdeg (lastWeight (m + 4)) ((embedQ (m + 4)).coeff k) ≤ 2 := by
          intro k hk
          exact polyWdeg0_coeff_le (lastWeight (m + 4)) _ 2 hQ k hk
        have hdegP : (embedP (m + 4) (Sn (m + 3))).natDegree ≤ 2 ^ (m + 1) := by
          refine (natDegree_le_polyWdeg (fun _ : Fin (m + 6) => 0) _).trans ?_
          refine (polyWdeg_eval₂Hom_le (fun _ : Fin (m + 6) => 0) (lastWeight (m + 3))
            (embedPVar (m + 4)) (polyWdeg_embedPVar_zero_lastWeight m) (Sn (m + 3))).trans ?_
          exact hrec
        have hdegQ : (embedQ (m + 4)).natDegree ≤ 2 := by
          refine (natDegree_le_polyWdeg (fun _ : Fin (m + 6) => 0) _).trans ?_
          refine (polyWdeg_eval₂Hom_le (fun _ : Fin (m + 6) => 0) singleX2Weight
            (embedQVar (m + 4)) (polyWdeg_embedQVar_zero_singleX2 m) S3).trans ?_
          exact s3_wdeg_singleX2_le
        have hmain : wdeg (lastWeight (m + 4)) (Sn (m + 4)) ≤
            (2 ^ (m + 1)) * 2 + 2 * 0 := by
          have hSn : Sn (m + 4) =
              Polynomial.resultant (embedP (m + 4) (Sn (m + 3))) (embedQ (m + 4))
                (2 ^ ((m + 4) - 3)) 2 := by
            conv_lhs => unfold Sn
          rw [hSn, show (m + 4) - 3 = m + 1 by omega]
          exact wdeg_resultant_le_const (lastWeight (m + 4)) _ _ (2 ^ (m + 1)) 2 0 2 hf hg
        calc wdeg (lastWeight (m + 4)) (Sn (m + 4))
            ≤ (2 ^ (m + 1)) * 2 + 2 * 0 := hmain
          _ = 2 ^ ((m + 4) - 2) := by
              rw [show (m + 4) - 2 = m + 2 by omega,
                show m + 2 = (m + 1) + 1 by omega, pow_succ]
              ring

end EllipticCoverage.M1SemaevEval

namespace EllipticCoverage.M1SemaevEval

open MvPolynomial
open EllipticCoverage.M1TwoTorsionSemaev
open EllipticCoverage.M1SemaevSn
open scoped BigOperators

noncomputable def pointEval {F : Type*} (N : ℕ) (x : Fin N → F) (a b : F) : Fin (N + 2) → F :=
  fun i => if h : (i : ℕ) < N then x ⟨i, h⟩ else if (i : ℕ) = N then a else b

lemma pointEval_three {F : Type*} (x : Fin 3 → F) (a b : F) :
    pointEval 3 x a b = ![x 0, x 1, x 2, a, b] := by
  funext i
  fin_cases i <;> simp [pointEval]

variable {F : Type*} [Field F] [DecidableEq F]


omit [DecidableEq F] in
theorem resultant_eq_zero_of_common_root
    (f g : Polynomial F) (m n : ℕ) (r : F)
    (hn : 0 < n) (hrf : f.eval r = 0) (hrg : g.eval r = 0)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    Polynomial.resultant f g m n = 0 := by
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.resultant_zero_left, zero_pow (Nat.ne_of_gt hn), zero_mul]
  · have hbase : Polynomial.resultant f g = 0 := by
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨Or.inl hf0, ?_⟩
      rintro ⟨a, b, hab⟩
      have h := congrArg (Polynomial.eval r) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hrf, hrg,
        mul_zero, add_zero] at h
      exact zero_ne_one h
    have hgg : Polynomial.resultant f g f.natDegree g.natDegree = 0 := hbase
    calc Polynomial.resultant f g m n
        = Polynomial.resultant f g (f.natDegree + (m - f.natDegree))
            (g.natDegree + (n - g.natDegree)) := by
            rw [Nat.add_sub_of_le hf, Nat.add_sub_of_le hg]
      _ = _ := by
            have h1 := Polynomial.resultant_add_left_deg (f := f) (g := g)
              (m := f.natDegree) (n := g.natDegree + (n - g.natDegree))
              (k := m - f.natDegree) (le_refl _)
            have h2 := Polynomial.resultant_add_right_deg (f := f) (g := g)
              (m := f.natDegree) (n := g.natDegree)
              (k := n - g.natDegree) (le_refl _)
            rw [h1, h2]
            simp [hgg]

omit [DecidableEq F] in
lemma eval_map_embedP (N : ℕ) (hN : 4 ≤ N)
    (p : MvPolynomial (Fin (N + 1)) ℤ) (v : Fin (N + 2) → F) (xS : F) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom F) v) (embedP N p)).eval xS =
      MvPolynomial.eval₂ (Int.castRingHom F)
        (fun i : Fin (N + 1) =>
          if _h : (i : ℕ) < N - 2 then v ⟨i, by omega⟩
          else if (i : ℕ) = N - 2 then xS
          else if (i : ℕ) = N - 1 then v ⟨N, by omega⟩
          else v ⟨N + 1, by omega⟩) p := by
  let φc : MvPolynomial (Fin (N + 2)) ℤ →+* F :=
    MvPolynomial.eval₂Hom (Int.castRingHom F) v
  let φ : Polynomial (MvPolynomial (Fin (N + 2)) ℤ) →+* F := Polynomial.eval₂RingHom φc xS
  have h := MvPolynomial.map_eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ))
    (embedPVar N) φ p
  have h' : (Polynomial.map φc (embedP N p)).eval xS =
      MvPolynomial.eval₂Hom
        (φ.comp ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)))
        (fun i => φ (embedPVar N i)) p := by
    rw [Polynomial.eval_map]
    simpa [φ, embedP] using h
  refine h'.trans ?_
  refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
  · ext z
    simp [φ, φc]
  · ext i
    by_cases h1 : (i : ℕ) < N - 2
    · simp [φ, φc, embedPVar, h1]
      congr 1
    · by_cases h2 : (i : ℕ) = N - 2
      · simp [φ, φc, embedPVar, h2]
      · by_cases h3 : (i : ℕ) = N - 1
        · have hlt : ¬ (N - 1 < N - 2) := by omega
          have heq : ¬ (N - 1 = N - 2) := by omega
          simp [φ, φc, embedPVar, h3, hlt, heq]
        · have hiN : (i : ℕ) = N := by omega
          have hlt : ¬ (N < N - 2) := by omega
          have heq1 : ¬ (N = N - 2) := by omega
          have heq2 : ¬ (N = N - 1) := by omega
          simp [φ, φc, embedPVar, hiN, hlt, heq1, heq2]

omit [DecidableEq F] in
lemma eval_map_embedQ (N : ℕ) (hN : 4 ≤ N)
    (v : Fin (N + 2) → F) (xS : F) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom F) v) (embedQ N)).eval xS =
      S3F (v ⟨N - 2, by omega⟩) (v ⟨N - 1, by omega⟩) xS
        (v ⟨N, by omega⟩) (v ⟨N + 1, by omega⟩) := by
  let φc : MvPolynomial (Fin (N + 2)) ℤ →+* F :=
    MvPolynomial.eval₂Hom (Int.castRingHom F) v
  let φ : Polynomial (MvPolynomial (Fin (N + 2)) ℤ) →+* F := Polynomial.eval₂RingHom φc xS
  have h := MvPolynomial.map_eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ))
    (embedQVar N) φ S3
  have h' : (Polynomial.map φc (embedQ N)).eval xS =
      MvPolynomial.eval₂Hom
        (φ.comp ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)))
        (fun i => φ (embedQVar N i)) S3 := by
    rw [Polynomial.eval_map]
    simpa [φ, embedQ] using h
  rw [h']
  rw [show (fun i => φ (embedQVar N i)) =
      ![(v ⟨N - 2, by omega⟩), (v ⟨N - 1, by omega⟩), xS,
        (v ⟨N, by omega⟩), (v ⟨N + 1, by omega⟩)] by
    funext i
    fin_cases i <;> simp [φ, φc, embedQVar]]
  rw [show φ.comp ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) =
      Int.castRingHom F by
    ext z
    simp [φ, φc]]
  exact S3_eval (v ⟨N - 2, by omega⟩) (v ⟨N - 1, by omega⟩) xS
    (v ⟨N, by omega⟩) (v ⟨N + 1, by omega⟩)

omit [DecidableEq F] in
lemma natDegree_embedP_Sn_le (m : ℕ) :
    (embedP (m + 4) (Sn (m + 3))).natDegree ≤ 2 ^ (m + 1) := by
  have hdegP : (embedP (m + 4) (Sn (m + 3))).natDegree ≤ 2 ^ (m + 1) := by
    refine (natDegree_le_polyWdeg (fun _ : Fin (m + 6) => 0) _).trans ?_
    refine (polyWdeg_eval₂Hom_le (fun _ : Fin (m + 6) => 0) (lastWeight (m + 3))
      (embedPVar (m + 4)) (polyWdeg_embedPVar_zero_lastWeight m) (Sn (m + 3))).trans ?_
    exact wdeg_Sn_lastWeight (m + 3) (by omega)
  exact hdegP

omit [DecidableEq F] in
lemma natDegree_embedQ_le (m : ℕ) :
    (embedQ (m + 4)).natDegree ≤ 2 := by
  refine (natDegree_le_polyWdeg (fun _ : Fin (m + 6) => 0) _).trans ?_
  refine (polyWdeg_eval₂Hom_le (fun _ : Fin (m + 6) => 0) singleX2Weight
    (embedQVar (m + 4)) (polyWdeg_embedQVar_zero_singleX2 m) S3).trans ?_
  exact s3_wdeg_singleX2_le

private lemma k_succ_le_of_le_sub_three {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N - 3) :
    k + 1 ≤ N := by omega

theorem Sn_eq_zero_of_sum_zero (N : ℕ) (hN : 3 ≤ N)
    (a b : F) (x y : Fin N → F)
    (hns : ∀ i, (shortWeierstrass a b).Nonsingular (x i) (y i))
    (hsum : (∑ i : Fin N, WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)) = 0)
    (haff : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ N - 3) →
      ∃ (px py : F) (hp : (shortWeierstrass a b).Nonsingular px py),
        (∑ i : Fin (k + 1), WeierstrassCurve.Affine.Point.some
          (x (Fin.castLE (k_succ_le_of_le_sub_three hN hk) i))
          (y (Fin.castLE (k_succ_le_of_le_sub_three hN hk) i))
          (hns (Fin.castLE (k_succ_le_of_le_sub_three hN hk) i))) =
          WeierstrassCurve.Affine.Point.some px py hp) :
    MvPolynomial.eval₂ (Int.castRingHom F) (pointEval N x a b) (Sn N) = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · -- N = 3
      have hsum3 : WeierstrassCurve.Affine.Point.some (x 0) (y 0) (hns 0) +
          WeierstrassCurve.Affine.Point.some (x 1) (y 1) (hns 1) +
          WeierstrassCurve.Affine.Point.some (x 2) (y 2) (hns 2) = 0 := by
        simpa [Fin.sum_univ_succ, add_assoc] using hsum
      have hS3 := S3_eq_zero_of_sum_zero a b (x 0) (y 0) (x 1) (y 1) (x 2) (y 2)
        (hns 0) (hns 1) (hns 2) hsum3
      simpa [Sn, pointEval_three, S3_eval] using hS3
    · -- N = m + 4
      let W := shortWeierstrass a b
      let P : Fin (m + 4) → W.Point := fun i =>
        WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
      let S : W.Point := ∑ i : Fin (m + 2), P (Fin.castLE (by omega) i)
      obtain ⟨xS, yS, hSns, hS⟩ := haff (m + 1) (by omega) (by omega)
      have hS' : S = WeierstrassCurve.Affine.Point.some xS yS hSns := by
        simpa [S, P] using hS
      let yQ := W.negY xS yS
      let hQns : W.Nonsingular xS yQ := (W.nonsingular_neg xS yS).mpr hSns
      let Q : W.Point := WeierstrassCurve.Affine.Point.some xS yQ hQns
      have hQ : Q = -S := by
        rw [hS']
        exact (WeierstrassCurve.Affine.Point.neg_some hSns).symm
      let x' : Fin (m + 3) → F := fun i =>
        if (i : ℕ) < m + 2 then x ⟨i, by omega⟩ else xS
      let y' : Fin (m + 3) → F := fun i =>
        if (i : ℕ) < m + 2 then y ⟨i, by omega⟩ else yQ
      have hns' : ∀ i : Fin (m + 3), W.Nonsingular (x' i) (y' i) := by
        intro i
        by_cases hi : (i : ℕ) < m + 2
        · simp [x', y', hi]
          exact hns ⟨i, by omega⟩
        · have hi' : (i : ℕ) = m + 2 := by omega
          simp [x', y', hi']
          exact hQns
      have hsum' : (∑ i : Fin (m + 3),
          WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)) = 0 := by
        rw [Fin.sum_univ_castSucc]
        have hfirst : (∑ i : Fin (m + 2), WeierstrassCurve.Affine.Point.some
            (x' i.castSucc) (y' i.castSucc) (hns' i.castSucc)) = S := by
          apply Finset.sum_congr rfl
          intro i _
          have hval : ((Fin.castAdd 1 i : Fin (m + 3)) : ℕ) = (i : ℕ) := rfl
          have hi : (i : ℕ) < m + 2 := i.isLt
          simp only [P, x', y', Fin.castSucc]
          split_ifs with h1
          · constructor
          · omega
        have hlast : WeierstrassCurve.Affine.Point.some (x' (Fin.last (m + 2)))
            (y' (Fin.last (m + 2))) (hns' (Fin.last (m + 2))) = Q := by
          simp [Q, x', y', Fin.last]
        rw [hfirst, hlast, hQ]
        exact add_neg_cancel S
      have haff' : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ (m + 3) - 3) →
          ∃ (px py : F) (hp : W.Nonsingular px py),
            (∑ i : Fin (k + 1), WeierstrassCurve.Affine.Point.some
              (x' (Fin.castLE (k_succ_le_of_le_sub_three (by omega) hk) i))
              (y' (Fin.castLE (k_succ_le_of_le_sub_three (by omega) hk) i))
              (hns' (Fin.castLE (k_succ_le_of_le_sub_three (by omega) hk) i))) =
              WeierstrassCurve.Affine.Point.some px py hp := by
        intro k hk1 hk
        obtain ⟨px, py, hp, hpk⟩ := haff k hk1 (by omega)
        refine ⟨px, py, hp, ?_⟩
        rw [← hpk]
        apply Finset.sum_congr rfl
        intro i _
        have hik : (i : ℕ) < k + 1 := i.isLt
        have hi : ((Fin.castLE (k_succ_le_of_le_sub_three (by omega : 3 ≤ m + 3) hk) i :
          Fin (m + 3)) : ℕ) < m + 2 := by
          show (i : ℕ) < m + 2
          omega
        simp only [x', y', hi]
        constructor
      have hsplit : S + P ⟨m + 2, by omega⟩ + P ⟨m + 3, by omega⟩ = 0 := by
        change (∑ i : Fin (m + 4), P i) = 0 at hsum
        have h1 := Fin.sum_univ_castSucc (fun i : Fin (m + 4) => P i)
        have h2 := Fin.sum_univ_castSucc (fun i : Fin (m + 3) => P i.castSucc)
        rw [h1, h2] at hsum
        have hfirst : (∑ i : Fin (m + 2), P i.castSucc.castSucc) = S := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
        rw [hfirst] at hsum
        simpa [Fin.castSucc, Fin.last] using hsum
      have hS3sum : P ⟨m + 2, by omega⟩ + P ⟨m + 3, by omega⟩ + S = 0 := by
        simpa [add_assoc, add_comm, add_left_comm] using hsplit
      have hS3zero : S3F (x ⟨m + 2, by omega⟩) (x ⟨m + 3, by omega⟩) xS a b = 0 := by
        have hS3sum' : WeierstrassCurve.Affine.Point.some (x ⟨m + 2, by omega⟩)
            (y ⟨m + 2, by omega⟩) (hns ⟨m + 2, by omega⟩) +
            WeierstrassCurve.Affine.Point.some (x ⟨m + 3, by omega⟩)
            (y ⟨m + 3, by omega⟩) (hns ⟨m + 3, by omega⟩) +
            WeierstrassCurve.Affine.Point.some xS yS hSns = 0 := by
          simpa [P, hS'] using hS3sum
        exact S3_eq_zero_of_sum_zero a b (x ⟨m + 2, by omega⟩) (y ⟨m + 2, by omega⟩)
          (x ⟨m + 3, by omega⟩) (y ⟨m + 3, by omega⟩) xS yS
          (hns ⟨m + 2, by omega⟩) (hns ⟨m + 3, by omega⟩) hSns hS3sum'
      let v := pointEval (m + 4) x a b
      let φc : MvPolynomial (Fin (m + 6)) ℤ →+* F :=
        MvPolynomial.eval₂Hom (Int.castRingHom F) v
      have hfzero : (Polynomial.map φc (embedP (m + 4) (Sn (m + 3)))).eval xS = 0 := by
        rw [eval_map_embedP (m + 4) (by omega) (Sn (m + 3)) v xS]
        have hvec : (fun i : Fin (m + 5) =>
            if _h : (i : ℕ) < (m + 4) - 2 then v ⟨i, by omega⟩
            else if (i : ℕ) = (m + 4) - 2 then xS
            else if (i : ℕ) = (m + 4) - 1 then v ⟨m + 4, by omega⟩
            else v ⟨m + 5, by omega⟩) = pointEval (m + 3) x' a b := by
          funext i
          by_cases hlt2 : (i : ℕ) < m + 2
          · have hlt3 : (i : ℕ) < m + 3 := by omega
            have hlt4 : (i : ℕ) < m + 4 := by omega
            simp [pointEval, x', v, hlt2, hlt3, hlt4]
          · by_cases heq2 : (i : ℕ) = m + 2
            · simp [pointEval, x', heq2]
            · by_cases heq3 : (i : ℕ) = m + 3
              · simp [pointEval, v, heq3]
              · have heq4 : (i : ℕ) = m + 4 := by omega
                simp [pointEval, v, heq4]
        rw [hvec]
        exact ih (m + 3) (by omega) (by omega) x' y' hns' hsum' haff'
      have hgzero : (Polynomial.map φc (embedQ (m + 4))).eval xS = 0 := by
        rw [eval_map_embedQ (m + 4) (by omega) v xS]
        simpa [v, pointEval] using hS3zero
      have hfdeg : (Polynomial.map φc (embedP (m + 4) (Sn (m + 3)))).natDegree ≤ 2 ^ (m + 1) :=
        (Polynomial.natDegree_map_le).trans (natDegree_embedP_Sn_le m)
      have hgdeg : (Polynomial.map φc (embedQ (m + 4))).natDegree ≤ 2 :=
        (Polynomial.natDegree_map_le).trans (natDegree_embedQ_le m)
      have hres := resultant_eq_zero_of_common_root
        (Polynomial.map φc (embedP (m + 4) (Sn (m + 3))))
        (Polynomial.map φc (embedQ (m + 4))) (2 ^ (m + 1)) 2 xS
        (by norm_num) hfzero hgzero hfdeg hgdeg
      have hSn : Sn (m + 4) = Polynomial.resultant
          (embedP (m + 4) (Sn (m + 3))) (embedQ (m + 4)) (2 ^ ((m + 4) - 3)) 2 := by
        conv_lhs => unfold Sn
      rw [hSn, show (m + 4) - 3 = m + 1 by omega]
      change φc (Polynomial.resultant (embedP (m + 4) (Sn (m + 3)))
        (embedQ (m + 4)) (2 ^ (m + 1)) 2) = 0
      rw [← Polynomial.resultant_map_map (f := embedP (m + 4) (Sn (m + 3)))
        (g := embedQ (m + 4)) (m := 2 ^ (m + 1)) (n := 2) φc]
      exact hres

end EllipticCoverage.M1SemaevEval
