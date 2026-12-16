-- SPDX-License-Identifier: Apache-2.0
import Mathlib
import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord

/-!
# Semaev `S_3`, coefficient norms, and height recurrences

This file formalizes the integral Semaev polynomial `S_3`, its `ℓ¹`
coefficient norm, the low-degree vanishing criterion, and the coefficient
height and weighted-degree recurrences used in the elliptic interval-sums
manuscript.
-/

namespace EllipticCoverage.M1TwoTorsionSemaev

open MvPolynomial
open scoped BigOperators

noncomputable def l1Norm {σ : Type*} (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

/-- The `ℓ¹` coefficient norm of a polynomial with polynomial coefficients. -/
noncomputable def polyL1Norm {σ : Type*} (p : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ p.support, l1Norm (p.coeff k)

@[simp] lemma l1Norm_zero {σ : Type*} : l1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [l1Norm]

lemma l1Norm_one {σ : Type*} : l1Norm (1 : MvPolynomial σ ℤ) = 1 := by
  simp [l1Norm]

lemma l1Norm_ite {σ : Type*} (p : Prop) [Decidable p] (a : MvPolynomial σ ℤ) :
    l1Norm (if p then a else 0) = if p then l1Norm a else 0 := by
  split <;> simp

lemma sum_union_coeff_le {σ : Type*} [DecidableEq σ] (p q : MvPolynomial σ ℤ) :
    (∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs) ≤ l1Norm p := by
  classical
  unfold l1Norm
  calc
    (∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs)
        = ∑ m ∈ (p.support ∪ q.support) ∩ p.support, (p.coeff m).natAbs := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro m hm hmnot
      have hmp : m ∉ p.support := by
        intro hmp
        exact hmnot (Finset.mem_inter.mpr ⟨hm, hmp⟩)
      have hcoeff : p.coeff m = 0 := by
        by_contra hc
        exact hmp ((MvPolynomial.mem_support_iff).mpr hc)
      simp [hcoeff]
    _ ≤ ∑ m ∈ p.support, (p.coeff m).natAbs := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      intro m _ _
      exact Nat.zero_le _

lemma l1Norm_add_le {σ : Type*} [DecidableEq σ] (p q : MvPolynomial σ ℤ) :
    l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  classical
  unfold l1Norm
  calc
    (∑ m ∈ (p + q).support, ((p + q).coeff m).natAbs)
        ≤ ∑ m ∈ p.support ∪ q.support, ((p + q).coeff m).natAbs := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_add)
      intro m _ _
      exact Nat.zero_le _
    _ ≤ ∑ m ∈ p.support ∪ q.support,
          ((p.coeff m).natAbs + (q.coeff m).natAbs) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _
    _ = (∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs)
          + ∑ m ∈ p.support ∪ q.support, (q.coeff m).natAbs :=
      Finset.sum_add_distrib
    _ ≤ (∑ m ∈ p.support, (p.coeff m).natAbs)
          + ∑ m ∈ q.support, (q.coeff m).natAbs := by
      apply Nat.add_le_add
      · exact sum_union_coeff_le p q
      · simpa [Finset.union_comm, l1Norm] using sum_union_coeff_le q p

@[simp] lemma l1Norm_neg {σ : Type*} (p : MvPolynomial σ ℤ) :
    l1Norm (-p) = l1Norm p := by
  unfold l1Norm
  rw [MvPolynomial.support_neg]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

lemma l1Norm_sub_le {σ : Type*} [DecidableEq σ] (p q : MvPolynomial σ ℤ) :
    l1Norm (p - q) ≤ l1Norm p + l1Norm q := by
  simpa [sub_eq_add_neg] using l1Norm_add_le p (-q)

lemma l1Norm_sum_le {σ : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma l1Norm_monomial_mul_le {σ : Type*} [DecidableEq σ] (s : σ →₀ ℕ) (r : ℤ)
    (p : MvPolynomial σ ℤ) :
    l1Norm ((MvPolynomial.monomial s) r * p) ≤ r.natAbs * l1Norm p := by
  classical
  by_cases hr : r = 0
  · subst hr
    simp [l1Norm]
  unfold l1Norm
  calc
    (∑ m ∈ ((MvPolynomial.monomial s) r * p).support,
        (((MvPolynomial.monomial s) r * p).coeff m).natAbs)
        ≤ ∑ m ∈ p.support.image (fun m => s + m),
            (((MvPolynomial.monomial s) r * p).coeff m).natAbs := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        rw [MvPolynomial.mem_support_iff] at hm
        rw [MvPolynomial.coeff_monomial_mul'] at hm
        split_ifs at hm with hsm
        · refine Finset.mem_image.mpr ⟨m - s, ?_, ?_⟩
          · rw [MvPolynomial.mem_support_iff]
            intro hp
            exact hm (by rw [hp, mul_zero])
          · exact add_tsub_cancel_of_le hsm
        · exact absurd hm (by simp)
      · intro m _ _
        exact Nat.zero_le _
    _ = ∑ k ∈ p.support,
          (((MvPolynomial.monomial s) r * p).coeff (s + k)).natAbs := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact add_left_cancel h
    _ = ∑ k ∈ p.support, r.natAbs * (p.coeff k).natAbs := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [MvPolynomial.coeff_monomial_mul']
      have hle : s ≤ s + k := le_add_right (le_refl s)
      rw [ite_eq_left hle, add_tsub_cancel_left, Int.natAbs_mul]
    _ = r.natAbs * ∑ k ∈ p.support, (p.coeff k).natAbs := by
      rw [Finset.mul_sum]
    _ = r.natAbs * l1Norm p := rfl

lemma l1Norm_mul_le {σ : Type*} [DecidableEq σ] (p q : MvPolynomial σ ℤ) :
    l1Norm (p * q) ≤ l1Norm p * l1Norm q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.sum_mul]
  calc
    l1Norm (∑ v ∈ p.support, (MvPolynomial.monomial v) (p.coeff v) * q)
        ≤ ∑ v ∈ p.support,
            l1Norm ((MvPolynomial.monomial v) (p.coeff v) * q) :=
      l1Norm_sum_le _ _
    _ ≤ ∑ v ∈ p.support, (p.coeff v).natAbs * l1Norm q := by
      apply Finset.sum_le_sum
      intro v hv
      exact l1Norm_monomial_mul_le v (p.coeff v) q
    _ = (∑ v ∈ p.support, (p.coeff v).natAbs) * l1Norm q := by
      rw [Finset.sum_mul]
    _ = l1Norm p * l1Norm q := rfl

lemma l1Norm_prod_le {σ : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) :
    l1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (l1Norm_one (σ := σ)).le
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc
        l1Norm (f a * ∏ i ∈ s, f i)
            ≤ l1Norm (f a) * l1Norm (∏ i ∈ s, f i) :=
          l1Norm_mul_le _ _
        _ ≤ l1Norm (f a) * ∏ i ∈ s, l1Norm (f i) :=
          Nat.mul_le_mul_left _ ih

lemma l1Norm_C {σ : Type*} [DecidableEq σ] (c : ℤ) :
    l1Norm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · simp [hc, l1Norm]
  · classical
    unfold l1Norm
    rw [MvPolynomial.support_C]
    simp only [MvPolynomial.C_apply, MvPolynomial.coeff_monomial]
    simp [hc]

lemma l1Norm_X {σ : Type*} [DecidableEq σ] (i : σ) :
    l1Norm (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold l1Norm
  rw [MvPolynomial.support_X]
  simp

lemma l1Norm_natCast {σ : Type*} [DecidableEq σ] (n : ℕ) :
    l1Norm (n : MvPolynomial σ ℤ) = n := by
  change l1Norm (C (n : ℤ) : MvPolynomial σ ℤ) = n
  rw [l1Norm_C]
  simp

lemma l1Norm_pow_le {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℤ) (n : ℕ) :
    l1Norm (p^n) ≤ (l1Norm p)^n := by
  induction n with
  | zero => simp [l1Norm_one]
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (l1Norm_mul_le (p^n) p).trans (Nat.mul_le_mul_right _ ih)

noncomputable def X0 : MvPolynomial (Fin 5) ℤ := X 0
noncomputable def X1 : MvPolynomial (Fin 5) ℤ := X 1
noncomputable def X2 : MvPolynomial (Fin 5) ℤ := X 2
noncomputable def X3 : MvPolynomial (Fin 5) ℤ := X 3
noncomputable def X4 : MvPolynomial (Fin 5) ℤ := X 4

/-- The universal integral Semaev polynomial `S_3`. -/
noncomputable def S3 : MvPolynomial (Fin 5) ℤ :=
  (X0 - X1)^2 * X2^2 - 2*((X0 + X1)*(X0*X1 + X3) + 2*X4)*X2
    + (X0*X1 - X3)^2 - 4*X4*(X0 + X1)

/-- The same `S_3` formula evaluated in an arbitrary field. -/
def S3F {F : Type*} [Field F] (x y z a b : F) : F :=
  (x - y)^2*z^2 - 2*((x+y)*(x*y+a)+2*b)*z + (x*y-a)^2 - 4*b*(x+y)

lemma S3_eval {F : Type*} [Field F] (x y z a b : F) :
    MvPolynomial.eval₂ (Int.castRingHom F) (fun i => ![x, y, z, a, b] i) S3 =
      S3F x y z a b := by
  simp [S3, X0, X1, X2, X3, X4, S3F]

lemma l1Norm_X0 : l1Norm X0 = 1 := by simp [X0, l1Norm_X]
lemma l1Norm_X1 : l1Norm X1 = 1 := by simp [X1, l1Norm_X]
lemma l1Norm_X2 : l1Norm X2 = 1 := by simp [X2, l1Norm_X]
lemma l1Norm_X3 : l1Norm X3 = 1 := by simp [X3, l1Norm_X]
lemma l1Norm_X4 : l1Norm X4 = 1 := by simp [X4, l1Norm_X]

lemma S3_l1Norm_le : l1Norm S3 ≤ 28 := by
  unfold S3
  let A : MvPolynomial (Fin 5) ℤ := (X0-X1)^2 * X2^2
  let B : MvPolynomial (Fin 5) ℤ := ((X0+X1)*(X0*X1+X3) + 2*X4)
  let C : MvPolynomial (Fin 5) ℤ := (X0*X1-X3)^2
  let D : MvPolynomial (Fin 5) ℤ := 4*X4*(X0+X1)
  have hA : l1Norm A ≤ 4 := by
    dsimp [A]
    have hbase : l1Norm (X0-X1) ≤ 2 := by
      simpa [l1Norm_X0, l1Norm_X1] using l1Norm_sub_le X0 X1
    have hsq : l1Norm ((X0-X1)^2) ≤ 4 := by
      have h := l1Norm_pow_le (X0-X1) 2
      nlinarith
    have hz : l1Norm (X2^2) ≤ 1 := by
      have h := l1Norm_pow_le X2 2
      nlinarith [l1Norm_X2]
    have h := l1Norm_mul_le ((X0-X1)^2) (X2^2)
    nlinarith
  have hsum : l1Norm (X0+X1) ≤ 2 := by
    simpa [l1Norm_X0, l1Norm_X1] using l1Norm_add_le X0 X1
  have hxy : l1Norm (X0*X1) ≤ 1 := by
    simpa [l1Norm_X0, l1Norm_X1] using l1Norm_mul_le X0 X1
  have hprod : l1Norm (X0*X1+X3) ≤ 2 := by
    have h := l1Norm_add_le (X0*X1) X3
    nlinarith [h, hxy, l1Norm_X3]
  have hfrac : l1Norm ((X0+X1)*(X0*X1+X3)) ≤ 4 := by
    have h := l1Norm_mul_le (X0+X1) (X0*X1+X3)
    nlinarith [h, hsum, hprod]
  have h2 : l1Norm (2 : MvPolynomial (Fin 5) ℤ) = 2 := l1Norm_natCast 2
  have h2x4 : l1Norm (2*X4) ≤ 2 := by
    have h := l1Norm_mul_le (2 : MvPolynomial (Fin 5) ℤ) X4
    nlinarith [h, h2, l1Norm_X4]
  have hB : l1Norm B ≤ 6 := by
    dsimp [B]
    have h := l1Norm_add_le ((X0+X1)*(X0*X1+X3)) (2*X4)
    nlinarith [h, hfrac, h2x4]
  have hCbase : l1Norm (X0*X1-X3) ≤ 2 := by
    have h := l1Norm_sub_le (X0*X1) X3
    nlinarith [h, hxy, l1Norm_X3]
  have hC : l1Norm C ≤ 4 := by
    dsimp [C]
    have h := l1Norm_pow_le (X0*X1-X3) 2
    nlinarith [h, hCbase]
  have h4 : l1Norm (4 : MvPolynomial (Fin 5) ℤ) = 4 := l1Norm_natCast 4
  have h4x4 : l1Norm (4*X4) ≤ 4 := by
    have h := l1Norm_mul_le (4 : MvPolynomial (Fin 5) ℤ) X4
    nlinarith [h, h4, l1Norm_X4]
  have hD : l1Norm D ≤ 8 := by
    dsimp [D]
    have h := l1Norm_mul_le (4*X4) (X0+X1)
    nlinarith [h, h4x4, hsum]
  have h2B : l1Norm (2*B) ≤ 12 := by
    have h := l1Norm_mul_le (2 : MvPolynomial (Fin 5) ℤ) B
    nlinarith [h, h2, hB]
  have hBterm : l1Norm (2*B*X2) ≤ 12 := by
    have h := l1Norm_mul_le (2*B) X2
    nlinarith [h, h2B, l1Norm_X2]
  have h1 : l1Norm (A - 2*B*X2 + C - D) ≤
      l1Norm (A - 2*B*X2 + C) + l1Norm D :=
    l1Norm_sub_le _ _
  have h2' : l1Norm (A - 2*B*X2 + C) ≤ l1Norm (A - 2*B*X2) + l1Norm C :=
    l1Norm_add_le _ _
  have h3 : l1Norm (A - 2*B*X2) ≤ l1Norm A + l1Norm (2*B*X2) :=
    l1Norm_sub_le _ _
  nlinarith [h1, h2', h3, hA, hBterm, hC, hD]

variable {F : Type*} [Field F]

lemma S3_identity (x1 x2 z a b l y1 : F) (hz : z = l^2 - x1 - x2) :
    S3F x1 x2 z a b = 4*l^2*((l*z + (y1 - l*x1))^2 - (z^3+a*z+b))
      + (a + l^2*x1 - l^2*x2 - 2*l*y1 + x1^2+x1*x2+x2^2)
        * (a + 4*l^4 - 7*l^2*x1 - 5*l^2*x2 + 2*l*y1 + x1^2+x1*x2+x2^2) := by
  rw [hz]
  unfold S3F
  ring

lemma F1_eq_zero_chord (x1 x2 y1 y2 a b l : F) (hx : x1 ≠ x2)
    (h1 : y1^2 = x1^3+a*x1+b)
    (h2 : y2^2 = x2^3+a*x2+b)
    (hline : y2 = y1 + l*(x2-x1)) :
    a + l^2*x1 - l^2*x2 - 2*l*y1 + x1^2+x1*x2+x2^2 = 0 := by
  have hdiff : (y2-y1)*(y2+y1) = (x2-x1)*(x2^2 + x1*x2 + x1^2 + a) := by
    linear_combination h2 - h1
  rw [hline] at hdiff
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hfac : (x2-x1)*(a + l^2*x1 - l^2*x2 - 2*l*y1 + x1^2+x1*x2+x2^2) = 0 := by
    linear_combination -hdiff
  exact mul_left_cancel₀ hd (by simpa using hfac)

lemma addPolynomial_eval_short (a b x1 y1 l z : F) :
    ((shortWeierstrass a b).addPolynomial x1 y1 l).eval z =
      (l*z + (y1 - l*x1))^2 - (z^3 + a*z + b) := by
  rw [WeierstrassCurve.Affine.addPolynomial]
  simp [WeierstrassCurve.Affine.linePolynomial,
    WeierstrassCurve.Affine.polynomial, shortWeierstrass]
  ring

lemma S3_eq_zero_of_add_some [DecidableEq F]
    (a b x1 y1 x2 y2 x3 y3 : F)
    (hP : (shortWeierstrass a b).Nonsingular x1 y1)
    (hQ : (shortWeierstrass a b).Nonsingular x2 y2)
    (hR : (shortWeierstrass a b).Nonsingular x3 y3)
    (hsum : WeierstrassCurve.Affine.Point.some x1 y1 hP +
      WeierstrassCurve.Affine.Point.some x2 y2 hQ =
      WeierstrassCurve.Affine.Point.some x3 y3 hR) :
    S3F x1 x2 x3 a b = 0 := by
  let W := shortWeierstrass a b
  have hPcurve : y1^2 = x1^3 + a*x1 + b := by
    simpa [W] using (shortWeierstrass_equation a b x1 y1).mp hP.1
  have hQcurve : y2^2 = x2^3 + a*x2 + b := by
    simpa [W] using (shortWeierstrass_equation a b x2 y2).mp hQ.1
  have hxy : ¬(x1 = x2 ∧ y1 = W.negY x2 y2) := by
    rintro ⟨hx, hy⟩
    have hzero : WeierstrassCurve.Affine.Point.some x1 y1 hP +
        WeierstrassCurve.Affine.Point.some x2 y2 hQ = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy
    rw [hsum] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hR hzero
  have hsum' := hsum
  rw [WeierstrassCurve.Affine.Point.add_some hxy] at hsum'
  have hx3 : W.addX x1 x2 (W.slope x1 x2 y1 y2) = x3 := by
    injection hsum' with hx _
  have haddX : W.addX x1 x2 (W.slope x1 x2 y1 y2) =
      (W.slope x1 x2 y1 y2)^2 - x1 - x2 := by
    simp [W, shortWeierstrass, WeierstrassCurve.Affine.addX]
  have hz : x3 = (W.slope x1 x2 y1 y2)^2 - x1 - x2 := by
    rw [← hx3]
    exact haddX
  let l := W.slope x1 x2 y1 y2
  have hline : y2 = y1 + l*(x2-x1) := by
    by_cases hx : x1 = x2
    · have hy2 : y2 = y1 := by
        have hYne : y1 ≠ W.negY x2 y2 := fun hy => hxy ⟨hx, hy⟩
        exact (WeierstrassCurve.Affine.Y_eq_of_Y_ne (W := W)
          (x₁ := x1) (x₂ := x2) (y₁ := y1) (y₂ := y2)
          hP.1 hQ.1 hx hYne).symm
      subst x2
      rw [hy2]
      simp
    · have hslope : l = (y1-y2)/(x1-x2) := by
        change W.slope x1 x2 y1 y2 = (y1-y2)/(x1-x2)
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
      rw [hslope]
      field_simp
      ring
  have hF1 : a + l^2*x1 - l^2*x2 - 2*l*y1 + x1^2+x1*x2+x2^2 = 0 := by
    by_cases hx : x1 = x2
    · have hy2 : y2 = y1 := by
        have hYne : y1 ≠ W.negY x2 y2 := fun hy => hxy ⟨hx, hy⟩
        exact (WeierstrassCurve.Affine.Y_eq_of_Y_ne (W := W)
          (x₁ := x1) (x₂ := x2) (y₁ := y1) (y₂ := y2)
          hP.1 hQ.1 hx hYne).symm
      subst x2
      subst y2
      have hYne' : y1 ≠ W.negY x1 y1 := by
        intro hy
        exact hxy ⟨rfl, hy⟩
      have hslope : l = (3*x1^2 + a)/(2*y1) := by
        change W.slope x1 x1 y1 y1 = (3*x1^2 + a)/(2*y1)
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne']
        simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
        ring
      have hden : (2:F)*y1 ≠ 0 := by
        intro hzero
        apply hYne'
        simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
        linear_combination hzero
      have hy0 : y1 ≠ 0 := by
        intro hy0
        apply hden
        rw [hy0]
        ring
      have h2 : (2:F) ≠ 0 := by
        intro h2
        apply hden
        rw [h2]
        ring
      have htan : 2*l*y1 = 3*x1^2 + a := by
        rw [hslope]
        field_simp [hden, hy0, h2]
      linear_combination -htan
    · exact F1_eq_zero_chord x1 x2 y1 y2 a b l hx hPcurve hQcurve hline
  have hAP : (l*x3 + (y1 - l*x1))^2 - (x3^3 + a*x3 + b) = 0 := by
    have hEq : W.Equation (W.addX x1 x2 l) (W.negAddY x1 x2 y1 l) :=
      WeierstrassCurve.Affine.equation_negAdd hP.1 hQ.1 hxy
    have heval : (W.addPolynomial x1 y1 l).eval (W.addX x1 x2 l) = 0 := by
      exact (WeierstrassCurve.Affine.equation_add_iff x1 x2 y1 l).mp hEq
    rw [show W.addX x1 x2 l = x3 from hx3] at heval
    rw [addPolynomial_eval_short] at heval
    exact heval
  have hid := S3_identity x1 x2 x3 a b l y1 hz
  rw [hF1, hAP] at hid
  simpa [S3F] using hid

/-- The `S_3` vanishing criterion: if `P + Q + R = 0`, then the three
abscissas satisfy the integral Semaev `S_3` relation. -/
theorem S3_eq_zero_of_sum_zero [DecidableEq F]
    (a b x1 y1 x2 y2 x3 y3 : F)
    (hP : (shortWeierstrass a b).Nonsingular x1 y1)
    (hQ : (shortWeierstrass a b).Nonsingular x2 y2)
    (hR : (shortWeierstrass a b).Nonsingular x3 y3)
    (hsum : WeierstrassCurve.Affine.Point.some x1 y1 hP +
      WeierstrassCurve.Affine.Point.some x2 y2 hQ +
      WeierstrassCurve.Affine.Point.some x3 y3 hR = 0) :
    S3F x1 x2 x3 a b = 0 := by
  let W := shortWeierstrass a b
  have hsum' : WeierstrassCurve.Affine.Point.some x1 y1 hP +
      WeierstrassCurve.Affine.Point.some x2 y2 hQ =
      -WeierstrassCurve.Affine.Point.some x3 y3 hR :=
    eq_neg_of_add_eq_zero_left hsum
  rw [WeierstrassCurve.Affine.Point.neg_some hR] at hsum'
  exact S3_eq_zero_of_add_some a b x1 y1 x2 y2 x3 (W.negY x3 y3) hP hQ
    ((WeierstrassCurve.Affine.nonsingular_neg x3 y3).mpr hR) hsum'

/-- The coefficient-height upper bound `H_n = 28^{(n-2) 2^{n-3}}`. -/
def H (n : ℕ) : ℕ :=
  if 3 ≤ n then 28 ^ ((n - 2) * 2 ^ (n - 3)) else 0

lemma H_three : H 3 = 28 := by
  norm_num [H]

lemma H_closed (n : ℕ) (hn : 3 ≤ n) :
    H n = 28 ^ ((n - 2) * 2 ^ (n - 3)) := by
  rw [H, ite_eq_left hn]

lemma H_rec (n : ℕ) (hn : 4 ≤ n) :
    H n = H (n-1)^2 * 28 ^ (2 ^ (n-3)) := by
  rw [H, H]
  have h1 : 3 ≤ n := by omega
  have h2 : 3 ≤ n - 1 := by omega
  rw [ite_eq_left h1, ite_eq_left h2]
  have hpow : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ]
    ring
  have hexp : (n - 2) * 2 ^ (n - 3) =
      2 * ((n - 3) * 2 ^ (n - 4)) + 2 ^ (n - 3) := by
    rw [hpow]
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2]
    ring
  rw [hexp]
  have hnm1 : n - 1 - 2 = n - 3 := by omega
  have hnm2 : n - 1 - 3 = n - 4 := by omega
  rw [hnm1, hnm2]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

/-- The weighted degree `W_n = (n-1) 2^{n-2}`. -/
def W (n : ℕ) : ℕ :=
  if 3 ≤ n then (n - 1) * 2 ^ (n - 2) else 0

lemma W_three : W 3 = 4 := by
  norm_num [W]

lemma W_closed (n : ℕ) (hn : 3 ≤ n) :
    W n = (n - 1) * 2 ^ (n - 2) := by
  rw [W, ite_eq_left hn]

lemma W_rec (n : ℕ) (hn : 4 ≤ n) :
    W n = 2 * W (n-1) + 2 ^ (n-3) * W 3 - 2 * 2 ^ (n-3) := by
  rw [W, W, W]
  have h1 : 3 ≤ n := by omega
  have h2 : 3 ≤ n - 1 := by omega
  rw [ite_eq_left h1, ite_eq_left h2]
  norm_num
  have hpow3 : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ]
    ring
  have hpow2 : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
    norm_num
    ring
  rw [hpow3, hpow2]
  have hnm1 : n - 1 - 2 = n - 3 := by omega
  rw [hnm1, hpow3]
  set p := 2 ^ (n - 4)
  set m := n - 1
  have hm : 3 ≤ m := by omega
  have hn11 : n - 1 - 1 = m - 1 := by omega
  rw [hn11]
  let k := m - 1
  have hk : m = k + 1 := by omega
  rw [hk]
  simp only [Nat.add_sub_cancel]
  have hk2 : 2 * (k * (2 * p)) = k * (4 * p) := by ring
  have h8 : 2 * p * 4 - 2 * (2 * p) = 4 * p := by
    rw [show 2 * p * 4 = 4 * p + 4 * p by ring]
    rw [show 2 * (2 * p) = 4 * p by ring]
    exact Nat.add_sub_cancel _ _
  have hle : 2 * (2 * p) ≤ 2 * p * 4 := by
    rw [show 2 * p * 4 = 4 * p + 4 * p by ring]
    rw [show 2 * (2 * p) = 4 * p by ring]
    exact Nat.le_add_right _ _
  rw [hk2, Nat.add_sub_assoc hle, h8]
  ring

lemma pow_card_prime_divisors_le (N P : ℕ) (hN : N ≠ 0) :
    P ^ ((N.primeFactors.filter (fun p => P ≤ p ∧ p < 2 * P)).card) ≤ N := by
  classical
  let s := N.primeFactors.filter (fun p => P ≤ p ∧ p < 2 * P)
  have hsprime : ∀ p ∈ s, Prime p := by
    intro p hp
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime
  have hsdiv : ∀ p ∈ s, p ∣ N := by
    intro p hp
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hprod_dvd : ∏ p ∈ s, p ∣ N := Finset.prod_primes_dvd N hsprime hsdiv
  have hprod_pos : 0 < ∏ p ∈ s, p := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.pos_of_ne_zero (hsprime p hp).1
  have hprod_le : ∏ p ∈ s, p ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hprod_dvd
  have hP_le : ∏ p ∈ s, P ≤ ∏ p ∈ s, p := by
    apply Finset.prod_le_prod
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hleft : ∏ p ∈ s, P = P ^ s.card := by simp
  rw [hleft] at hP_le
  exact hP_le.trans hprod_le

lemma card_prime_divisors_le_log (N P : ℕ) (hN : N ≠ 0) (hP : 1 < P) :
    (N.primeFactors.filter (fun p => P ≤ p ∧ p < 2 * P)).card ≤ Nat.log P N := by
  apply Nat.le_log_of_pow_le hP
  exact pow_card_prime_divisors_le N P hN

end EllipticCoverage.M1TwoTorsionSemaev
