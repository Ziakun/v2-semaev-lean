-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin

/-!
# First-layer cancellation in characteristic two

Signs disappear before taking the square. A nonzero scale and an injective
additive change of coordinates preserve the zero test. The counting argument
allows arbitrary targets and ordered tuples, including repeated entries.
-/

set_option autoImplicit false
open scoped Classical

namespace V2.FirstLayer

section Signs
variable {ι R : Type*} [Fintype ι] [CommRing R] [CharP R 2]

/-- A sign bit selects a term or its negative. -/
def signedSum (x : ι → R) (s : ι → Bool) : R :=
  ∑ i, if s i then x i else -x i

theorem signedSum_eq_sum (x : ι → R) (s : ι → Bool) :
    signedSum x s = ∑ i, x i := by
  simp [signedSum, CharTwo.neg_eq]

theorem signs_agree (x : ι → R) (s t : ι → Bool) :
    signedSum x s = signedSum x t := by
  rw [signedSum_eq_sum, signedSum_eq_sum]

theorem signedSum_sq (x : ι → R) (s : ι → Bool) :
    signedSum x s ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [signedSum_eq_sum, CharTwo.sum_sq]

variable [NoZeroDivisors R]

theorem signedSum_eq_zero_iff (x : ι → R) (s : ι → Bool) :
    signedSum x s = 0 ↔ (∑ i, (x i) ^ 2) = 0 := by
  rw [← signedSum_sq x s, pow_eq_zero_iff two_ne_zero]

theorem exists_sign_iff (x : ι → R) :
    (∃ s, signedSum x s = 0) ↔ (∑ i, (x i) ^ 2) = 0 := by
  exact ⟨fun ⟨s, hs⟩ => (signedSum_eq_zero_iff x s).mp hs,
    fun h => ⟨fun _ => true, (signedSum_eq_zero_iff x _).mpr h⟩⟩

theorem all_signs_iff (x : ι → R) :
    (∀ s, signedSum x s = 0) ↔ (∑ i, (x i) ^ 2) = 0 := by
  exact ⟨fun h => (signedSum_eq_zero_iff x (fun _ => true)).mp (h _),
    fun h s => (signedSum_eq_zero_iff x s).mpr h⟩

/-- The parameters may lie in an extension of the residue field.
Only an injective additive map into the ambient ring is needed. -/
theorem scaled_criterion {A : Type*} [AddCommMonoid A] (j : A →+ R)
    (hj : Function.Injective j) {c : R} (hc : c ≠ 0)
    (x : ι → R) (a : ι → A) (hx : ∀ i, x i ^ 2 = c * j (a i)) (s : ι → Bool) :
    signedSum x s = 0 ↔ (∑ i, a i) = 0 := by
  rw [signedSum_eq_zero_iff]
  simp only [hx, ← Finset.mul_sum, ← map_sum, mul_eq_zero, hc, false_or]
  exact ⟨fun h => hj (h.trans (map_zero j).symm), fun h => by rw [h, map_zero]⟩

end Signs

section Counting
variable {A : Type*} [AddCommGroup A]

/-- Delete the first entry. Its value is uniquely determined by the target. -/
def sumFiberEquiv (n : ℕ) (b : A) :
    {x : Fin (n + 1) → A // (∑ i, x i) = b} ≃ (Fin n → A) where
  toFun x := fun i => x.val i.succ
  invFun y := ⟨Fin.cons (α := fun _ => A) (b - ∑ i, y i) y, by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have h := x.property
      rw [Fin.sum_univ_succ] at h
      exact (congrArg (fun z => z - ∑ i : Fin n, x.val i.succ) h.symm).trans
        (add_sub_cancel_right _ _)
    · simp only [Fin.cons_succ]
  right_inv y := by
    funext i
    simp only [Fin.cons_succ]

theorem card_sum_fiber [Fintype A] {k : ℕ} (hk : 1 ≤ k) (b : A) :
    Fintype.card {x : Fin k → A // (∑ i, x i) = b} = Fintype.card A ^ (k - 1) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ n =>
    exact (Fintype.card_congr (sumFiberEquiv n b)).trans (Fintype.card_pi_const A n)

end Counting

section FiniteRing
variable {R : Type*} [CommRing R] [CharP R 2] [NoZeroDivisors R] [Fintype R]

/-- Every residue has exactly one square root in a finite field of characteristic two. -/
theorem unique_square_root (b : R) : ∃! a : R, a ^ 2 = b := by
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective (CharTwo.sq_injective (R := R)) b
  exact ⟨a, ha, fun _ hx => CharTwo.sq_injective (hx.trans ha.symm)⟩

/-- Every fiber of the sum of squares has the same cardinality. -/
theorem card_sum_sq_fiber {k : ℕ} (hk : 1 ≤ k) (b : R) :
    Fintype.card {x : Fin k → R // (∑ i, (x i) ^ 2) = b} = Fintype.card R ^ (k - 1) := by
  obtain ⟨a, ha, _⟩ := unique_square_root b
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight ?_)) (card_sum_fiber hk a)
  intro x
  rw [← CharTwo.sum_sq, ← ha, CharTwo.sq_inj]

theorem card_sum_sq_zero (R : Type*) [CommRing R] [CharP R 2] [NoZeroDivisors R]
    [Fintype R] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card {x : Fin k → R // (∑ i, (x i) ^ 2) = 0} = Fintype.card R ^ (k - 1) :=
  card_sum_sq_fiber hk (0 : R)

theorem card_signed_zero (R : Type*) [CommRing R] [CharP R 2]
    [Fintype R] {k : ℕ} (hk : 1 ≤ k) (s : Fin k → Bool) :
    Fintype.card {x : Fin k → R // signedSum x s = 0} = Fintype.card R ^ (k - 1) := by
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight ?_)) (card_sum_fiber hk (0 : R))
  intro x
  rw [signedSum_eq_sum]

theorem card_exists_sign_zero (R : Type*) [CommRing R] [CharP R 2]
    [Fintype R] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card {x : Fin k → R // ∃ s, signedSum x s = 0} = Fintype.card R ^ (k - 1) := by
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight ?_)) (card_sum_fiber hk (0 : R))
  intro x
  simp only [signedSum_eq_sum, exists_const]

/-- No prior choice of square roots is needed over a finite field. -/
theorem exists_scaled_roots_iff {A ι : Type*} [AddCommMonoid A] [Fintype ι]
    (j : A →+ R) (hj : Function.Injective j) {c : R} (hc : c ≠ 0) (a : ι → A) :
    (∃ x : ι → R, (∀ i, x i ^ 2 = c * j (a i)) ∧ ∃ s, signedSum x s = 0) ↔
      (∑ i, a i) = 0 := by
  constructor
  · rintro ⟨x, hx, s, hs⟩
    exact (scaled_criterion j hj hc x a hx s).mp hs
  · intro ha
    have h : ∀ i, ∃ y : R, y ^ 2 = c * j (a i) :=
      fun i => (unique_square_root (c * j (a i))).exists
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice h
    exact ⟨x, hx, fun _ => true, (scaled_criterion j hj hc x a hx _).mpr ha⟩

theorem card_scaled_roots {A : Type*} [AddCommGroup A] [Fintype A]
    {k : ℕ} (hk : 1 ≤ k) (j : A →+ R) (hj : Function.Injective j) {c : R} (hc : c ≠ 0) :
    Fintype.card {a : Fin k → A // ∃ x : Fin k → R,
      (∀ i, x i ^ 2 = c * j (a i)) ∧ ∃ s, signedSum x s = 0} = Fintype.card A ^ (k - 1) := by
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight ?_)) (card_sum_fiber hk (0 : A))
  exact exists_scaled_roots_iff j hj hc

end FiniteRing

/-- The residue inputs are counted, even when the signed parameters live in a
larger field. The square scale may depend on the tuple but must be common to its entries. -/
theorem card_scaled_cancel {A R : Type*} [AddCommGroup A] [Fintype A]
    [CommRing R] [CharP R 2] [NoZeroDivisors R] {k : ℕ} (hk : 1 ≤ k)
    (j : A →+ R) (hj : Function.Injective j)
    (x : (Fin k → A) → Fin k → R)
    (hx : ∀ a, ∃ c : R, c ≠ 0 ∧ ∀ i, x a i ^ 2 = c * j (a i)) :
    Fintype.card {a : Fin k → A // ∃ s, signedSum (x a) s = 0} = Fintype.card A ^ (k - 1) := by
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight ?_)) (card_sum_fiber hk (0 : A))
  intro a
  obtain ⟨_, hc, h⟩ := hx a
  exact ⟨fun ⟨s, hs⟩ => (scaled_criterion j hj hc (x a) a h s).mp hs,
    fun ha => ⟨fun _ => true, (scaled_criterion j hj hc (x a) a h _).mpr ha⟩⟩

end V2.FirstLayer

#print axioms V2.FirstLayer.signedSum_eq_sum
#print axioms V2.FirstLayer.signs_agree
#print axioms V2.FirstLayer.signedSum_sq
#print axioms V2.FirstLayer.signedSum_eq_zero_iff
#print axioms V2.FirstLayer.exists_sign_iff
#print axioms V2.FirstLayer.all_signs_iff
#print axioms V2.FirstLayer.scaled_criterion
#print axioms V2.FirstLayer.card_sum_fiber
#print axioms V2.FirstLayer.unique_square_root
#print axioms V2.FirstLayer.card_sum_sq_fiber
#print axioms V2.FirstLayer.card_sum_sq_zero
#print axioms V2.FirstLayer.card_signed_zero
#print axioms V2.FirstLayer.card_exists_sign_zero
#print axioms V2.FirstLayer.exists_scaled_roots_iff
#print axioms V2.FirstLayer.card_scaled_roots
#print axioms V2.FirstLayer.card_scaled_cancel
