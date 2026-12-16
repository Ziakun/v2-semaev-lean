-- SPDX-License-Identifier: Apache-2.0
/-
Local part of Oleg Ziakun's T4, revision 532d4233164158692e718aed01cecd6554fdef5f.
Modified for V2. This file selects the curve, fibre and local valuation sections
and adjusts one letI to let on line 120. See provenance/extract.json.
-/
import Mathlib
import EllipticCoverage.M1TwoTorsionSemaev.TwoTorsionChord
import EllipticCoverage.M4Semaev.SemaevBiconditional
import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Prime.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Order.IntermediateValue

-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.

Wrapper bridging TauCeti's `WeierstrassCurve.hasse_bound` to
`EllipticCoverage.M3HasseChebyshev.affPts`.
-/
namespace EllipticCoverage.M3HasseChebyshev

/-- Short Weierstrass model `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrass (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

lemma shortWeierstrass_Δ (p : ℕ) (a b : ZMod p) :
    (shortWeierstrass p a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end EllipticCoverage.M3HasseChebyshev

-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana's overnight Lean jobs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: local-brain, job ec-cov-m4-core-model-ds

Canonical fixed-model elliptic-curve objects shared by Milestone 4 waves 4C--4E.
-/
namespace EllipticCoverage.M4Core

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## Good primes and the fixed short Weierstrass model -/

/-- A prime `p` is good for the integer model `y² = x³ + A x + B` when it is odd and does not
divide the discriminant `4 A³ + 27 B²`. -/
def IsGoodPrime (A B : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2)

/-- The short Weierstrass curve `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrassMod (p : ℕ) (a b : ℤ) : WeierstrassCurve.Affine (ZMod p) :=
  M3HasseChebyshev.shortWeierstrass p (a : ZMod p) (b : ZMod p)

/-- A prime modulus is a nonzero natural, as an instance. -/
instance factPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A `Fintype` instance for the affine points, transported from the standard
`WithZero`-of-equation-subtype equivalence.  Mathlib does not provide this instance. -/
noncomputable instance instFintypePoint (p : ℕ) [NeZero p] (a b : ℤ) :
    Fintype (shortWeierstrassMod p a b).Point :=
  letI : Fintype (WithZero {xy : ZMod p × ZMod p //
      (shortWeierstrassMod p a b).Nonsingular xy.1 xy.2}) :=
    show Fintype (Option _) from inferInstance
  Fintype.ofEquiv _ (WeierstrassCurve.Affine.nonsingularPointEquiv (shortWeierstrassMod p a b)).symm

lemma shortWeierstrassMod_Δ (p : ℕ) (a b : ℤ) :
    (shortWeierstrassMod p a b).Δ =
      -16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) :=
  M3HasseChebyshev.shortWeierstrass_Δ p (a : ZMod p) (b : ZMod p)

lemma goodPrime_disc_ne_zero (A B : ℤ) (p : ℕ) (h : IsGoodPrime A B p) :
    (4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2) ≠ 0 := by
  intro hz
  have hpZ : (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) := by
    have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod p) = 0 := by
      push_cast
      simpa using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  exact h.2.2 hpZ

lemma goodPrime_Δ_ne_zero (A B : ℤ) (p : ℕ) (h : IsGoodPrime A B p) :
    (shortWeierstrassMod p A B).Δ ≠ 0 := by
  let : Fact p.Prime := ⟨h.1⟩
  rw [shortWeierstrassMod_Δ]
  refine mul_ne_zero ?_ (goodPrime_disc_ne_zero A B p h)
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
    have hp2le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp3 : 3 < p := h.2.1
    omega
  have h16 : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by ring
  rw [h16]
  exact neg_ne_zero.mpr (pow_ne_zero 4 hp2)

end EllipticCoverage.M4Core

/-! ## WeightedFibres -/
section
set_option autoImplicit false

namespace T4.Weighted

open EllipticCoverage
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Ordered affine zero sums over the given residue abscissas.
Neither point multiplicities nor ramified ordinates are discarded. -/
noncomputable def zeroLifts (A B : ℤ) (p : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → ℤ) : Finset (Fin n → (M4Core.shortWeierstrassMod p A B).Point) :=
  Finset.univ.filter fun q =>
    (∑ i, q i) = 0 ∧ ∀ i, ∃ (y : ZMod p)
      (h : (M4Core.shortWeierstrassMod p A B).Nonsingular (x i : ZMod p) y),
      q i = WeierstrassCurve.Affine.Point.some (x i : ZMod p) y h

/-- The geometric input, deliberately separate from the counting argument. -/
def V2 (A B : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], M4Core.IsGoodPrime A B p →
    ∀ (n : ℕ), 3 ≤ n → ∀ (x : Fin n → ℤ),
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    N ≠ 0 → (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs

end T4.Weighted
end

/-! ## LocalReduction -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace T4.Reduction
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

section BaseChange

variable {k k' : Type*} [Field k] [Field k'] [DecidableEq k] [DecidableEq k']

/-- Base change from a field of definition into a larger residue field, allowing
    propositional identification of the equation in the larger field. -/
theorem exists_point_embedding (f : k →+* k') (W : Affine k) (V : Affine k')
    (h : W.map f = V) :
    ∃ j : W.Point →+ V.Point, Function.Injective j ∧
      ∀ Q, (j Q).xCoord = f Q.xCoord ∧ (j Q).yCoord = f Q.yCoord := by
  subst V
  let _ : Algebra k k' := f.toAlgebra
  refine ⟨Point.baseChange (W' := W) k k', Point.map_injective (Algebra.ofId k k'), ?_⟩
  intro Q
  cases Q with
  | zero => exact ⟨(map_zero f).symm, (map_zero f).symm⟩
  | some _ _ _ => exact ⟨rfl, rfl⟩

end BaseChange

section Local

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

theorem residue_int_iff (a : v.valuationSubring) (x : ℤ) :
    residue v.valuationSubring a = (x : ResidueField v.valuationSubring) ↔
      v ((a : K) - x) < 1 := by
  rw [← map_intCast (residue v.valuationSubring), ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  change v (v.valuationSubring.subtype (a - x)) < 1 ↔ _
  rw [map_sub, map_intCast]
  rfl

theorem integral_of_mod_int {a : K} {x : ℤ} (h : v (a - x) < 1) : v a ≤ 1 := by
  have hx := (v.mem_valuationSubring_iff (x : K)).mp (intCast_mem v.valuationSubring x)
  simpa only [sub_add_cancel] using v.map_add_le h.le hx

variable [DecidableEq K] [DecidableEq (ResidueField v.valuationSubring)]
    {W : Affine K} [WeierstrassCurve.IsIntegral v.valuationSubring W]
    [(integralModel v.valuationSubring W).IsElliptic]

theorem reduction_coords {P : W.Point} (hP : P ≠ 0) (ha : v P.xCoord ≤ 1) (x y : ℤ) :
    Point.reductionHom v P ≠ 0 ∧
      ((Point.reductionHom v P).xCoord = (x : ResidueField v.valuationSubring) ↔
        v (P.xCoord - x) < 1) ∧
      ((Point.reductionHom v P).yCoord = (y : ResidueField v.valuationSubring) ↔
        v (P.yCoord - y) < 1) := by
  cases P with
  | zero => exact False.elim (hP rfl)
  | some a b hab =>
    change v a ≤ 1 at ha
    have hm : Point.some a b hab ∈ W.nonsingularReduction v := by
      rw [nonsingularReduction_eq_top]
      exact AddSubgroup.mem_top _
    have h' := (some_mem_nonsingularReduction_iff v hab ha).mp hm
    rw [Point.reductionHom_some_of_valuation_le_one v hab ha h']
    exact ⟨Point.some_ne_zero h', residue_int_iff v _ x, residue_int_iff v _ y⟩

/-- Simultaneous control of coordinates and signs under reduction. -/
theorem reduction_iff {P : W.Point}
    {R : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point}
    (hP : P ≠ 0) (hR : R ≠ 0) (x y : ℤ)
    (hx : R.xCoord = (x : ResidueField v.valuationSubring))
    (hy : R.yCoord = (y : ResidueField v.valuationSubring)) :
    ((Point.reductionHom v P = R ∨ Point.reductionHom v P = -R) ↔ v (P.xCoord - x) < 1) ∧
    (Point.reductionHom v P = R ↔ v (P.xCoord - x) < 1 ∧ v (P.yCoord - y) < 1) := by
  by_cases ha : v P.xCoord ≤ 1
  · obtain ⟨hP', hxx, hyy⟩ := reduction_coords v hP ha x y
    rw [← hx] at hxx
    rw [← hy] at hyy
    rw [← hxx, ← hyy]
    refine ⟨⟨?_, Point.eq_or_eq_neg_of_xCoord_eq hP' hR⟩, ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · rw [h]
      · rw [h, Point.xCoord_neg]
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₁, h₂⟩
      exact Point.eq_of_coords hP' hR h₁ h₂
  · have hzero := (Point.reductionHom_eq_zero_iff v P).mpr (.inr (lt_of_not_ge ha))
    have hnx : ¬v (P.xCoord - x) < 1 := fun h => ha (integral_of_mod_int v h)
    have hn : (0 : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point) ≠ -R := (neg_ne_zero.mpr hR).symm
    simp only [hzero, hnx, Ne.symm hR, hn, or_self, false_and, iff_self, and_self]

end Local

end T4.Reduction
end


/-! ## PadicReduction -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxSynthPendingDepth 5

namespace T4.Reduction

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

def model (R : Type*) [CommRing R] (A B : ℤ) : Affine R := ⟨0, 0, 0, A, B⟩

theorem model_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : ℤ) :
    (model R A B).map f = model S A B := by
  ext <;> simp [model]

theorem padic_residue_char (p : ℕ) [Fact p.Prime] :
    CharP (ResidueField (PadicAlgCl.valued p).v.valuationSubring) p := by
  let v := (PadicAlgCl.valued p).v
  have hp : p.Prime := Fact.out
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (residue v.valuationSubring) p, residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff (PadicAlgCl p) v]
  change v (v.valuationSubring.subtype (p : v.valuationSubring)) < 1
  rw [map_natCast]
  change Valued.v (p : PadicAlgCl p) < 1
  rw [PadicAlgCl.valuation_p]
  have hlt : 1 < (p : ℝ≥0) := by exact_mod_cast hp.one_lt
  exact (div_lt_one (zero_lt_one.trans hlt)).mpr hlt

theorem padic_val_lt_one (a : PadicAlgCl p) :
    (PadicAlgCl.valued p).v a < 1 ↔ ‖a‖ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  rfl

theorem exists_model_reduction {A B : ℤ} [DecidableEq (PadicAlgCl p)]
    (hg : (model (ZMod p) A B).Δ ≠ 0) :
    ∃ G : Type, ∃ _ : AddCommGroup G,
      ∃ ρ : (model (PadicAlgCl p) A B).Point →+ G,
      ∃ j : (model (ZMod p) A B).Point →+ G,
        Function.Injective j ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
          ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
          (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
            ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1) := by
  classical
  let v := (PadicAlgCl.valued p).v
  let W := model (PadicAlgCl p) A B
  let U := model (ZMod p) A B
  let _ : CharP (ResidueField v.valuationSubring) p := padic_residue_char p
  let f := ZMod.castHom (dvd_refl p) (ResidueField v.valuationSubring)
  have hmodel : (model v.valuationSubring A B).baseChange (PadicAlgCl p) = W :=
    model_map _ A B
  have hInt : WeierstrassCurve.IsIntegral v.valuationSubring W :=
    ⟨⟨_, hmodel.symm⟩⟩
  let V := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
  have hUV : U.map f = V := by
    change (model (ZMod p) A B).map f =
      (integralModel v.valuationSubring W).map (residue v.valuationSubring)
    rw [integralModel_eq_of_baseChange_eq hmodel]
    exact (model_map f A B).trans (model_map (residue v.valuationSubring) A B).symm
  have hgood : (integralModel v.valuationSubring W).IsElliptic := by
    constructor
    rw [← residue_ne_zero_iff_isUnit, ← WeierstrassCurve.map_Δ]
    change V.Δ ≠ 0
    rw [← hUV, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff f f.injective).mpr hg
  obtain ⟨j, hj, hc⟩ := exists_point_embedding f U V hUV
  refine ⟨V.Point, inferInstance, Point.reductionHom (W := W) v, j, hj, ?_⟩
  intro P Q hP hQ x hx
  have hjQ : j Q ≠ 0 := fun he => hQ (hj (he.trans (map_zero j).symm))
  have hjx : (j Q).xCoord = (x : ResidueField v.valuationSubring) := by
    rw [(hc Q).1, hx, map_intCast]
  have hjy : (j Q).yCoord = ((Q.yCoord.val : ℤ) : ResidueField v.valuationSubring) := by
    rw [(hc Q).2, Int.cast_natCast, ← map_natCast f, ZMod.natCast_zmod_val]
  have hh := reduction_iff v hP hjQ x (Q.yCoord.val : ℤ) hjx hjy
  rw [Int.cast_natCast] at hh
  rw [← padic_val_lt_one, ← padic_val_lt_one]
  exact hh

end T4.Reduction
end


/-! ## SignedSeparation -/
section
/-! Finite avoidance for independent choices of signed sums.

All labels are kept, including signs on points reducing to two-torsion.
The avoidance and injectivity arguments take place before reduction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Separation

section Group

variable {E : Type*} [AddCommGroup E] {n : ℕ}

def signedSum (P : Fin n → E) (s : Fin n → Bool) : E :=
  ∑ i, if s i then P i else -P i

theorem finite_double_fibre (h2 : {P : E | P + P = 0}.Finite) (a : E) :
    {P : E | P + P = a}.Finite := by
  by_cases h : ∃ Q : E, Q + Q = a
  · obtain ⟨Q, hQ⟩ := h
    apply (h2.image (fun P => P + Q)).subset
    intro P hP
    refine ⟨P - Q, ?_, sub_add_cancel P Q⟩
    change P + P = a at hP
    change P - Q + (P - Q) = 0
    rw [show P - Q + (P - Q) = P + P - (Q + Q) by abel, hP, hQ, sub_self]
  · exact Set.finite_empty.subset fun P hP => False.elim (h ⟨P, hP⟩)

theorem signedSum_cons (x : E) (P : Fin n → E) (s : Fin (n+1) → Bool) :
    signedSum (Fin.cons x P) s =
      (if s 0 then x else -x) + signedSum P (fun i => s i.succ) := by
  simp only [signedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The possible first points causing an intersection of the two translates
    of the already constructed finite set lie in finitely many fibres of doubling. -/
theorem choose_separating_point (h2 : {P : E | P + P = 0}.Finite)
    (A : Set E) (hA : A.Infinite) (P : Fin n → E) :
    ∃ x ∈ A, ∀ s t : Fin n → Bool, x + signedSum P s ≠ -x + signedSum P t := by
  let bad := ⋃ s : Fin n → Bool, ⋃ t : Fin n → Bool,
    {x : E | x + x = signedSum P t - signedSum P s}
  have hbad : bad.Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => finite_double_fibre h2 _
  obtain ⟨x, hx, hx'⟩ := (hA.sdiff hbad).nonempty
  refine ⟨x, hx, ?_⟩
  intro s t h
  apply hx'
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨t, ?_⟩⟩
  change x + x = signedSum P t - signedSum P s
  calc
    x + x = x + (x + signedSum P s) - signedSum P s := by abel
    _ = signedSum P t - signedSum P s := by rw [h]; abel

/-- Infinite choice sets may be different, overlap or coincide. -/
theorem exists_separated (h2 : {P : E | P + P = 0}.Finite)
    (A : Fin n → Set E) (hA : ∀ i, (A i).Infinite) :
    ∃ P : Fin n → E, (∀ i, P i ∈ A i) ∧ Function.Injective (signedSum P) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨P, hP, hi⟩ := ih (fun i => A i.succ) (fun i => hA i.succ)
    obtain ⟨x, hx, hsep⟩ := choose_separating_point h2 (A 0) (hA 0) P
    refine ⟨Fin.cons x P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx
      | succ i => simpa only [Fin.cons_succ] using hP i
    intro s t h
    rw [signedSum_cons, signedSum_cons] at h
    have hz : s 0 = t 0 := by
      cases hs : s 0 <;> cases ht : t 0
      · rfl
      · exact False.elim (hsep (fun i => t i.succ) (fun i => s i.succ)
          (by simpa [hs, ht] using h.symm))
      · exact False.elim (hsep (fun i => s i.succ) (fun i => t i.succ)
          (by simpa [hs, ht] using h))
      · rfl
    rw [hz] at h
    have htail := hi (add_left_cancel h)
    funext i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact congrFun htail i

theorem signedSum_flip (P : Fin n → E) (s : Fin n → Bool) :
    signedSum P (fun i => !(s i)) = -signedSum P s := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases hs : s i <;> simp [hs]

theorem signedSum_ne_zero {P : Fin (n+1) → E} (hP : Function.Injective (signedSum P))
    (s : Fin (n+1) → Bool) : signedSum P s ≠ 0 := by
  intro h
  have hf : signedSum P (fun i => !(s i)) = signedSum P s := by
    rw [signedSum_flip, h, neg_zero]
  have hz := congrFun (hP hf) 0
  change (!(s 0)) = s 0 at hz
  cases hs : s 0 <;> simp [hs] at hz

theorem eq_of_eq_or_neg {P : Fin (n+1) → E} (hP : Function.Injective (signedSum P))
    {s t : Fin (n+1) → Bool} (hs : s 0 = true) (ht : t 0 = true)
    (h : signedSum P s = signedSum P t ∨ signedSum P s = -signedSum P t) : s = t := by
  rcases h with h | h
  · exact hP h
  rw [← signedSum_flip] at h
  have hz := congrFun (hP h) 0
  simp [hs, ht] at hz

end Group

section Curve

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

/-- The missing coordinate of the neutral point is distinguished from the field element 0. -/
def xOpt : W.Point → Option F
  | .zero => none
  | .some x _ _ => some x

theorem xOpt_eq_iff (P Q : W.Point) : xOpt P = xOpt Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => cases Q <;> simp [xOpt, WeierstrassCurve.Affine.Point.neg_def,
      WeierstrassCurve.Affine.Point.neg]
  | some x y h =>
    cases Q with
    | zero => simp [xOpt, WeierstrassCurve.Affine.Point.neg_def,
        WeierstrassCurve.Affine.Point.neg]
    | some u v k =>
      rw [xOpt, xOpt, Option.some.injEq]
      exact WeierstrassCurve.Affine.Point.X_eq_iff

variable [DecidableEq F]

/-- Finite two-torsion for the full nonsingular affine group of a Weierstrass curve. -/
theorem finite_two_torsion [NeZero (2 : F)] (W : WeierstrassCurve.Affine F) :
    {P : W.Point | P + P = 0}.Finite := by
  have hpoly : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro h
    have hc := Cubic.coeff_eq_a (P := W.twoTorsionPolynomial)
    rw [h, Polynomial.coeff_zero] at hc
    change (0 : F) = 4 at hc
    exact (mul_ne_zero (NeZero.ne (2 : F)) (NeZero.ne (2 : F)))
      (by rw [show (2 : F) * 2 = 4 by norm_num, ← hc])
  have hfin := ((Polynomial.finite_setOfPred_isRoot hpoly).image Option.some).insert none
  refine Set.Finite.of_injOn (f := xOpt) ?_ ?_ hfin
  · intro P hP
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h =>
      exact Set.mem_insert_of_mem _ ⟨x,
        WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hP, rfl⟩
  · intro P _ Q hQ hx
    change Q + Q = 0 at hQ
    exact ((xOpt_eq_iff P Q).mp hx).elim id
      fun h => h.trans (eq_neg_of_add_eq_zero_left hQ).symm

theorem exists_separated_points [NeZero (2 : F)] {n : ℕ}
    (A : Fin n → Set W.Point) (hA : ∀ i, (A i).Infinite) :
    ∃ P : Fin n → W.Point, (∀ i, P i ∈ A i) ∧ Function.Injective (signedSum P) :=
  exists_separated (finite_two_torsion W) A hA

theorem signedSum_xOpt_injOn {n : ℕ} {P : Fin (n+1) → W.Point}
    (hP : Function.Injective (signedSum P)) :
    Set.InjOn (fun s => xOpt (signedSum P s)) {s : Fin (n+1) → Bool | s 0 = true} := by
  intro s hs t ht h
  exact eq_of_eq_or_neg hP hs ht ((xOpt_eq_iff _ _).mp h)

end Curve

end T4.Separation
end


/-! ## AffineExistence -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Reduction

open EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev
open WeierstrassCurve.Affine

theorem short_discriminant_ne_zero {F : Type*} [Field F] [CharZero F]
    {A B : ℤ} {p : ℕ} (hg : M4Core.IsGoodPrime A B p) :
    (shortWeierstrass (A : F) (B : F)).Δ ≠ 0 := by
  have h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun he =>
    hg.2.2 (by rw [he]; exact dvd_zero _)
  have hF : 4 * (A : F) ^ 3 + 27 * (B : F) ^ 2 ≠ 0 := by exact_mod_cast h
  have hd : (shortWeierstrass (A : F) (B : F)).Δ =
      -16 * (4 * (A : F) ^ 3 + 27 * (B : F) ^ 2) := by
    simp [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hd]
  exact mul_ne_zero (by norm_num) hF

theorem exists_affine_point {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {A B : ℤ} {p : ℕ} (hg : M4Core.IsGoodPrime A B p) (x : F) :
    ∃ P : (shortWeierstrass (A : F) (B : F)).Point,
      P ≠ 0 ∧ P.xCoord = x ∧ T4.Separation.xOpt P = some x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + (A : F) * x + B) zero_lt_two
  have hxy : (shortWeierstrass (A : F) (B : F)).Nonsingular x y :=
    (equation_iff_nonsingular_of_Δ_ne_zero (short_discriminant_ne_zero hg)).mp
      ((shortWeierstrass_equation _ _ _ _).mpr hy)
  exact ⟨.some x y hxy, Point.some_ne_zero hxy, rfl, rfl⟩

end T4.Reduction
end


/-! ## GoodReduction -/
section
/-! Reduction of the fixed short Weierstrass model over the algebraic closure of ℚₚ.
The target may be larger than the group of points over the prime field.
The embedding of the latter is injective, also at the self-opposite points. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Reduction

open EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev

theorem exists_reduction {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) :
    ∃ G : Type, ∃ _ : AddCommGroup G,
      ∃ ρ : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point →+ G,
      ∃ j : (M4Core.shortWeierstrassMod p A B).Point →+ G,
        Function.Injective j ∧ ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
          ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
          (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
            ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1) :=
  exists_model_reduction (A := A) (B := B) (p := p) (M4Core.goodPrime_Δ_ne_zero A B p hg)

end T4.Reduction
end


/-! ## OrbitNorm -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Orbit

theorem norm_conj {p : ℕ} [Fact p.Prime] (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (u : PadicAlgCl p) : ‖σ u‖ = ‖u‖ := by
  simpa only [PadicAlgCl.spectralNorm_eq] using (spectralNorm_eq_of_equiv σ u).symm

/-- A bound on the set of conjugates controls how close to one the
norm of a topologically nilpotent algebraic element can be. -/
theorem norm_pow_le {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p}
    (hu : ‖u‖ < 1) (s : Finset (PadicAlgCl p))
    (hs : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u ∈ s)
    {d : ℕ} (hd : s.card ≤ d) : ‖u‖ ^ d ≤ (p : ℝ)⁻¹ := by
  classical
  let t := s.filter fun y => ∃ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u = y
  have hmem : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ u ∈ t :=
    fun σ => Finset.mem_filter.mpr ⟨hs σ, σ, rfl⟩
  have hne : t.Nonempty := ⟨_, hmem 1⟩
  have hsize : t.card ≤ d := le_trans (Finset.card_filter_le _ _) hd
  have hfix : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ (∏ y ∈ t, y) = ∏ y ∈ t, y := by
    intro σ
    have himg : t.image σ = t := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hx).2
        exact hmem (τ.trans σ)
      · intro hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_image.mpr ⟨_, hmem (τ.trans σ.symm), σ.apply_symm_apply (τ u)⟩
    rw [map_prod]
    have hprod := Finset.prod_image (s := t) (f := fun y : PadicAlgCl p => y) σ.injective.injOn
    rw [himg] at hprod
    exact hprod.symm
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ_[p]) (∏ y ∈ t, y)).mpr hfix
  have heq : ‖x‖ = ‖u‖ ^ t.card := by
    calc
      ‖x‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ := (PadicAlgCl.norm_extends p x).symm
      _ = ∏ y ∈ t, ‖y‖ := by rw [hx, norm_prod]
      _ = ∏ _y ∈ t, ‖u‖ := by
        refine Finset.prod_congr rfl ?_
        intro y hy
        obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact norm_conj τ u
      _ = ‖u‖ ^ t.card := Finset.prod_const _
  have hlt : ‖x‖ < 1 := heq ▸ pow_lt_one₀ (norm_nonneg _) hu (Finset.card_pos.mpr hne).ne'
  have hbound : ‖x‖ ≤ (p : ℝ)⁻¹ := by
    rw [← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using hlt
  rw [heq] at hbound
  exact (pow_le_pow_of_le_one (norm_nonneg _) hu.le hsize).trans hbound

end T4.Orbit
end


/-! ## LiftChoice -/
section
/-!
Choose integer perturbations in an arbitrarily deep congruence class.
There is no requirement that an ordinate be nonzero in the residue field.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace T4.Lift
open EllipticCoverage M1TwoTorsionSemaev
open T4.Separation WeierstrassCurve.Affine
open scoped Classical
variable {A B : ℤ} {p : ℕ} [hp : Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type} [AddCommGroup G]

noncomputable abbrev Curve (p : ℕ) [Fact p.Prime] (A B : ℤ) :=
  shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)

abbrev ModCurve (p : ℕ) (A B : ℤ) := M4Core.shortWeierstrassMod p A B

def Reduces (ρ : (Curve p A B).Point →+ G) (j : (ModCurve p A B).Point →+ G) : Prop :=
  ∀ P Q, P ≠ 0 → Q ≠ 0 → ∀ x : ℤ, Q.xCoord = (x : ZMod p) →
    ((ρ P = j Q ∨ ρ P = -j Q) ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1) ∧
    (ρ P = j Q ↔ ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 ∧
      ‖P.yCoord - (Q.yCoord.val : PadicAlgCl p)‖ < 1)

variable {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}

theorem xOpt_some {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P : W.Point} {x : K} :
    xOpt P = some x ↔ P ≠ 0 ∧ P.xCoord = x := by
  cases P with
  | zero => simp [xOpt, ← Point.zero_def]
  | some a b h => simp [xOpt, Point.some_ne_zero]

theorem choose_one (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    (Q : (ModCurve p A B).Point) (x y : ℤ) (hQ : xOpt Q = some (x : ZMod p))
    (hy : (p : ℤ) ∣ y - x) :
    ∃ P : (Curve p A B).Point, xOpt P = some (y : PadicAlgCl p) ∧ ρ P = j Q := by
  obtain ⟨P, hP, hx, hop⟩ := Reduction.exists_affine_point hg (y : PadicAlgCl p)
  obtain ⟨hQ0,hQx⟩ := xOpt_some.mp hQ
  have hs : ‖P.xCoord - (x : PadicAlgCl p)‖ < 1 := by
    rw [hx, ← Int.cast_sub, ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_intCast_lt_one_iff]
    exact hy
  rcases (hr P Q hP hQ0 x hQx).1.mpr hs with h | h
  · exact ⟨P, hop, h⟩
  · exact ⟨-P, xOpt_some.mpr ⟨neg_ne_zero.mpr hP, by rw [Point.xCoord_neg, hx]⟩,
      by rw [map_neg, h, neg_neg]⟩

theorem infinite_choices (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    (Q : (ModCurve p A B).Point) (x : ℤ) (hQ : xOpt Q = some (x : ZMod p))
    (k : ℕ) :
    {P : (Curve p A B).Point | ∃ y : ℤ, y ≡ x [ZMOD (p : ℤ) ^ (k+1)] ∧
      xOpt P = some (y : PadicAlgCl p) ∧ ρ P = j Q}.Infinite := by
  let f : ℤ → ℤ := fun t => x + (p : ℤ) ^ (k+1) * t
  have h (t : ℤ) : (p : ℤ) ^ (k+1) ∣ f t - x :=
    ⟨t, by simp [f]⟩
  choose P hP hrP using fun t : ℤ =>
    choose_one hg hr Q x (f t) hQ ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans (h t))
  have hinj : Function.Injective P := by
    intro s t hst
    have he : (f s : PadicAlgCl p) = (f t : PadicAlgCl p) :=
      Option.some.inj (by rw [← hP s, ← hP t, hst])
    have he' : f s = f t := Int.cast_injective he
    have hne : (p : ℤ) ^ (k+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    exact mul_left_cancel₀ hne (add_left_cancel he')
  exact Set.infinite_of_injective_forall_mem hinj fun t =>
    ⟨f t, (Int.modEq_iff_dvd.mpr (h t)).symm, hP t, hrP t⟩

theorem choose_lifts (hg : M4Core.IsGoodPrime A B p) (hr : Reduces ρ j)
    {n : ℕ} (Q : Fin n → (ModCurve p A B).Point) (x : Fin n → ℤ)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (k : ℕ) :
    ∃ (P : Fin n → (Curve p A B).Point) (y : Fin n → ℤ),
      (∀ i, y i ≡ x i [ZMOD (p : ℤ) ^ (k+1)]) ∧
      (∀ i, xOpt (P i) = some (y i : PadicAlgCl p)) ∧
      (∀ i, ρ (P i) = j (Q i)) ∧ Function.Injective (signedSum P) := by
  obtain ⟨P,hP,hi⟩ := exists_separated_points _
    (fun i => infinite_choices hg hr (Q i) (x i) (hQ i) k)
  simp only [Set.mem_ofPred_eq] at hP
  choose y hy hx hr' using hP
  exact ⟨P,y,hy,hx,hr',hi⟩

end T4.Lift
end


/-! ## SignFibres -/
section
/-!
Counting signs above zero-sum tuples. The leading coordinate of the full tuple is
determined by all other coordinates. It contributes no stabilizer factor, even
when its two possible values coincide. No finiteness assumption on the group.
-/

set_option autoImplicit false

namespace T4.Signs

open Finset
open scoped Classical
noncomputable section

variable {ι E : Type*} [AddCommGroup E]

def signed (Q : ι → E) (σ : ι → Bool) (i : ι) : E := if σ i then Q i else -Q i

def opposite (σ : ι → Bool) (i : ι) : Bool := !(σ i)

theorem opposite_opposite (σ : ι → Bool) : opposite (opposite σ) = σ := by
  funext i
  simp [opposite]

theorem signed_opposite (Q : ι → E) (σ : ι → Bool) (i : ι) :
    signed Q (opposite σ) i = -signed Q σ i := by
  cases h : σ i <;> simp [signed, opposite, h]

variable [Fintype ι]

theorem sum_opposite (Q : ι → E) (σ : ι → Bool) :
    (∑ i, signed Q (opposite σ) i) = -(∑ i, signed Q σ i) := by
  simp only [signed_opposite, Finset.sum_neg_distrib]

/-- Number of positions fixed by negation, excluding the completion coordinate. -/
def z (Q : ι → E) : ℕ := (univ.filter fun i => Q i = -Q i).card

/-- All actual tuples admitting a zero-sum completion by a point above the last abscissa. -/
def tuples (Q : ι → E) (L : E) : Finset (ι → E) :=
  (Fintype.piFinset fun i => ({Q i, -Q i} : Finset E)).filter fun P =>
    (∑ i, P i) = L ∨ (∑ i, P i) = -L

theorem mem_tuples {Q : ι → E} {L : E} {P : ι → E} :
    P ∈ tuples Q L ↔
      (∀ i, P i = Q i ∨ P i = -Q i) ∧ ((∑ i, P i) = L ∨ (∑ i, P i) = -L) := by
  simp only [tuples, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton]

/-- Sign labels before quotienting by the simultaneous change of every sign. -/
def labels (Q : ι → E) (L : E) : Finset (ι → Bool) :=
  univ.filter fun σ => (∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L

theorem mem_labels {Q : ι → E} {L : E} {σ : ι → Bool} :
    σ ∈ labels Q L ↔ ((∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L) := by
  simp only [labels, mem_filter, mem_univ, true_and]

def reps (Q : ι → E) (L : E) (j : ι) : Finset (ι → Bool) :=
  (labels Q L).filter fun σ => σ j = true

theorem mem_reps {Q : ι → E} {L : E} {j : ι} {σ : ι → Bool} :
    σ ∈ reps Q L j ↔
      σ j = true ∧ ((∑ i, signed Q σ i) = L ∨ (∑ i, signed Q σ i) = -L) := by
  rw [reps, mem_filter, mem_labels, and_comm]

theorem opposite_mem {Q : ι → E} {L : E} {σ : ι → Bool} (h : σ ∈ labels Q L) :
    opposite σ ∈ labels Q L := by
  rw [mem_labels, sum_opposite]
  rcases mem_labels.mp h with h' | h'
  · exact Or.inr (congrArg Neg.neg h')
  · exact Or.inl (by rw [h', neg_neg])

theorem two_mul_card_reps (Q : ι → E) (L : E) (j : ι) :
    2 * (reps Q L j).card = (labels Q L).card := by
  have h : (reps Q L j).card = ((labels Q L).filter fun σ => ¬σ j = true).card := by
    refine card_bij' (fun σ _ => opposite σ) (fun σ _ => opposite σ) ?_ ?_
      (fun σ _ => opposite_opposite σ) (fun σ _ => opposite_opposite σ)
    · intro σ hσ
      obtain ⟨ha, hb⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨opposite_mem ha, by simp [opposite, hb]⟩
    · intro σ hσ
      obtain ⟨ha, hb⟩ := mem_filter.mp hσ
      exact mem_filter.mpr ⟨opposite_mem ha, by simp [opposite, hb]⟩
  rw [two_mul]
  exact (congrArg ((reps Q L j).card + ·) h).trans
    (card_filter_add_card_filter_not (s := labels Q L) (fun σ => σ j = true))

private theorem local_card (q p : E) (hp : p = q ∨ p = -q) :
    (univ.filter fun b : Bool => (if b then q else -q) = p).card =
      if q = -q then 2 else 1 := by
  by_cases h : q = -q
  · have hh : p = q := hp.elim id (fun he => he.trans h.symm)
    rw [ite_eq_left h, hh]
    simp [h.symm]
  · rw [ite_eq_right h]
    rcases hp with hp | hp
    · rw [hp]
      have hs : (univ.filter fun b : Bool => (if b then q else -q) = q) = {true} := by
        ext b
        cases b <;> simp [Ne.symm h]
      rw [hs, card_singleton]
    · rw [hp]
      have hs : (univ.filter fun b : Bool => (if b then q else -q) = -q) = {false} := by
        ext b
        cases b <;> simp [h]
      rw [hs, card_singleton]

/-- The label fibre has two independent choices precisely at self-opposite coordinates. -/
theorem label_fibre_card {Q : ι → E} {L : E} {P : ι → E} (hP : P ∈ tuples Q L) :
    ((labels Q L).filter fun σ => signed Q σ = P).card = 2 ^ z Q := by
  let C : ι → Finset Bool := fun i => univ.filter fun b =>
    (if b then Q i else -Q i) = P i
  have hf : ((labels Q L).filter fun σ => signed Q σ = P) = Fintype.piFinset C := by
    ext σ
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h i
      exact mem_filter.mpr ⟨mem_univ _, congrFun h.2 i⟩
    · intro h
      have he : signed Q σ = P := funext fun i => (mem_filter.mp (h i)).2
      refine ⟨mem_labels.mpr ?_, he⟩
      rw [he]
      exact (mem_tuples.mp hP).2
  rw [hf, Fintype.card_piFinset]
  calc
    _ = ∏ i, (if Q i = -Q i then 2 else 1 : ℕ) :=
      Finset.prod_congr rfl fun i _ => local_card _ _ ((mem_tuples.mp hP).1 i)
    _ = 2 ^ z Q := by
      rw [← Finset.prod_filter, Finset.prod_const]
      rfl

theorem sign_count (Q : ι → E) (L : E) (j : ι) :
    2 * (reps Q L j).card = 2 ^ z Q * (tuples Q L).card := by
  have h : Set.MapsTo (signed Q) ↑(labels Q L) ↑(tuples Q L) := by
    intro σ hσ
    refine mem_tuples.mpr ⟨?_, mem_labels.mp hσ⟩
    intro i
    cases hsi : σ i <;> simp [signed, hsi]
  rw [two_mul_card_reps, card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _P ∈ tuples Q L, 2 ^ z Q :=
      Finset.sum_congr rfl fun _ hP => label_fibre_card hP
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

variable {n : ℕ}

def complete (P : Fin n → E) : Fin (n+1) → E := Fin.cons (-(∑ i, P i)) P

theorem complete_injective : Function.Injective (complete (n := n) (E := E)) := by
  intro P P' h
  funext i
  simpa only [complete, Fin.cons_succ] using congrFun h i.succ

def fullTuples (Q : Fin n → E) (L : E) : Finset (Fin (n+1) → E) :=
  (tuples Q L).image complete

theorem mem_fullTuples {Q : Fin n → E} {L : E} {P : Fin (n+1) → E} :
    P ∈ fullTuples Q L ↔
      ((P 0 = L ∨ P 0 = -L) ∧ (∀ i : Fin n, P i.succ = Q i ∨ P i.succ = -Q i)) ∧
        (∑ i, P i) = 0 := by
  rw [fullTuples, mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨ht, hs⟩ := mem_tuples.mp hT
    simp only [complete, Fin.cons_zero, Fin.cons_succ, Fin.sum_cons, neg_add_cancel]
    refine ⟨⟨?_, ht⟩, trivial⟩
    rcases hs with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  · rintro ⟨⟨hl, ht⟩, hs⟩
    rw [Fin.sum_univ_succ] at hs
    have he : P 0 = -(∑ i : Fin n, P i.succ) := eq_neg_of_add_eq_zero_left hs
    have he' : (∑ i : Fin n, P i.succ) = -P 0 := by rw [he, neg_neg]
    refine ⟨fun i => P i.succ, mem_tuples.mpr ⟨ht, ?_⟩, ?_⟩
    · rw [he']
      rcases hl with h | h
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl (by rw [h, neg_neg])
    · funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa only [complete, Fin.cons_zero] using he.symm
      · simp only [complete, Fin.cons_succ]

theorem sign_count_full (Q : Fin n → E) (L : E) (j : Fin n) :
    2 * (reps Q L j).card = 2 ^ z Q * (fullTuples Q L).card := by
  rw [fullTuples, card_image_of_injective _ complete_injective, sign_count]

end
end T4.Signs
end


/-! ## ConjPoint -/
section
/-! Coordinatewise conjugation and the orbit bound for signed sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Orbit
open WeierstrassCurve WeierstrassCurve.Affine
open EllipticCoverage.M1TwoTorsionSemaev T4.Signs T4.Separation

section Conjugation

variable {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]

private theorem pointMap_of_baseChange {k K : Type*} [Field k] [Field K] [Algebra k K]
    [DecidableEq K] (U : Affine k) (W : Affine K) (h : U⁄K = W) (f : K →ₐ[k] K) :
    ∃ φ : W.Point →+ W.Point, Function.Injective φ ∧
      ∀ P, (φ P).xCoord = f P.xCoord ∧ (φ P).yCoord = f P.yCoord := by
  subst W
  exact ⟨Point.map (W' := U) f, Point.map_injective f, fun P =>
    ⟨Point.xCoord_map f P, Point.yCoord_map f P⟩⟩

private theorem exists_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
    ∃ φ : W.Point →+ W.Point, Function.Injective φ ∧
      ∀ P, (φ P).xCoord = σ P.xCoord ∧ (φ P).yCoord = σ P.yCoord := by
  let U := shortWeierstrass (A : ℚ_[p]) (B : ℚ_[p])
  have h : U⁄(PadicAlgCl p) = shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p) := by
    simp [U, shortWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  exact pointMap_of_baseChange U _ h σ.toAlgHom

noncomputable def conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
    W.Point →+ W.Point :=
  (exists_conjPoint A B σ).choose

theorem conjPoint_injective (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    Function.Injective (conjPoint A B σ) :=
  (exists_conjPoint A B σ).choose_spec.1

theorem xCoord_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (P : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point) :
    (conjPoint A B σ P).xCoord = σ P.xCoord :=
  ((exists_conjPoint A B σ).choose_spec.2 P).1

theorem yCoord_conjPoint (A B : ℤ) (σ : Gal((PadicAlgCl p)/ℚ_[p]))
    (P : (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point) :
    (conjPoint A B σ P).yCoord = σ P.yCoord :=
  ((exists_conjPoint A B σ).choose_spec.2 P).2

end Conjugation

theorem map_signedSum {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (f : G →+ H) (P : Fin n → G) (s : Fin n → Bool) :
    f (signedSum P s) = signedSum (fun i => f (P i)) s := by
  rw [signedSum, signedSum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases s i <;> simp

theorem exists_conjugate_set {p n : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type*} [AddCommGroup G] {Q : Fin n → G} {A B : ℤ}
    {P : Fin n → (shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)).Point}
    (hfix : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), ∀ i,
      conjPoint A B σ (P i) = P i ∨
        (conjPoint A B σ (P i) = -P i ∧ Q i = -Q i))
    (s : Fin n → Bool) (x₀ : ℤ) :
    ∃ S : Finset (PadicAlgCl p),
      (∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), σ ((signedSum P s).xCoord - (x₀ : PadicAlgCl p)) ∈ S) ∧
      S.card ≤ 2 ^ z Q := by
  classical
  let W := shortWeierstrass (A : PadicAlgCl p) (B : PadicAlgCl p)
  let choices : Fin n → Finset W.Point := fun i =>
    if Q i = -Q i then {P i, -P i} else {P i}
  let g : (Fin n → W.Point) → PadicAlgCl p := fun T => (signedSum T s).xCoord - x₀
  refine ⟨(Fintype.piFinset choices).image g, ?_, ?_⟩
  · intro σ
    refine Finset.mem_image.mpr ⟨fun i => conjPoint A B σ (P i), ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      rcases hfix σ i with h | ⟨h, hi⟩
      · rw [h]
        unfold choices
        split <;> simp
      · rw [h]
        unfold choices
        rw [ite_eq_left hi]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · unfold g
      rw [map_sub, map_intCast, ← xCoord_conjPoint, map_signedSum]
  · refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, (if Q i = -Q i then 2 else 1 : ℕ) := by
        refine Finset.prod_le_prod ?_
        intro i _
        unfold choices
        split
        · exact Finset.card_le_two
        · exact (Finset.card_singleton _).le
      _ = 2 ^ z Q := by rw [← Finset.prod_filter, Finset.prod_const]; rfl

end T4.Orbit
end


/-! ## ConjugateLifts -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace T4.Lift
open T4.Separation T4.Signs T4.Orbit WeierstrassCurve.Affine
variable {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    {G : Type} [AddCommGroup G]
    {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}

/-- Conjugation preserves reduction at an affine point whose reduction is
rational over the prime field. It can change the sign only at two-torsion. -/
theorem conjugate_lift (hr : Reduces ρ j) (hj : Function.Injective j)
    {P : (Curve p A B).Point} {Q : (ModCurve p A B).Point}
    {x y : ℤ} (hQ : xOpt Q = some (x : ZMod p))
    (hP : xOpt P = some (y : PadicAlgCl p)) (hrP : ρ P = j Q)
    (σ : Gal((PadicAlgCl p)/ℚ_[p])) :
    conjPoint A B σ P = P ∨ (conjPoint A B σ P = -P ∧ Q = -Q) := by
  obtain ⟨hQ0,hQx⟩ := xOpt_some.mp hQ
  obtain ⟨hP0,hPx⟩ := xOpt_some.mp hP
  have hn : conjPoint A B σ P ≠ 0 := fun h =>
    hP0 (conjPoint_injective A B σ (h.trans (map_zero _).symm))
  have hx : (conjPoint A B σ P).xCoord = P.xCoord := by
    rw [xCoord_conjPoint, hPx, map_intCast]
  rcases Point.eq_or_eq_neg_of_xCoord_eq hn hP0 hx with h | h
  · exact Or.inl h
  refine Or.inr ⟨h,hj ?_⟩
  obtain ⟨h1,h2⟩ := (hr P Q hP0 hQ0 x hQx).2.mp hrP
  have h' : ρ (conjPoint A B σ P) = j Q := by
    apply (hr _ Q hn hQ0 x hQx).2.mpr
    rw [hx, yCoord_conjPoint, ← map_natCast σ, ← map_sub, norm_conj]
    exact ⟨h1,h2⟩
  rw [h, map_neg, hrP] at h'
  rw [map_neg]
  exact h'.symm

theorem close_at_label {n : ℕ} (hr : Reduces ρ j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x₀ : ℤ} (hL : xOpt L = some (x₀ : ZMod p))
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) :
    ‖(signedSum P s).xCoord - (x₀ : PadicAlgCl p)‖ < 1 := by
  obtain ⟨hL0,hLx⟩ := xOpt_some.mp hL
  apply (hr _ _ (signedSum_ne_zero hi s) hL0 x₀ hLx).1.mp
  have he : ρ (signedSum P s) = j (∑ i, signed Q s i) := by
    simp only [signedSum, signed, map_sum, apply_ite ρ, apply_ite j, map_neg, hrP]
  rw [he]
  rcases (mem_reps.mp hs).2 with h | h
  · exact Or.inl (congrArg j h)
  · exact Or.inr (by rw [h,map_neg])

theorem bound_at_label {n : ℕ} (hr : Reduces ρ j) (hj : Function.Injective j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x₀ : ℤ} (hL : xOpt L = some (x₀ : ZMod p))
    {x y : Fin (n+1) → ℤ} (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p))
    (hP : ∀ i, xOpt (P i) = some (y i : PadicAlgCl p))
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) :
    ‖(signedSum P s).xCoord - (x₀ : PadicAlgCl p)‖ ^ (2 ^ z Q : ℕ) ≤ (p : ℝ)⁻¹ := by
  obtain ⟨S, hS, hcard⟩ := exists_conjugate_set (P := P) (Q := Q) (A := A) (B := B)
    (fun σ i => conjugate_lift hr hj (hQ i) (hP i) (hrP i) σ) s x₀
  exact norm_pow_le (close_at_label hr hL hrP hi hs) S hS hcard

end T4.Lift
end


/-! ## ValuationAlgebra -/
section
/-
Elementary algebraic pieces for V2.
Numerical cancellation will be used by the root bound in the valuation ring.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.ValuationAlgebra

open scoped BigOperators

/-- A finite collection of pairwise nondividing prime elements, each dividing F,
has product dividing F. No UFD hypothesis is needed. -/
theorem product_primes_dvd
    {R ι : Type*} [CommMonoidWithZero R]
    (s : Finset ι) (h : ι → R) (F : R)
    (hprime : ∀ i ∈ s, Prime (h i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ h i ∣ h j)
    (hdivide : ∀ i ∈ s, h i ∣ F) :
    (∏ i ∈ s, h i) ∣ F := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨G, hFG⟩ := hdivide a (Finset.mem_insert_self a s)
    have hp : ∀ i ∈ s, Prime (h i) := by
      intro i hi
      exact hprime i (Finset.mem_insert_of_mem hi)
    have hpa : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ h i ∣ h j := by
      intro i hi j hj hij
      exact hpair i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    have hdG : ∀ i ∈ s, h i ∣ G := by
      intro i hi
      have hd : h i ∣ h a * G := by
        rw [← hFG]
        exact hdivide i (Finset.mem_insert_of_mem hi)
      rcases (hp i hi).dvd_or_dvd hd with hia | hiG
      · have hne : i ≠ a := by
          intro heq
          subst i
          exact ha hi
        exact False.elim (hpair i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) hne hia)
      · exact hiG
    obtain ⟨C, hGC⟩ := ih G hp hpa hdG
    refine ⟨C, ?_⟩
    rw [Finset.prod_insert ha, hFG, hGC, mul_assoc]

/-- Numeric cancellation valid also when the number of zero ordinates is zero.
No division or 2^(z-1) is used, avoiding a natural-subtraction boundary case. -/
theorem lift_count_le_twice_valuation
    (z R e v : ℕ)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : 2 ^ z * R ≤ 2 * e * v) :
    R ≤ 2 * v := by
  have hpow : 0 < (2 : ℕ) ^ z := pow_pos (by decide) z
  have hscaled : 2 ^ z * R ≤ 2 ^ z * (2 * v) := by
    calc
      2 ^ z * R ≤ 2 * e * v := hvaluation
      _ ≤ 2 * (2 ^ z) * v :=
        Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 hdegree)
      _ = 2 ^ z * (2 * v) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled hpow

/-- The arithmetic endpoint of the sign-label/ramification argument.
The local geometric and valuation facts remain explicit hypotheses. -/
theorem sign_orbit_ramification_bound
    (z R T e v : ℕ)
    (hlabels : 2 * T = 2 ^ z * R)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : T ≤ e * v) :
    R ≤ 2 * v := by
  apply lift_count_le_twice_valuation z R e v hdegree
  calc
    2 ^ z * R = 2 * T := hlabels.symm
    _ ≤ 2 * (e * v) := Nat.mul_le_mul_left 2 hvaluation
    _ = 2 * e * v := by ring





end IntervalSums.ValuationAlgebra
end


/-! ## RootMultiplicityBridge -/
section
/-
  T4 / V2: an arithmetic bridge using distinct univariate roots.
  Compiled with Lean 4.35.0. The p-adic application is in PadicRootBound.
  No extra axiom or admitted proof is declared. The second lemma receives its inputs
  from the sections PadicRootBound and EllipticV2.
-/


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalSums.RootMultiplicityBridge

open Polynomial

/-- In a domain, T distinct roots of F congruent to x modulo π force
    π^T to divide F(x). No UFD, local scheme or separability assumption. -/
theorem pow_dvd_eval_of_distinct_roots
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (r : ι → R) (F : Polynomial R) (x π : R)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval (r i) = 0)
    (hcongr : ∀ i ∈ s, π ∣ x - r i) :
    π ^ s.card ∣ F.eval x := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    have hRa : F.IsRoot (r a) := hroot a (Finset.mem_insert_self a s)
    obtain ⟨G, hFG⟩ := Polynomial.dvd_iff_isRoot.mpr hRa
    have hinj' : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j := by
      intro i hi j hj hij
      exact hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hroot' : ∀ i ∈ s, G.eval (r i) = 0 := by
      intro i hi
      have hh := hroot i (Finset.mem_insert_of_mem hi)
      rw [hFG, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hh
      have hne : r i ≠ r a := by
        intro heq
        have hia := hinj i (Finset.mem_insert_of_mem hi) a
          (Finset.mem_insert_self a s) heq
        exact ha (hia ▸ hi)
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
    have hcongr' : ∀ i ∈ s, π ∣ x - r i := by
      intro i hi
      exact hcongr i (Finset.mem_insert_of_mem hi)
    have hGs := ih G hinj' hroot' hcongr'
    have hπ := hcongr a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, pow_succ, hFG,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_comm (π ^ s.card) π]
    exact mul_dvd_mul hπ hGs

/-- Numeric endpoint, once the elliptic construction provides the roots,
    the sign count and the normalized discrete valuation. This is explicitly
    conditional; the elliptic construction must be proved separately. -/
theorem V2_of_root_data
    {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (r : ι → R) (F : Polynomial R) (x π : R)
    (z lifts e v : ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval (r i) = 0)
    (hcongr : ∀ i ∈ s, π ∣ x - r i)
    (hlabels : 2 * s.card = 2 ^ z * lifts)
    (hdegree : e ≤ 2 ^ z)
    (hvaluation : ∀ k : ℕ, π ^ k ∣ F.eval x → k ≤ e * v) :
    lifts ≤ 2 * v := by
  have hd := pow_dvd_eval_of_distinct_roots s r F x π hinj hroot hcongr
  exact IntervalSums.ValuationAlgebra.sign_orbit_ramification_bound
    z lifts s.card e v hlabels hdegree (hvaluation s.card hd)




end IntervalSums.RootMultiplicityBridge
end


/-! ## PadicRootBound -/
section
/-!
All valuations in this file are the actual p-adic norm on the algebraic
closure. No extension degree, uniformizer or valuation inequality is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace T4.PadicBound
open Polynomial
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_int (a : ℤ) :
    ‖(a : PadicAlgCl p)‖ = ‖(a : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

theorem norm_int_le (a : ℤ) : ‖(a : PadicAlgCl p)‖ ≤ 1 := by
  rw [norm_int]
  exact Padic.norm_int_le_one _

theorem lower_of_congr {a N : ℤ} (hN : N ≠ 0)
    (hc : Int.ModEq ((p : ℤ) ^ (padicValNat p N.natAbs + 1)) a N) :
    ((p : ℝ)⁻¹) ^ (padicValNat p N.natAbs) ≤ ‖(a : PadicAlgCl p)‖ := by
  rw [norm_int]
  by_contra! hlt
  have hd : (p : ℤ) ^ (padicValNat p N.natAbs + 1) ∣ a := by
    apply (Padic.norm_int_le_pow_iff_dvd _ _).mp
    apply (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).mpr
    rw [Nat.cast_add, Nat.cast_one]
    rw [show -(↑(padicValNat p N.natAbs) + 1 : ℤ) + 1 = -(↑(padicValNat p N.natAbs) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact hlt
  have hh := hc.dvd_iff.mp hd
  rw [← Nat.cast_pow, Int.natCast_dvd] at hh
  exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hN) hh

theorem eval_cast {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Polynomial ℤ) (x : R) :
    f ((F.map (Int.castRingHom R)).eval x) = F.eval₂ (Int.castRingHom S) (f x) := by
  rw [eval_map, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem root_bound {ι : Type*} (s : Finset ι) (r : ι → PadicAlgCl p)
    (F : Polynomial ℤ) (x N : ℤ) (z lifts : ℕ)
    (hN : N ≠ 0)
    (hc : Int.ModEq ((p : ℤ) ^ (padicValNat p N.natAbs + 1)) (F.eval x) N)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, F.eval₂ (Int.castRingHom (PadicAlgCl p)) (r i) = 0)
    (hsmall : ∀ i ∈ s, ‖r i - (x : PadicAlgCl p)‖ < 1)
    (hpow : ∀ i ∈ s, ‖r i - (x : PadicAlgCl p)‖ ^ (2 ^ z : ℕ) ≤ (p : ℝ)⁻¹)
    (hlabels : 2 * s.card = 2 ^ z * lifts) :
    lifts ≤ 2 * padicValNat p N.natAbs := by
  classical
  let v := (PadicAlgCl.valued p).v
  let O := v.valuationSubring
  let f := algebraMap O (PadicAlgCl p)
  have dv (a b : O) : a ∣ b ↔ ‖f b‖ ≤ ‖f a‖ := by
    exact (Valuation.valuationSubring.integers v).dvd_iff_le
  have into (a : PadicAlgCl p) (h : ‖a‖ ≤ 1) : a ∈ O :=
    (v.mem_valuationSubring_iff a).mpr (show ‖a‖₊ ≤ 1 from h)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  have hpos : 0 < (p : ℝ)⁻¹ := by positivity
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  let d := (2 : ℕ) ^ z
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hd
  have ha' : ‖a‖ ^ d = (p : ℝ)⁻¹ := by
    rw [← norm_pow, ha, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_p]
  have hal : ‖a‖ ≤ 1 := (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hd.ne').mp
    (by rw [one_pow, ha']; exact hlt.le)
  let t : O := ⟨a,into a hal⟩
  have ht : f t = a := rfl
  have hf : Function.Injective f := (Valuation.valuationSubring.integers v).1
  have hle (i : ι) (hi : i ∈ s) : ‖r i‖ ≤ 1 := by
    have h := (PadicAlgCl.isNonarchimedean p (r i - x) x).trans
      (max_le (hsmall i hi).le (norm_int_le x))
    rwa [sub_add_cancel] at h
  let rr : ι → O := fun i => if h : i ∈ s then ⟨r i, into _ (hle i h)⟩ else 0
  have hrr (i : ι) (hi : i ∈ s) : f (rr i) = r i := by
    unfold rr
    rw [dite_eq_left hi]
    rfl
  refine IntervalSums.RootMultiplicityBridge.V2_of_root_data s rr
    (F.map (Int.castRingHom O)) (x : O) t z lifts d (padicValNat p N.natAbs)
    ?_ ?_ ?_ hlabels le_rfl ?_
  · intro i hi j hj hij
    exact hinj i hi j hj (by rw [← hrr i hi, ← hrr j hj, hij])
  · intro i hi
    apply hf
    rw [eval_cast, hrr i hi, hroot i hi, map_zero]
  · intro i hi
    rw [dv, map_sub, map_intCast, hrr i hi, ht, norm_sub_rev]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hd.ne').mp
      (ha'.symm ▸ hpow i hi)
  · intro k hk
    have h := (dv _ _).mp hk
    rw [map_pow, ht, norm_pow, eval_cast, map_intCast] at h
    have he : F.eval₂ (Int.castRingHom (PadicAlgCl p)) (x : PadicAlgCl p) =
        ((F.eval x : ℤ) : PadicAlgCl p) := eval₂_at_apply (Int.castRingHom (PadicAlgCl p)) x
    rw [he] at h
    have h0 := (lower_of_congr hN hc).trans h
    have h1 := pow_le_pow_left₀ (by positivity) h0 d
    rw [← pow_mul, ← pow_mul, mul_comm k, pow_mul ‖a‖, ha'] at h1
    rw [mul_comm d]
    exact (pow_le_pow_iff_right_of_lt_one₀ hpos hlt).mp h1

end T4.PadicBound
end


/-! ## ConcreteSigns -/
section
/-! The concrete affine fibres at a prime are exactly the tuples counted by signs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace T4.Signs

open EllipticCoverage T4.Weighted T4.Separation

theorem xOpt_eq_some_iff {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {P : W.Point} {x : K} :
    xOpt P = some x ↔ ∃ y, ∃ h : W.Nonsingular x y, P = .some x y h := by
  constructor
  · intro h
    cases P with
    | zero => cases h
    | some u v huv =>
      have he : u = x := Option.some.inj h
      subst x
      exact ⟨v, huv, rfl⟩
  · rintro ⟨y, h, rfl⟩
    rfl

variable {A B : ℤ} {p n : ℕ} [Fact p.Prime]

theorem mem_zeroLifts_iff {x : Fin n → ℤ}
    {P : Fin n → (M4Core.shortWeierstrassMod p A B).Point} :
    P ∈ zeroLifts A B p x ↔
      (∑ i, P i) = 0 ∧ ∀ i, xOpt (P i) = some (x i : ZMod p) := by
  simp only [zeroLifts, Finset.mem_filter, Finset.mem_univ, true_and, xOpt_eq_some_iff]

variable {x : Fin (n+1) → ℤ}
    {Q : Fin (n+1) → (M4Core.shortWeierstrassMod p A B).Point}

theorem zeroLifts_eq_fullTuples (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) :
    zeroLifts A B p x = fullTuples (fun i : Fin n => Q i.succ) (Q 0) := by
  ext P
  rw [mem_zeroLifts_iff, mem_fullTuples, and_comm, and_congr_left_iff]
  intro _
  have he (i : Fin (n+1)) :
      xOpt (P i) = some (x i : ZMod p) ↔ P i = Q i ∨ P i = -Q i := by
    rw [← hQ i, xOpt_eq_iff]
  rw [Fin.forall_fin_succ]
  simp only [he]

theorem sign_count_zeroLifts (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (j : Fin n) :
    2 * (reps (fun i : Fin n => Q i.succ) (Q 0) j).card =
      2 ^ z (fun i : Fin n => Q i.succ) * (zeroLifts A B p x).card := by
  rw [zeroLifts_eq_fullTuples hQ, sign_count_full]

end T4.Signs
end


/-! ## SnSlice -/
section
/-!
One-variable specialization of the Semaev polynomial.
The first slot is free, and the remaining abscissas are integers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace T4.Slices

open EllipticCoverage M1SemaevSn M1SemaevEval M1TwoTorsionSemaev
open T4.Separation T4.Signs
open Polynomial

variable {n : ℕ}

noncomputable def snSlice (A B : ℤ) (x : Fin n → ℤ) : Polynomial ℤ :=
  MvPolynomial.eval₂ C
    (pointEval (n+1) (Fin.cons X (fun i => C (x i))) (C A) (C B)) (Sn (n+1))

private theorem map_pointEval {R S : Type*} {m : ℕ} (f : R → S) (x : Fin m → R) (a b : R) :
    f ∘ pointEval m x a b = pointEval m (f ∘ x) (f a) (f b) := by
  funext i
  simp only [Function.comp_apply, pointEval]
  split_ifs <;> rfl

/-- Polynomial evaluation commutes with the specialization over any commutative target. -/
theorem eval₂_snSlice {S : Type*} [CommSemiring S] (f : ℤ →+* S)
    (A B : ℤ) (x : Fin n → ℤ) (b : S) :
    (snSlice A B x).eval₂ f b =
      MvPolynomial.eval₂ f (pointEval (n+1) (Fin.cons b (fun i => f (x i))) (f A) (f B))
        (Sn (n+1)) := by
  rw [snSlice, ← coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, eval₂RingHom_comp_C,
    map_pointEval]
  have ht :
      (eval₂RingHom f b) ∘ (Fin.cons (X : Polynomial ℤ) (fun i => C (x i)) :
        Fin (n+1) → Polynomial ℤ) = (Fin.cons b (fun i => f (x i)) : Fin (n+1) → S) := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, Fin.cons_zero, coe_eval₂RingHom, eval₂_X]
    | succ i => simp only [Function.comp_apply, Fin.cons_succ, coe_eval₂RingHom, eval₂_C]
  rw [ht]
  simp only [coe_eval₂RingHom, eval₂_C]

theorem eval_snSlice (A B : ℤ) (x : Fin n → ℤ) (x₀ : ℤ) :
    (snSlice A B x).eval x₀ =
      MvPolynomial.eval (pointEval (n+1) (Fin.cons x₀ x) A B) (Sn (n+1)) :=
  eval₂_snSlice (RingHom.id ℤ) A B x x₀

/-- Congruent tail abscissas preserve the specialized value modulo any natural modulus. -/
theorem eval_snSlice_modEq (A B x₀ : ℤ) {x' x : Fin n → ℤ} {m : ℕ}
    (h : ∀ i, x' i ≡ x i [ZMOD (m : ℤ)]) :
    (snSlice A B x').eval x₀ ≡ (snSlice A B x).eval x₀ [ZMOD (m : ℤ)] := by
  let f := Int.castRingHom (ZMod m)
  have ht : (fun i => f (x' i)) = (fun i => f (x i)) :=
    funext fun i => (ZMod.intCast_eq_intCast_iff _ _ m).mpr (h i)
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  change f ((snSlice A B x').eval x₀) = f ((snSlice A B x).eval x₀)
  rw [← eval₂_at_apply, ← eval₂_at_apply, eval₂_snSlice, eval₂_snSlice, ht]

theorem eval_snSlice_modEq_pow (A B x₀ : ℤ) {x' x : Fin n → ℤ} {p k : ℕ}
    (h : ∀ i, x' i ≡ x i [ZMOD (p : ℤ)^k]) :
    (snSlice A B x').eval x₀ ≡ (snSlice A B x).eval x₀ [ZMOD (p : ℤ)^k] := by
  rw [← Nat.cast_pow]
  apply eval_snSlice_modEq
  simpa only [Nat.cast_pow] using h

variable {K : Type*} [Field K] [DecidableEq K] {A B : ℤ} {x : Fin n → ℤ}
    {P : Fin n → (shortWeierstrass (A : K) (B : K)).Point} {b : K}

/-- A finite sum supplies a root by completing the zero-sum tuple with its negative. -/
theorem snSlice_root (hn : 3 ≤ n+1)
    (hP : ∀ i, xOpt (P i) = some (x i : K)) (hb : xOpt (∑ i, P i) = some b) :
    (snSlice A B x).eval₂ (Int.castRingHom K) b = 0 := by
  let W := shortWeierstrass (A : K) (B : K)
  let u : Fin (n+1) → K := Fin.cons b (fun i => (x i : K))
  let T : Fin (n+1) → W.Point := Fin.cons (-(∑ i, P i)) P
  have hu : ∀ i, xOpt (T i) = some (u i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [T, u, Fin.cons_zero]
      exact ((xOpt_eq_iff _ _).mpr (Or.inr rfl)).trans hb
    | succ i => simpa only [T, u, Fin.cons_succ] using hP i
  have hcoords : ∀ i, ∃ y, ∃ h : W.Nonsingular (u i) y, T i = .some _ _ h :=
    fun i => xOpt_eq_some_iff.mp (hu i)
  choose y hns hy using hcoords
  have hs : (∑ i, T i) = 0 := by simp only [T, Fin.sum_cons, neg_add_cancel]
  rw [eval₂_snSlice]
  refine M4Semaev.Sn_eq_zero_of_sum_zero_uncond (n+1) hn (A : K) (B : K) u y hns ?_
  exact (Finset.sum_congr rfl (fun i _ => (hy i).symm)).trans hs

theorem snSlice_signed_root (hn : 3 ≤ n+1) (hP : ∀ i, xOpt (P i) = some (x i : K))
    (s : Fin n → Bool) (hb : xOpt (signedSum P s) = some b) :
    (snSlice A B x).eval₂ (Int.castRingHom K) b = 0 := by
  refine snSlice_root (P := signed P s) hn ?_ hb
  intro i
  apply Eq.trans _ (hP i)
  apply (xOpt_eq_iff _ _).mpr
  cases hi : s i <;> simp [signed, hi]

theorem snSlice_root_xCoord (hn : 3 ≤ n+1) (hP : ∀ i, P i ≠ 0)
    (hx : ∀ i, (P i).xCoord = (x i : K)) (hs : (∑ i, P i) ≠ 0) :
    (snSlice A B x).eval₂ (Int.castRingHom K) (∑ i, P i).xCoord = 0 := by
  have hcoord (T : (shortWeierstrass (A : K) (B : K)).Point) (h : T ≠ 0) :
      xOpt T = some T.xCoord := by
    cases T with
    | zero => exact False.elim (h rfl)
    | some _ _ _ => rfl
  exact snSlice_root (P := P) hn (fun i => (hcoord (P i) (hP i)).trans
    (congrArg Option.some (hx i))) (hcoord _ hs)

end T4.Slices
end


/-! ## EllipticV2 -/
section
/-!
A valuation inequality for all ordered affine zero sums at fixed abscissas.
The first abscissa is the free variable of the univariate polynomial.
All remaining abscissas may be perturbed before applying the root bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace T4.Geometric
open EllipticCoverage T4.Separation T4.Signs T4.Slices T4.Weighted T4.Lift

theorem valuation_bound_at {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) {n : ℕ} (hn : 3 ≤ (n+1)+1)
    (x : Fin ((n+1)+1) → ℤ) (Q : Fin ((n+1)+1) → (ModCurve p A B).Point)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (N : ℤ) (hN : N ≠ 0)
    (heval : (snSlice A B (fun i : Fin (n+1) => x i.succ)).eval (x 0) = N) :
    (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs := by
  classical
  obtain ⟨G,instG,ρ,j,hj,hr⟩ := Reduction.exists_reduction hg
  let _ : AddCommGroup G := instG
  let Qt := fun i : Fin (n+1) => Q i.succ
  let xt := fun i : Fin (n+1) => x i.succ
  have hQt : ∀ i, xOpt (Qt i) = some (xt i : ZMod p) := fun i => hQ i.succ
  have hred : Reduces (A := A) (B := B) (p := p) ρ j := hr
  obtain ⟨P,y,hy,hP,hrP,hi⟩ := choose_lifts hg hred Qt xt hQt (padicValNat p N.natAbs)
  let r := fun s : Fin (n+1) → Bool => (signedSum P s).xCoord
  have hop (s : Fin (n+1) → Bool) : xOpt (signedSum P s) = some (r s) :=
    xOpt_some.mpr ⟨signedSum_ne_zero hi s, rfl⟩
  have hc := eval_snSlice_modEq_pow A B (x 0) hy
  change (snSlice A B xt).eval (x 0) = N at heval
  rw [heval] at hc
  refine PadicBound.root_bound (p := p) (reps Qt (Q 0) 0) r (snSlice A B y)
    (x 0) N (z Qt) (zeroLifts A B p x).card hN hc ?_ ?_ ?_ ?_ (sign_count_zeroLifts hQ 0)
  · intro s hs t ht hst
    exact signedSum_xOpt_injOn hi (show s 0 = true from (mem_reps.mp hs).1)
      (show t 0 = true from (mem_reps.mp ht).1) ((hop s).trans ((congrArg Option.some hst).trans (hop t).symm))
  · intro s _
    exact snSlice_signed_root hn hP s (hop s)
  · intro s hs
    exact close_at_label hred (hQ 0) hrP hi hs
  · intro s hs
    exact bound_at_label hred hj (hQ 0) hQt hP hrP hi hs

/-- No extra geometric or analytic hypothesis. -/
theorem semaev_V2 (A B : ℤ) : V2 A B := by
  classical
  intro p hp hg m hm x N hN
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      by_cases he : (zeroLifts A B p x).Nonempty
      · obtain ⟨Q,hQ⟩ := he
        refine valuation_bound_at hg hm x Q (mem_zeroLifts_iff.mp hQ).2 N hN ?_
        rw [eval_snSlice]
        have hx : (Fin.cons (x 0) (fun i : Fin (n+1) => x i.succ) :
            Fin ((n+1)+1) → ℤ) = x := by
          funext i
          cases i using Fin.cases <;> simp
        rw [hx]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
        exact Nat.zero_le _

end T4.Geometric
end
