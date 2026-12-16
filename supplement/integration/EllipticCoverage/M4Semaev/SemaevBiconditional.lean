-- SPDX-License-Identifier: Apache-2.0
/-
  Milestone 4, Wave 4A-2: unconditional Semaev biconditional.

  This file records the leading-coefficient identity for the recursive Semaev
  polynomials, removes the prefix-nonvanishing hypothesis from the forward
  direction, proves the converse over algebraically closed fields of
  characteristic different from two, and derives the logarithmic height bound.
-/
import EllipticCoverage.M1SemaevEval.Vanishing
import EllipticCoverage.M1SemaevEval.WeightedDegreeAndBox
import EllipticCoverage.M1SemaevSn.SemaevRecursive
import EllipticCoverage.M1SemaevSn.ResultantNorm
import EllipticCoverage.M1TwoTorsionSemaev.SemaevNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial

set_option maxHeartbeats 2000000

open Polynomial
open Matrix
open EllipticCoverage.M1SemaevSn EllipticCoverage.M1TwoTorsionSemaev EllipticCoverage.M1SemaevEval
open scoped BigOperators

namespace EllipticCoverage.M4Semaev

/-! ### Casting integer evaluations to real evaluations -/

lemma int_eval_cast_eq_aeval {n : ℕ} (x : Fin n → ℤ) (a b : ℤ)
    (p : MvPolynomial (Fin (n + 2)) ℤ) :
    ((MvPolynomial.eval (M1SemaevEval.pointEval n x a b) p : ℤ) : ℝ) =
      MvPolynomial.aeval (fun i => ((M1SemaevEval.pointEval n x a b) i : ℝ)) p := by
  rw [MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left
    (f := RingHom.id ℤ) (k := Int.castRingHom ℝ)
    (g := M1SemaevEval.pointEval n x a b) (p := p)
  have hcomp : (Int.castRingHom ℝ).comp (RingHom.id ℤ) = Int.castRingHom ℝ := by
    ext z; simp
  rw [hcomp] at h
  exact h

/-! ### The logarithmic box bound -/

/-- A coarse but sufficient bounds on `H` and `W` along the even-index sequence. -/
lemma H_two_mul_le (m : ℕ) (hm : 2 ≤ m) :
    M1TwoTorsionSemaev.H (2 * m) ≤ 28 ^ (2 * m * 4 ^ m) := by
  unfold M1TwoTorsionSemaev.H
  rw [ite_eq_left (by omega : 3 ≤ 2 * m)]
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 * m - 2 ≤ 2 * m := by omega
  have h2 : 2 ^ (2 * m - 3) ≤ 2 ^ (2 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (2 * m - 2) * 2 ^ (2 * m - 3)
      ≤ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul h1 h2
    _ = 2 * m * 4 ^ m := by rw [pow_mul]; norm_num

lemma W_two_mul_le (m : ℕ) (hm : 2 ≤ m) :
    M1TwoTorsionSemaev.W (2 * m) ≤ 2 * m * 4 ^ m := by
  unfold M1TwoTorsionSemaev.W
  rw [ite_eq_left (by omega : 3 ≤ 2 * m)]
  have h1 : 2 * m - 1 ≤ 2 * m := by omega
  have h2 : 2 ^ (2 * m - 2) ≤ 2 ^ (2 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (2 * m - 1) * 2 ^ (2 * m - 2)
      ≤ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul h1 h2
    _ = 2 * m * 4 ^ m := by rw [pow_mul]; norm_num

theorem log_abs_Sn_eval_le (H₀ : ℝ) (hH₀ : 1 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog28 : 0 < Real.log 28 := Real.log_pos (by norm_num)
  have hlogH0 : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀
  refine ⟨3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2, ?_, ?_⟩
  · have h1 : 0 ≤ 2 * Real.log 28 / Real.log 2 :=
      div_nonneg (by positivity) (le_of_lt hlog2)
    have h2 : 0 ≤ Real.log H₀ / Real.log 2 := div_nonneg hlogH0 (le_of_lt hlog2)
    linarith
  intro m X a b x hm hX ha hb hx N hNne
  set v : Fin (2 * m + 2) → ℝ :=
    fun i => ((M1SemaevEval.pointEval (2 * m) x a b) i : ℝ) with hv
  have hm3 : 3 ≤ 2 * m := by omega
  have hX1 : 1 ≤ X := hX
  have hH₀1 : 1 ≤ H₀ := hH₀
  have hH₀0 : 0 ≤ H₀ := le_trans zero_le_one hH₀
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hvx : ∀ i : Fin (2 * m + 2), (i : ℕ) < 2 * m → |v i| ≤ X := by
    intro i hi
    have hval : v i = (x ⟨i, hi⟩ : ℝ) := by
      simp [hv, M1SemaevEval.pointEval, hi]
    rw [hval]
    exact hx ⟨i, hi⟩
  have hva : |v ⟨2 * m, by omega⟩| ≤ H₀ * X ^ 2 := by
    have hval : v ⟨2 * m, by omega⟩ = (a : ℝ) := by
      simp [hv, M1SemaevEval.pointEval]
    rwa [hval]
  have hvb : |v ⟨2 * m + 1, by omega⟩| ≤ H₀ * X ^ 3 := by
    have hval : v ⟨2 * m + 1, by omega⟩ = (b : ℝ) := by
      simp [hv, M1SemaevEval.pointEval]
    rwa [hval]
  have hbox := M1SemaevEval.Sn_eval_box_bound (2 * m) hm3 X H₀ hX1 hH₀1 v hvx hva hvb
  have hcast : ((MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
      (M1SemaevSn.Sn (2 * m)) : ℤ) : ℝ) =
      MvPolynomial.aeval v (M1SemaevSn.Sn (2 * m)) :=
    int_eval_cast_eq_aeval x a b (M1SemaevSn.Sn (2 * m))
  have hCastAbs : |(N : ℝ)| = |MvPolynomial.aeval v (M1SemaevSn.Sn (2 * m))| := by
    have hNval : (N : ℝ) = ((MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m)) : ℤ) : ℝ) := rfl
    rw [hNval, hcast]
  have hR : 0 ≤ X * Real.sqrt H₀ :=
    mul_nonneg hX0 (Real.sqrt_nonneg H₀)
  set L : ℝ := Real.log (2 * X) with hL
  have hX2 : 0 < 2 * X := by positivity
  have hLpos : 0 < L := Real.log_pos (by nlinarith)
  have hLge : Real.log 2 ≤ L := by
    rw [hL]
    exact Real.log_le_log (by norm_num) (by nlinarith)
  have hlogX_le : Real.log X ≤ L := by
    rw [hL]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have hHpos : (0 : ℝ) < (M1TwoTorsionSemaev.H (2 * m) : ℝ) := by
    have : 0 < M1TwoTorsionSemaev.H (2 * m) := by
      unfold M1TwoTorsionSemaev.H
      rw [ite_eq_left hm3]
      positivity
    exact_mod_cast this
  have hHle : (M1TwoTorsionSemaev.H (2 * m) : ℝ) ≤ (28 : ℝ) ^ (2 * m * 4 ^ m) := by
    exact_mod_cast H_two_mul_le m hm
  have hWle : (M1TwoTorsionSemaev.W (2 * m) : ℝ) ≤ 2 * m * 4 ^ m := by
    exact_mod_cast W_two_mul_le m hm
  have hC0 : 0 ≤ 3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2 := by
    have h1 : 0 ≤ 2 * Real.log 28 / Real.log 2 :=
      div_nonneg (by positivity) (le_of_lt hlog2)
    have h2 : 0 ≤ Real.log H₀ / Real.log 2 := div_nonneg hlogH0 (le_of_lt hlog2)
    linarith
  by_cases hN0 : N = 0
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h40 : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
    have hL0 : 0 ≤ L := le_of_lt hLpos
    have hNcast : (N : ℝ) = 0 := by exact_mod_cast hN0
    rw [hNcast]
    simp only [abs_zero, Real.log_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 hm0) h40) hL0
  · have hNpos : 0 < |(N : ℝ)| := by
      rw [abs_pos]
      exact_mod_cast hN0
    have hbound : |(N : ℝ)| ≤
        (M1TwoTorsionSemaev.H (2 * m) : ℝ) * (X * Real.sqrt H₀) ^ M1TwoTorsionSemaev.W (2 * m) := by
      rw [hCastAbs]
      exact hbox
    have hlog_le : Real.log |(N : ℝ)| ≤
        Real.log ((M1TwoTorsionSemaev.H (2 * m) : ℝ) *
          (X * Real.sqrt H₀) ^ M1TwoTorsionSemaev.W (2 * m)) :=
      Real.log_le_log hNpos hbound
    have hHne : (M1TwoTorsionSemaev.H (2 * m) : ℝ) ≠ 0 := ne_of_gt hHpos
    have hRne : X * Real.sqrt H₀ ≠ 0 := by
      have : 0 < X := by linarith
      positivity
    have hlogprod : Real.log ((M1TwoTorsionSemaev.H (2 * m) : ℝ) *
        (X * Real.sqrt H₀) ^ M1TwoTorsionSemaev.W (2 * m)) =
        Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ) +
          (M1TwoTorsionSemaev.W (2 * m) : ℝ) * Real.log (X * Real.sqrt H₀) := by
      rw [Real.log_mul hHne (pow_ne_zero _ hRne), Real.log_pow]
    have hlogH : Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ) ≤
        (2 * m * 4 ^ m : ℝ) * Real.log 28 := by
      have hHpos' : (0 : ℝ) < (M1TwoTorsionSemaev.H (2 * m) : ℝ) := hHpos
      calc Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ)
          ≤ Real.log ((28 : ℝ) ^ (2 * m * 4 ^ m)) := Real.log_le_log hHpos' hHle
        _ = (2 * m * 4 ^ m : ℝ) * Real.log 28 := by
              rw [Real.log_pow]
              push_cast
              ring
    have hlogR : Real.log (X * Real.sqrt H₀) ≤ L + Real.log H₀ / 2 := by
      have hsqrt : Real.log (Real.sqrt H₀) = Real.log H₀ / 2 := by
        rw [Real.log_sqrt hH₀0]
      have hprod : Real.log (X * Real.sqrt H₀) = Real.log X + Real.log (Real.sqrt H₀) := by
        rw [Real.log_mul (by linarith) (Real.sqrt_ne_zero'.mpr (by linarith))]
      rw [hprod, hsqrt]
      linarith
    have hWlogR : (M1TwoTorsionSemaev.W (2 * m) : ℝ) * Real.log (X * Real.sqrt H₀) ≤
        (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) := by
      have hW0 : (0 : ℝ) ≤ (M1TwoTorsionSemaev.W (2 * m) : ℝ) := by positivity
      exact mul_le_mul hWle hlogR (by
        have : 0 ≤ Real.log (X * Real.sqrt H₀) := by
          apply Real.log_nonneg
          have : 1 ≤ Real.sqrt H₀ := by
            rw [show (1:ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_le_sqrt hH₀
          nlinarith
        exact this) (by positivity)
    have hlogH0 : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀
    have hLlog2 : Real.log 2 ≤ L := hLge
    have hkey : Real.log |(N : ℝ)| ≤
        (2 * m * 4 ^ m : ℝ) * Real.log 28 +
          (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) := by
      calc Real.log |(N : ℝ)|
          ≤ Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ) +
              (M1TwoTorsionSemaev.W (2 * m) : ℝ) * Real.log (X * Real.sqrt H₀) := by
            rw [hlogprod] at hlog_le
            exact hlog_le
        _ ≤ (2 * m * 4 ^ m : ℝ) * Real.log 28 +
              (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) := by
            linarith
    have hmf : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hcoef : (2 * m * 4 ^ m : ℝ) * Real.log 28 +
        (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) ≤
        (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2) *
          (m : ℝ) * (4 : ℝ) ^ m * L := by
      have hL2 : Real.log 28 ≤ (Real.log 28 / Real.log 2) * L := by
        rw [div_mul_eq_mul_div]
        rw [le_div_iff₀ hlog2]
        nlinarith [hLge, Real.log_pos (by norm_num : (1:ℝ) < 28)]
      have hH₀le : Real.log H₀ ≤ (Real.log H₀ / Real.log 2) * L := by
        rw [div_mul_eq_mul_div]
        rw [le_div_iff₀ hlog2]
        nlinarith [hLge, hlogH0]
      have hL0 : 0 ≤ L := le_of_lt hLpos
      have h1 : 2 * Real.log 28 ≤ L * (2 * Real.log 28 / Real.log 2) := by
        have h := mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 2)
        calc 2 * Real.log 28 ≤ 2 * ((Real.log 28 / Real.log 2) * L) := h
          _ = L * (2 * Real.log 28 / Real.log 2) := by ring
      have h3 : 2 * L ≤ L * 2 := by linarith
      have h4 : Real.log H₀ ≤ L * (Real.log H₀ / Real.log 2) := by
        calc Real.log H₀ ≤ (Real.log H₀ / Real.log 2) * L := hH₀le
          _ = L * (Real.log H₀ / Real.log 2) := by ring
      have hscalar : 2 * Real.log 28 + (2 * L + Real.log H₀) ≤
          L * (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2) := by
        nlinarith [h1, h3, h4, hL0]
      have hLHS : (2 * (m : ℝ) * 4 ^ m) * Real.log 28 +
          (2 * (m : ℝ) * 4 ^ m) * (L + Real.log H₀ / 2) =
          ((m : ℝ) * 4 ^ m) * (2 * Real.log 28 + (2 * L + Real.log H₀)) := by ring
      have hRHS : (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2) *
          (m : ℝ) * 4 ^ m * L =
          ((m : ℝ) * 4 ^ m) *
            (L * (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2)) := by ring
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_left hscalar (by positivity)
    exact hkey.trans hcoef


variable {S : Type*} [CommRing S]

lemma eval_map_embedP_gen (N : ℕ) (hN : 4 ≤ N)
    (p : MvPolynomial (Fin (N + 1)) ℤ) (v : Fin (N + 2) → S) (xS : S) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v) (embedP N p)).eval xS =
      MvPolynomial.eval₂ (Int.castRingHom S)
        (fun i : Fin (N + 1) =>
          if _h : (i : ℕ) < N - 2 then v ⟨i, by omega⟩
          else if (i : ℕ) = N - 2 then xS
          else if (i : ℕ) = N - 1 then v ⟨N, by omega⟩
          else v ⟨N + 1, by omega⟩) p := by
  let φc : MvPolynomial (Fin (N + 2)) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) v
  let φ : Polynomial (MvPolynomial (Fin (N + 2)) ℤ) →+* S := Polynomial.eval₂RingHom φc xS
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


variable {S : Type*} [CommRing S]

lemma map_embedPVar_gen (N : ℕ) (hN : 4 ≤ N) (i : Fin (N+1))
    (ψ : MvPolynomial (Fin (N+2)) ℤ →+* Polynomial S)
    (φ : MvPolynomial (Fin (N+2)) ℤ →+* S)
    (h : ∀ j : Fin (N+2), (j : ℕ) ≠ N - 1 → ψ (MvPolynomial.X j) = Polynomial.C (φ (MvPolynomial.X j))) :
    Polynomial.map ψ (embedPVar N i) =
      Polynomial.map Polynomial.C (Polynomial.map φ (embedPVar N i)) := by
  unfold embedPVar
  split_ifs with h1 h2 h3
  · have hi : ((Fin.castLE (by omega) i : Fin (N+2)) : ℕ) ≠ N - 1 := by
      simp only [Fin.val_castLE]
      omega
    have h' := h (Fin.castLE (by omega) i) hi
    simp [h']
  · simp
  · have hi : (N : ℕ) ≠ N - 1 := by omega
    have h' := h ⟨N, by omega⟩ hi
    simp [h']
  · have hi : (N + 1 : ℕ) ≠ N - 1 := by omega
    have h' := h ⟨N+1, by omega⟩ hi
    simp [h']

lemma map_embedP_gen (N : ℕ) (hN : 4 ≤ N) (p : MvPolynomial (Fin (N+1)) ℤ)
    (ψ : MvPolynomial (Fin (N+2)) ℤ →+* Polynomial S)
    (φ : MvPolynomial (Fin (N+2)) ℤ →+* S)
    (h : ∀ j : Fin (N+2), (j : ℕ) ≠ N - 1 → ψ (MvPolynomial.X j) = Polynomial.C (φ (MvPolynomial.X j))) :
    Polynomial.map ψ (embedP N p) =
      Polynomial.map Polynomial.C (Polynomial.map φ (embedP N p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [embedP]
  | add p q hp hq =>
      simp only [embedP] at ⊢
      have hp' : Polynomial.map ψ (MvPolynomial.eval₂ (C.comp MvPolynomial.C) (embedPVar N) p) =
          Polynomial.map C (Polynomial.map φ (MvPolynomial.eval₂ (C.comp MvPolynomial.C) (embedPVar N) p)) := by
        simpa [embedP] using hp
      have hq' : Polynomial.map ψ (MvPolynomial.eval₂ (C.comp MvPolynomial.C) (embedPVar N) q) =
          Polynomial.map C (Polynomial.map φ (MvPolynomial.eval₂ (C.comp MvPolynomial.C) (embedPVar N) q)) := by
        simpa [embedP] using hq
      simp [MvPolynomial.eval₂_add, hp', hq']
  | mul_X p i hp =>
      simp only [embedP] at ⊢
      have hp' : Polynomial.map ψ (MvPolynomial.eval₂ (C.comp MvPolynomial.C) (embedPVar N) p) =
          Polynomial.map C (Polynomial.map φ (MvPolynomial.eval₂ (C.comp MvPolynomial.C) (embedPVar N) p)) := by
        simpa [embedP] using hp
      simp [MvPolynomial.eval₂_mul, hp', map_embedPVar_gen N hN i ψ φ h]

variable {F : Type*} [Field F]

lemma coeff_prod_finset_of_natDegree_le {ι : Type*} (s : Finset ι)
    (f : ι → S[X]) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      rw [coeff_mul_add_eq_of_natDegree_le (hd a (Finset.mem_insert_self a s))
        ((natDegree_prod_le s (fun i => f i)).trans (Finset.sum_le_sum (fun i hi => hd i (Finset.mem_insert_of_mem hi))))]
      rw [ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))]
      rw [Finset.prod_insert ha]

lemma coeff_det_eq_det_coeff {ι : Type*} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι S[X]) (d : ι → ℕ)
    (hd : ∀ i j, (M i j).natDegree ≤ d j) :
    (M.det).coeff (∑ j, d j) = (Matrix.of fun i j => (M i j).coeff (d j)).det := by
  classical
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Polynomial.coeff_smul]
  congr 1
  have h := coeff_prod_finset_of_natDegree_le (Finset.univ) (fun i => M (σ i) i) d
    (fun i _ => hd (σ i) i)
  simpa using h

noncomputable def tcoeff (q : (F[X])[X]) : F[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C ((q.coeff k).coeff 2) * Polynomial.X ^ k

lemma coeff_tcoeff (q : (F[X])[X]) (k : ℕ) :
    (tcoeff q).coeff k = (q.coeff k).coeff 2 := by
  classical
  unfold tcoeff
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hbk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show k ≠ b from fun h => hbk h.symm]
  · intro hk
    simp only [Finset.mem_range, not_lt] at hk
    have hqk : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hqk]
    simp

lemma natDegree_sum_fin (m : ℕ) :
    (∑ j : Fin (m + 2), (if (j : ℕ) < m then 2 else 0)) = 2 * m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (2:ℕ) else 0)]
  have hfil : (Finset.range (m + 2)).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    (∑ i ∈ Finset.range (m + 2), (if i < m then (2:ℕ) else 0))
        = ∑ i ∈ (Finset.range (m + 2)).filter (fun i => i < m), (2:ℕ) := by
          rw [Finset.sum_ite]
          simp
    _ = ∑ i ∈ Finset.range m, (2:ℕ) := by rw [hfil]
    _ = 2 * m := by simp [Nat.mul_comm]

lemma coeff_resultant_param (p : F[X]) (q : (F[X])[X]) (m : ℕ)
    (hqdeg : ∀ i, (q.coeff i).natDegree ≤ 2) :
    (Polynomial.resultant (p.map Polynomial.C) q m 2).coeff (2 * m)
      = Polynomial.resultant p (tcoeff q) m 2 := by
  classical
  rw [Polynomial.resultant, Polynomial.resultant]
  rw [← natDegree_sum_fin m]
  rw [coeff_det_eq_det_coeff (Polynomial.sylvester (p.map Polynomial.C) q m 2)
      (fun j : Fin (m + 2) => if (j : ℕ) < m then 2 else 0)]
  · congr 1
    ext i j
    simp only [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      have hj : (j : ℕ) < m := j.isLt
      simp only [Fin.val_castAdd, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
        hj, ite_true]
      split_ifs with h1
      · exact (coeff_tcoeff q (i - j)).symm
      · simp
    | right j =>
      have hlt : ¬ (m + (j : ℕ) < m) := by omega
      simp only [Fin.val_natAdd, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
        hlt, ite_false]
      split_ifs with h1
      · rw [Polynomial.coeff_map, Polynomial.coeff_C]
        simp
      · simp
  · intro i j
    simp only [Polynomial.sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      have hj : (j : ℕ) < m := j.isLt
      simp only [Fin.val_castAdd, Fin.addCases_left, hj, ite_true]
      split_ifs
      · exact hqdeg _
      · simp
    | right j =>
      have hlt : ¬ (m + (j : ℕ) < m) := by omega
      simp only [Fin.val_natAdd, Fin.addCases_right, hlt, ite_false]
      split_ifs
      · rw [Polynomial.coeff_map]
        simp
      · simp


noncomputable def qtest (x a b : F) : Polynomial (Polynomial F) :=
  (C (C x) - C (X : Polynomial F)) ^ 2 * X ^ 2
    - 2 * ((C (C x) + C (X : Polynomial F)) * (C (C x) * C (X : Polynomial F) + C (C a)) + 2 * C (C b)) * X
    + (C (C x) * C (X : Polynomial F) - C (C a)) ^ 2
    - 4 * C (C b) * (C (C x) + C (X : Polynomial F))

noncomputable def qmono (x a b : F) : Polynomial (Polynomial F) :=
  Polynomial.monomial 2
    (Polynomial.monomial 2 (1:F) + Polynomial.monomial 1 (-2*x) + Polynomial.monomial 0 (x*x))
  + Polynomial.monomial 1
    (Polynomial.monomial 2 (-2*x) + Polynomial.monomial 1 (-2*(x*x) - 2*a) + Polynomial.monomial 0 (-2*x*a - 4*b))
  + Polynomial.monomial 0
    (Polynomial.monomial 2 (x*x) + Polynomial.monomial 1 (-2*a*x - 4*b) + Polynomial.monomial 0 (a*a - 4*b*x))

noncomputable def sqmono (x : F) : Polynomial F :=
  Polynomial.monomial 2 (1:F) + Polynomial.monomial 1 (-2*x) + Polynomial.monomial 0 (x*x)

lemma qtest_eq_qmono (x a b : F) : qtest x a b = qmono x a b := by
  simp only [qtest, qmono, ← C_mul_X_pow_eq_monomial, map_add, map_sub, map_mul, map_pow,
    map_one, map_neg, map_ofNat]
  ring

lemma sqmono_eq (x : F) : sqmono x = (X - C x : Polynomial F) ^ 2 := by
  simp [sqmono, ← C_mul_X_pow_eq_monomial, pow_two, map_ofNat]
  ring

lemma hA_zero (x a b : F) :
    ((qmono x a b).coeff 0).coeff 2 = (sqmono x).coeff 0 := by
  simp [qmono, sqmono, Polynomial.coeff_add, Polynomial.coeff_monomial]

lemma hA_one (x a b : F) :
    ((qmono x a b).coeff 1).coeff 2 = (sqmono x).coeff 1 := by
  simp [qmono, sqmono, Polynomial.coeff_add, Polynomial.coeff_monomial]

lemma hA_two (x a b : F) :
    ((qmono x a b).coeff 2).coeff 2 = (sqmono x).coeff 2 := by
  simp [qmono, sqmono, Polynomial.coeff_add, Polynomial.coeff_monomial]

lemma natDegree_qmono_le (x a b : F) : (qmono x a b).natDegree ≤ 2 := by
  unfold qmono
  compute_degree

lemma natDegree_sqmono_le (x : F) : (sqmono x).natDegree ≤ 2 := by
  unfold sqmono
  compute_degree

lemma natDegree_coeff_qmono_le (x a b : F) (i : ℕ) :
    ((qmono x a b).coeff i).natDegree ≤ 2 := by
  by_cases h0 : i = 0
  · subst h0
    simp [qmono, Polynomial.coeff_monomial]
    compute_degree
  · by_cases h1 : i = 1
    · subst h1
      simp [qmono, Polynomial.coeff_monomial]
      compute_degree
    · by_cases h2 : i = 2
      · subst h2
        simp [qmono, Polynomial.coeff_monomial]
        compute_degree
      · have hq : (qmono x a b).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_qmono_le x a b) (by omega))
        rw [hq]
        simp

lemma hA (x a b : F) (i : ℕ) :
    ((qmono x a b).coeff i).coeff 2 = (sqmono x).coeff i := by
  by_cases h0 : i = 0
  · subst h0; exact hA_zero x a b
  · by_cases h1 : i = 1
    · subst h1; exact hA_one x a b
    · by_cases h2 : i = 2
      · subst h2; exact hA_two x a b
      · have hq : (qmono x a b).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_qmono_le x a b) (by omega))
        have hs : (sqmono x).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_sqmono_le x) (by omega))
        rw [hq, hs]
        rfl

noncomputable def psi (N : ℕ) (x : Fin (N - 1) → F) (a b : F) :
    MvPolynomial (Fin (N + 2)) ℤ →+* Polynomial F :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial F)) (fun i : Fin (N + 2) =>
    if h : (i : ℕ) < N - 1 then Polynomial.C (x ⟨i, h⟩)
    else if (i : ℕ) = N - 1 then Polynomial.X
    else if (i : ℕ) = N then Polynomial.C a
    else Polynomial.C b)

lemma map_embedQ_eq_qmono (N : ℕ) (hN : 4 ≤ N) (x : Fin (N - 1) → F) (a b : F) :
    (embedQ N).map (psi N x a b) = qmono (x ⟨N - 2, by omega⟩) a b := by
  let φ : MvPolynomial (Fin (N + 2)) ℤ →+* Polynomial F := psi N x a b
  have h := MvPolynomial.map_eval₂Hom
    ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ))
    (embedQVar N) (Polynomial.mapRingHom φ) S3
  have h' : (embedQ N).map φ =
      MvPolynomial.eval₂Hom
        (RingHom.comp (Polynomial.mapRingHom φ) ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)))
        (fun i => Polynomial.map φ (embedQVar N i)) S3 := by
    simpa [embedQ] using h
  rw [h']
  rw [show (fun i => Polynomial.map φ (embedQVar N i)) =
      ![Polynomial.C (Polynomial.C (x ⟨N - 2, by omega⟩)),
        Polynomial.C (Polynomial.X : Polynomial F),
        (Polynomial.X : Polynomial (Polynomial F)),
        Polynomial.C (Polynomial.C a),
        Polynomial.C (Polynomial.C b)] by
    funext i
    fin_cases i
    · have h0 : N - 2 < N - 1 := by omega
      simp [φ, psi, embedQVar, h0]
    · simp [φ, psi, embedQVar]
    · simp [φ, psi, embedQVar]
    · have h1 : ¬ (N < N - 1) := by omega
      have h2 : ¬ (N = N - 1) := by omega
      simp [φ, psi, embedQVar, h1, h2]
    · have h1 : ¬ (N + 1 < N - 1) := by omega
      have h2 : ¬ (N + 1 = N - 1) := by omega
      simp [φ, psi, embedQVar, h1, h2]]
  rw [show RingHom.comp (Polynomial.mapRingHom φ) ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) =
      Int.castRingHom (Polynomial (Polynomial F)) by
    ext z
    simp [φ, psi]]
  simp [S3, X0, X1, X2, X3, X4]
  simpa [qtest] using qtest_eq_qmono (x ⟨N - 2, by omega⟩) a b

lemma map_C_eval_X (p : Polynomial F) : (p.map Polynomial.C).eval Polynomial.X = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

lemma eval₂Hom_C_comp (n : ℕ) (φF : MvPolynomial (Fin (n+3)) ℤ →+* F) :
    MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial F))
      (fun i => Polynomial.C (φF (MvPolynomial.X i))) =
    Polynomial.C.comp φF := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [map_intCast]
  · intro i
    simp

lemma map_embedP_Sn (n : ℕ) (hn : 4 ≤ n) (x : Fin (n - 1) → F) (a b : F) :
    psi n x a b (Sn n) =
      Polynomial.map
        (MvPolynomial.eval₂Hom (Int.castRingHom F)
          (pointEval (n+1) (fun i => if h : (i : ℕ) < n - 1 then x ⟨i, h⟩ else 0) a b))
        (embedP (n + 1) (Sn n)) := by
  let x' : Fin (n+1) → F := fun i => if h : (i : ℕ) < n - 1 then x ⟨i, h⟩ else 0
  let φF : MvPolynomial (Fin (n+3)) ℤ →+* F :=
    MvPolynomial.eval₂Hom (Int.castRingHom F) (pointEval (n+1) x' a b)
  let v : Fin (n+3) → Polynomial F := fun i => Polynomial.C (φF (MvPolynomial.X i))
  have h := eval_map_embedP_gen (S := Polynomial F) (n+1) (by omega) (Sn n) v Polynomial.X
  have hmap : Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial F)) v)
      (embedP (n+1) (Sn n)) =
      Polynomial.map Polynomial.C (Polynomial.map φF (embedP (n+1) (Sn n))) := by
    rw [Polynomial.map_map]
    congr 1
    exact eval₂Hom_C_comp n φF
  rw [hmap, map_C_eval_X] at h
  rw [h]
  rw [psi]
  apply MvPolynomial.eval₂Hom_congr
  · ext z
    simp
  · funext i
    have e1 : n + 1 - 2 = n - 1 := by omega
    have e2 : n + 1 - 1 = n := by omega
    by_cases hlt : (i : ℕ) < n - 1
    · have h4 : (i : ℕ) < n + 1 := by omega
      have h6 : ¬ (n < (i : ℕ)) := by omega
      have h7 : ¬ ((i : ℕ) = n + 1) := by omega
      simp only [hlt, ↓reduceDIte, e1, MvPolynomial.eval₂Hom_X', pointEval, Order.lt_add_one_iff, h7, ↓reduceIte,
        C_inj, left_eq_dite_iff, not_le, h6, IsEmpty.forall_iff, v, φF, x']
    · by_cases heq1 : (i : ℕ) = n - 1
      · simp only [heq1, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, e1]
      · by_cases heq2 : (i : ℕ) = n
        · have h6 : ¬ (n < n - 1) := by omega
          have h7 : ¬ (n = n - 1) := by omega
          simp only [heq2, h6, ↓reduceDIte, h7, ↓reduceIte, e1, e2, MvPolynomial.eval₂Hom_X', pointEval,
            Order.lt_add_one_iff, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, v, φF, x']
        · have hi : (i : ℕ) = n + 1 := by omega
          have h6 : ¬ (n + 1 < n - 1) := by omega
          have h7 : ¬ (n + 1 = n - 1) := by omega
          have h8 : ¬ (n + 1 = n) := by omega
          have h9 : ¬ (n + 2 < n + 1) := by omega
          have h10 : ¬ (n + 2 = n + 1) := by omega
          simp only [hi, h6, ↓reduceDIte, h7, ↓reduceIte, Nat.add_eq_left, one_ne_zero, e1, e2,
            MvPolynomial.eval₂Hom_X', pointEval, Order.lt_add_one_iff, Order.add_one_le_iff, add_lt_iff_neg_left, not_lt_zero,
            v, φF, x']

  rfl

lemma eval_embedP_Sn (m : ℕ) (hm : 3 ≤ m) (x : Fin m → F) (a b : F) :
    (Polynomial.map
      (MvPolynomial.eval₂Hom (Int.castRingHom F)
        (fun j : Fin (m+3) =>
          if h : (j : ℕ) < m then x ⟨j, h⟩
          else if (j : ℕ) = m + 1 then a else b))
      (embedP (m+1) (Sn m))).eval (x ⟨m - 1, by omega⟩) =
    MvPolynomial.eval₂ (Int.castRingHom F)
      (pointEval m x a b) (Sn m) := by
  have e1 : m + 1 - 2 = m - 1 := by omega
  have e2 : m + 1 - 1 = m := by omega
  rw [eval_map_embedP (m+1) (by omega)]
  congr 1
  funext i
  by_cases hlt : (i : ℕ) < m - 1
  · have h1 : (i : ℕ) < m := by omega
    simp [pointEval, e1, hlt, h1]
  · by_cases heq : (i : ℕ) = m - 1
    · have h1 : (i : ℕ) < m := by omega
      have hne0 : m ≠ 0 := by omega
      have hne : m - 1 ≠ m := by omega
      simp [pointEval, e1, heq, hne0, hne]
    · by_cases heq1 : (i : ℕ) = m
      · have h1 : ¬ m < m - 1 := by omega
        have h2 : m ≠ m - 1 := by omega
        simp [pointEval, e1, e2, heq1, h1, h2]
      · have hi : (i : ℕ) = m + 1 := by omega
        have h1 : ¬ m + 1 < m - 1 := by omega
        have h2 : m + 1 ≠ m - 1 := by omega
        have h3 : ¬ m + 1 + 1 < m := by omega
        have h4 : m + 1 + 1 ≠ m + 1 := by omega
        simp [pointEval, e1, e2, hi, h1, h2, h3]

lemma map_embedP_prev (m : ℕ) (hm : 3 ≤ m) (x : Fin m → F) (a b : F) :
    (embedP (m+1) (Sn m)).map (psi (m+1) x a b) =
      (Polynomial.map
        (MvPolynomial.eval₂Hom (Int.castRingHom F)
          (fun i : Fin (m+3) =>
            if h : (i : ℕ) < m then x ⟨i, h⟩
            else if (i : ℕ) = m + 1 then a else b))
        (embedP (m+1) (Sn m))).map Polynomial.C := by
  let φF : MvPolynomial (Fin (m+3)) ℤ →+* F :=
    MvPolynomial.eval₂Hom (Int.castRingHom F)
      (fun i : Fin (m+3) =>
        if h : (i : ℕ) < m then x ⟨i, h⟩
        else if (i : ℕ) = m + 1 then a else b)
  have h : ∀ j : Fin (m+3), (j : ℕ) ≠ (m+1) - 1 →
      psi (m+1) x a b (MvPolynomial.X j) = Polynomial.C (φF (MvPolynomial.X j)) := by
    intro j hj
    by_cases hlt : (j : ℕ) < m
    · simp [psi, φF, hlt]
    · by_cases heq : (j : ℕ) = m
      · exact (hj heq).elim
      · by_cases heq1 : (j : ℕ) = m + 1
        · simp [psi, φF, heq1]
        · have heq' : (j : ℕ) = m + 2 := by omega
          simp [psi, φF, heq']
  simpa using map_embedP_gen (m+1) (by omega) (Sn m) (psi (m+1) x a b) φF h

theorem coeff_top_Sn_eq_sq_prev {F : Type*} [Field F] (n : ℕ) (hn : 4 ≤ n)
    (x : Fin (n - 1) → F) (a b : F) :
    let P : Polynomial F := Polynomial.map
      (MvPolynomial.eval₂Hom (Int.castRingHom F)
        (M1SemaevEval.pointEval (n+1) (fun i => if h : (i : ℕ) < n - 1 then x ⟨i, h⟩ else 0) a b))
      (M1SemaevSn.embedP (n + 1) (M1SemaevSn.Sn n))
    ∃ u : ℤˣ, P.coeff (2 ^ (n - 2)) = (u : F) *
      (MvPolynomial.eval₂ (Int.castRingHom F)
        (M1SemaevEval.pointEval (n - 1) x a b) (M1SemaevSn.Sn (n - 1))) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  dsimp only
  let ψ : MvPolynomial (Fin (k+6)) ℤ →+* Polynomial F := psi (k+4) x a b
  let f : Polynomial (MvPolynomial (Fin (k+6)) ℤ) := embedP (k+4) (Sn (k+3))
  let g : Polynomial (MvPolynomial (Fin (k+6)) ℤ) := embedQ (k+4)
  let e : ℕ := 2 ^ (k+1)
  let xk : F := x ⟨k+2, by omega⟩
  let φFf : MvPolynomial (Fin (k+6)) ℤ →+* F :=
    MvPolynomial.eval₂Hom (Int.castRingHom F)
      (fun j : Fin (k+6) =>
        if h : (j : ℕ) < k+3 then x ⟨j, h⟩
        else if (j : ℕ) = k+4 then a else b)
  let p : Polynomial F := Polynomial.map φFf f
  have hf : f.map ψ = p.map Polynomial.C := by
    have h := map_embedP_prev (m := k+3) (by omega) x a b
    simpa [f, p, φFf, ψ] using h
  have hg : g.map ψ = qmono xk a b := by
    have h := map_embedQ_eq_qmono (N := k+4) (by omega) x a b
    simpa [g, xk, ψ] using h
  have hrec : Sn (k+4) = Polynomial.resultant f g e 2 := by
    conv_lhs => unfold Sn
    rw [show (k+4) - 3 = k+1 by omega]
  have hpsi : ψ (Sn (k+4)) =
      Polynomial.resultant (p.map Polynomial.C) (qmono xk a b) e 2 := by
    rw [hrec]
    rw [← Polynomial.resultant_map_map (f := f) (g := g) (m := e) (n := 2) ψ]
    rw [hf, hg]
  have hP : Polynomial.map
      (MvPolynomial.eval₂Hom (Int.castRingHom F)
        (pointEval (k+5) (fun i : Fin (k+5) =>
          if h : (i : ℕ) < (k+4) - 1 then x ⟨i, h⟩ else 0) a b))
      (embedP (k+5) (Sn (k+4))) =
      Polynomial.resultant (p.map Polynomial.C) (qmono xk a b) e 2 := by
    rw [← map_embedP_Sn (n := k+4) (by omega) x a b]
    exact hpsi
  have hqdeg : ∀ i, ((qmono xk a b).coeff i).natDegree ≤ 2 :=
    natDegree_coeff_qmono_le xk a b
  have hpdeg : p.natDegree ≤ e := by
    refine (Polynomial.natDegree_map_le (p := f) (f := φFf)).trans ?_
    simpa [e] using natDegree_embedP_Sn_le k
  have heval : p.eval xk =
      MvPolynomial.eval₂ (Int.castRingHom F) (pointEval (k+3) x a b) (Sn (k+3)) := by
    have h := eval_embedP_Sn (m := k+3) (by omega) x a b
    simpa [p, f, φFf, xk] using h
  have ht : tcoeff (qmono xk a b) = sqmono xk := by
    ext i
    rw [coeff_tcoeff, hA]
  refine ⟨1, ?_⟩
  rw [hP]
  have hexp : 2 ^ ((k+4) - 2) = 2 * e := by
    rw [show (k+4) - 2 = k+2 by omega]
    rw [show k+2 = (k+1)+1 by omega, pow_succ]
    simp [e, mul_comm]
  rw [hexp, coeff_resultant_param p (qmono xk a b) e hqdeg]
  rw [ht, sqmono_eq]
  rw [resultant_X_sub_C_pow_right p xk e 2 hpdeg]
  rw [heval]
  have hsign : (-1 : F) ^ (e * 2) = 1 := by
    rw [mul_comm, pow_mul]
    simp
  rw [hsign]
  simp

lemma map_embedP_congr_eval {S : Type*} [CommRing S] (N : ℕ)
    (p : MvPolynomial (Fin (N+1)) ℤ) (v w : Fin (N+2) → S)
    (h : ∀ i : Fin (N+2), (i:ℕ) ≠ N-2 → (i:ℕ) ≠ N-1 → v i = w i) :
    Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v) (embedP N p) =
    Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) w) (embedP N p) := by
  unfold embedP
  rw [show Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (embedPVar N) p)
      = (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v))
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (embedPVar N) p) from rfl]
  rw [show Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) w)
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (embedPVar N) p)
      = (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) w))
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (embedPVar N) p) from rfl]
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext z
    simp
  · funext i
    unfold embedPVar
    split_ifs with h1 h2 h3
    · have hival : ((Fin.castLE (by omega) i : Fin (N + 2)):ℕ) = (i:ℕ) := by
        simp [Fin.val_castLE]
      have hi1 : ((Fin.castLE (by omega) i : Fin (N + 2)):ℕ) ≠ N-2 := by omega
      have hi2 : ((Fin.castLE (by omega) i : Fin (N + 2)):ℕ) ≠ N-1 := by omega
      simp [h (Fin.castLE (by omega) i) hi1 hi2]
    · simp
    · have hN1 : (N:ℕ) ≠ N-2 := by omega
      have hN2 : (N:ℕ) ≠ N-1 := by omega
      simp [h ⟨N, by omega⟩ hN1 hN2]
    · have hN1 : (N+1:ℕ) ≠ N-2 := by omega
      have hN2 : (N+1:ℕ) ≠ N-1 := by omega
      simp [h ⟨N+1, by omega⟩ hN1 hN2]
  · rfl

lemma natDegree_map_embedQ_lt_two {S : Type*} [CommRing S] (N : ℕ)
    (v : Fin (N+2) → S) (h : v ⟨N-2, by omega⟩ = v ⟨N-1, by omega⟩) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v) (embedQ N)).natDegree < 2 := by
  let φv : MvPolynomial (Fin (N+2)) ℤ →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) v
  have hmain : Polynomial.map φv (embedQ N) =
      MvPolynomial.eval₂Hom ((Polynomial.C).comp (Int.castRingHom S))
        ![(Polynomial.C (v ⟨N-2, by omega⟩)), (Polynomial.C (v ⟨N-1, by omega⟩)), Polynomial.X,
          (Polynomial.C (v ⟨N, by omega⟩)), (Polynomial.C (v ⟨N+1, by omega⟩))] S3 := by
    rw [embedQ]
    rw [show Polynomial.map φv
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (embedQVar N) S3)
        = (Polynomial.mapRingHom φv)
          (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (embedQVar N) S3) from rfl]
    rw [MvPolynomial.map_eval₂Hom]
    rw [show (fun i => (Polynomial.mapRingHom φv) (embedQVar N i)) =
        ![(Polynomial.C (v ⟨N-2, by omega⟩)), (Polynomial.C (v ⟨N-1, by omega⟩)), Polynomial.X,
          (Polynomial.C (v ⟨N, by omega⟩)), (Polynomial.C (v ⟨N+1, by omega⟩))] by
      funext i
      fin_cases i <;> simp [φv, embedQVar, Polynomial.map_C, Polynomial.map_X]]
    rw [show ((Polynomial.mapRingHom φv).comp
        ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)))
        = (Polynomial.C).comp (Int.castRingHom S) by
      ext z
      simp [φv]]
  rw [hmain]
  simp only [S3, X0, X1, X2, X3, X4]
  rw [h]
  simp
  compute_degree

lemma natDegree_map_embedP_Sn3_lt_two {S : Type*} [CommRing S] (v : Fin 6 → S)
    (h : v 0 = v 1) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
      (embedP 4 (Sn 3))).natDegree < 2 := by
  change (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
    (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 6) ℤ))
      (embedPVar 4) (Sn 3))).natDegree < 2
  have hSn3 : Sn 3 = S3 := by simp [Sn]
  rw [hSn3]
  rw [show Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v) =
      ⇑(Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v)) from rfl]
  rw [MvPolynomial.map_eval₂Hom (φ := Polynomial.mapRingHom
    (MvPolynomial.eval₂Hom (Int.castRingHom S) v))]
  simp [Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_X',
    embedPVar, S3, X0, X1, X2, X3, X4]
  simp [h]
  compute_degree

theorem Sn_eq_zero_of_sum_zero_uncond {F : Type*} [Field F] [DecidableEq F]
    (N : ℕ) (hN : 3 ≤ N) (a b : F) (x y : Fin N → F)
    (hns : ∀ i, (shortWeierstrass a b).Nonsingular (x i) (y i))
    (hsum : (∑ i : Fin N, WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)) = 0) :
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
      by_cases hS0 : S = 0
      · -- zero prefix: top Sylvester row vanishes
        let x2 : Fin (m + 2) → F := fun i => x ⟨i, by omega⟩
        have hx2 : (fun i : Fin (m + 2) => x (Fin.castLE (by omega) i)) = x2 := by
          funext i
          apply congrArg x
          ext
          simp [Fin.val_castLE]
        have hsum2 : (∑ i : Fin (m + 2), WeierstrassCurve.Affine.Point.some
            (x (Fin.castLE (by omega) i)) (y (Fin.castLE (by omega) i))
            (hns (Fin.castLE (by omega) i))) = 0 := by
          simpa [S, P, W] using hS0
        have hlast : P ⟨m + 2, by omega⟩ + P ⟨m + 3, by omega⟩ = 0 := by
          rw [hS0, zero_add] at hsplit
          exact hsplit
        have hb : P ⟨m + 3, by omega⟩ = -P ⟨m + 2, by omega⟩ := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_comm] using hlast
        have hxlast : x ⟨m + 2, by omega⟩ = x ⟨m + 3, by omega⟩ := by
          have h := hb
          simp only [P, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq] at h
          exact h.1.symm
        let v := pointEval (m + 4) x a b
        let φc : MvPolynomial (Fin (m + 6)) ℤ →+* F :=
          MvPolynomial.eval₂Hom (Int.castRingHom F) v
        let Pp : Polynomial F := Polynomial.map φc (embedP (m + 4) (Sn (m + 3)))
        let Qp : Polynomial F := Polynomial.map φc (embedQ (m + 4))
        have hw : ∀ i : Fin (m + 6), (i : ℕ) ≠ (m + 4) - 2 → (i : ℕ) ≠ (m + 4) - 1 →
            v i = pointEval (m + 4) (fun j : Fin (m + 4) =>
              if h : (j : ℕ) < (m + 3) - 1 then x ⟨j, by omega⟩ else 0) a b i := by
          intro i hi1 hi2
          by_cases hlt : (i : ℕ) < m + 4
          · have hlt2 : (i : ℕ) < (m + 3) - 1 := by omega
            simp only [v, pointEval, hlt, hlt2, ↓reduceDIte]
          · have hge : (i : ℕ) ≥ m + 4 := by omega
            have heq : (i : ℕ) = m + 4 ∨ (i : ℕ) = m + 5 := by omega
            rcases heq with heq | heq
            · have hi : i = ⟨m + 4, by omega⟩ := Fin.ext heq
              rw [hi]
              simp [v, pointEval]
            · have hi : i = ⟨m + 5, by omega⟩ := Fin.ext heq
              rw [hi]
              simp [v, pointEval]
        have hPp_eq : Pp = Polynomial.map
            (MvPolynomial.eval₂Hom (Int.castRingHom F)
              (pointEval (m + 4) (fun j : Fin (m + 4) =>
                if h : (j : ℕ) < (m + 3) - 1 then x ⟨j, by omega⟩ else 0) a b))
            (embedP (m + 4) (Sn (m + 3))) := by
          simp only [Pp, φc]
          exact map_embedP_congr_eval (m + 4) (Sn (m + 3)) v _ hw
        have hPdeg : Pp.natDegree < 2 ^ (m + 1) := by
          by_cases hm0 : m = 0
          · subst hm0
            have hx01 : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
              have hfirst : P ⟨0, by omega⟩ + P ⟨1, by omega⟩ = 0 := by
                simpa [S, P, W, Fin.sum_univ_two] using hS0
              have hb0 : P ⟨1, by omega⟩ = -P ⟨0, by omega⟩ := by
                rw [eq_neg_iff_add_eq_zero]
                simpa [add_comm] using hfirst
              have h := hb0
              simp only [P, WeierstrassCurve.Affine.Point.neg_some,
                WeierstrassCurve.Affine.Point.some.injEq] at h
              exact h.1.symm
            have hv01 : v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := by
              simpa [v, pointEval] using hx01
            simpa [Pp, φc] using natDegree_map_embedP_Sn3_lt_two v hv01
          · have hcoeff : Pp.coeff (2 ^ (m + 1)) = 0 := by
              rw [hPp_eq]
              obtain ⟨u, hu⟩ := coeff_top_Sn_eq_sq_prev (F := F) (n := m + 3) (by omega)
                (fun j : Fin ((m + 3) - 1) => x ⟨j, by omega⟩) a b
              rw [show (m + 3) - 2 = m + 1 by omega] at hu
              have hzero_cast : MvPolynomial.eval₂ (Int.castRingHom F)
                  (pointEval (m + 2) (fun i : Fin (m + 2) =>
                    x (Fin.castLE (by omega) i)) a b) (Sn (m + 2)) = 0 := by
                rcases m with _ | _ | k
                · simp [Sn]
                · have h3 := ih 3 (by omega) (by omega)
                    (fun i : Fin 3 => x (Fin.castLE (by omega) i))
                    (fun i : Fin 3 => y (Fin.castLE (by omega) i))
                    (fun i : Fin 3 => hns (Fin.castLE (by omega) i)) hsum2
                  simpa using h3
                · have h4 := ih (k + 4) (by omega) (by omega)
                    (fun i : Fin (k + 4) => x (Fin.castLE (by omega) i))
                    (fun i : Fin (k + 4) => y (Fin.castLE (by omega) i))
                    (fun i : Fin (k + 4) => hns (Fin.castLE (by omega) i)) hsum2
                  simpa using h4
              have hzero : MvPolynomial.eval₂ (Int.castRingHom F)
                  (pointEval (m + 2) x2 a b) (Sn (m + 2)) = 0 := by
                simpa [hx2] using hzero_cast
              have hzero' : MvPolynomial.eval₂ (Int.castRingHom F)
                  (pointEval ((m + 3) - 1) (fun j : Fin ((m + 3) - 1) => x ⟨j, by omega⟩) a b)
                  (Sn ((m + 3) - 1)) = 0 := by
                simpa using hzero
              rw [hu, hzero']
              simp
            have hPdeg_le : Pp.natDegree ≤ 2 ^ (m + 1) := by
              refine (Polynomial.natDegree_map_le (p := embedP (m + 4) (Sn (m + 3)))
                (f := φc)).trans ?_
              simpa using natDegree_embedP_Sn_le m
            have hkpos : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) _
            obtain ⟨k', hk'⟩ : ∃ k', 2 ^ (m + 1) = k' + 1 := ⟨2 ^ (m + 1) - 1, by omega⟩
            rw [hk', Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro N hN
            by_cases hNk : N = k' + 1
            · subst hNk
              rw [← hk']
              exact hcoeff
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg_le (by omega))
        have hQdeg_le : Qp.natDegree ≤ 2 := by
          refine (Polynomial.natDegree_map_le (p := embedQ (m + 4)) (f := φc)).trans ?_
          simpa using natDegree_embedQ_le m
        have hQdeg : Qp.natDegree < 2 := by
          have hv_eq : v ⟨(m + 4) - 2, by omega⟩ = v ⟨(m + 4) - 1, by omega⟩ := by
            simpa [v, pointEval] using hxlast
          simpa [Qp, φc] using natDegree_map_embedQ_lt_two (N := m + 4) v hv_eq
        have hSn : Sn (m + 4) = Polynomial.resultant
            (embedP (m + 4) (Sn (m + 3))) (embedQ (m + 4)) (2 ^ ((m + 4) - 3)) 2 := by
          conv_lhs => unfold Sn
        rw [hSn, show (m + 4) - 3 = m + 1 by omega]
        change φc (Polynomial.resultant (embedP (m + 4) (Sn (m + 3)))
          (embedQ (m + 4)) (2 ^ (m + 1)) 2) = 0
        rw [← Polynomial.resultant_map_map (f := embedP (m + 4) (Sn (m + 3)))
          (g := embedQ (m + 4)) (m := 2 ^ (m + 1)) (n := 2) φc]
        exact Polynomial.resultant_eq_zero_of_lt_lt Pp Qp (2 ^ (m + 1)) 2 hPdeg hQdeg
      · -- nonzero prefix: proceed as in the haff proof
        obtain ⟨xS, yS, hSns, hS'⟩ : ∃ (xS yS : F) (hSns : W.Nonsingular xS yS),
          S = WeierstrassCurve.Affine.Point.some xS yS hSns := by
          cases h : S with
          | zero => exact absurd h hS0
          | some xS yS hSns => exact ⟨xS, yS, hSns, rfl⟩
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
        have hrec : MvPolynomial.eval₂ (Int.castRingHom F) (pointEval (m + 3) x' a b)
            (Sn (m + 3)) = 0 :=
          ih (m + 3) (by omega) (by omega) x' y' hns' hsum'
        have hsplit3 : S + P ⟨m + 2, by omega⟩ + P ⟨m + 3, by omega⟩ = 0 := hsplit
        have hS3sum : P ⟨m + 2, by omega⟩ + P ⟨m + 3, by omega⟩ + S = 0 := by
          simpa [add_assoc, add_comm, add_left_comm] using hsplit3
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
          exact hrec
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


variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

omit [IsAlgClosed K] [DecidableEq K] in
lemma nonsingular_short_iff (a b x y : K) :
    (shortWeierstrass a b).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x + b ∧ (3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', shortWeierstrass_equation]
  simp only [shortWeierstrass, zero_mul, mul_zero, add_zero]
  constructor
  · rintro ⟨hEq, h | h⟩
    · refine ⟨hEq, Or.inl ?_⟩
      intro hzero
      apply h
      linear_combination -hzero
    · refine ⟨hEq, Or.inr ?_⟩
      intro hzero
      apply h
      linear_combination hzero
  · rintro ⟨hEq, h | h⟩
    · refine ⟨hEq, Or.inl ?_⟩
      intro hzero
      apply h
      linear_combination -hzero
    · refine ⟨hEq, Or.inr ?_⟩
      intro hzero
      apply h
      linear_combination hzero

omit [IsAlgClosed K] [DecidableEq K] in
lemma disc_zero_of_common_root_cubic (a b x : K)
    (hx : x ^ 3 + a * x + b = 0) (hder : 3 * x ^ 2 + a = 0) :
    4 * a ^ 3 + 27 * b ^ 2 = 0 := by
  have ha : a = -3 * x ^ 2 := by linear_combination hder
  have hb : b = 2 * x ^ 3 := by
    rw [ha] at hx
    linear_combination hx
  rw [ha, hb]
  ring

lemma exists_nonsingular_y (a b x : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ y : K, (shortWeierstrass a b).Nonsingular x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a * x + b) (show 0 < 2 by norm_num)
  refine ⟨y, ?_⟩
  rw [nonsingular_short_iff]
  refine ⟨?_, ?_⟩
  · simpa [pow_two] using hy
  · by_cases h3 : 3 * x ^ 2 + a = 0
    · right
      have hyne : y ≠ 0 := by
        intro hy0
        have hx : x ^ 3 + a * x + b = 0 := by
          simpa [hy0] using hy.symm
        exact hΔ (disc_zero_of_common_root_cubic a b x hx h3)
      intro h2y
      exact hyne ((mul_eq_zero.mp h2y).resolve_left hchar2)
    · left
      exact h3


omit [IsAlgClosed K] in
lemma nonsingular_of_equation (a b x y : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hEq : y ^ 2 = x ^ 3 + a * x + b) :
    (shortWeierstrass a b).Nonsingular x y := by
  rw [nonsingular_short_iff]
  refine ⟨hEq, ?_⟩
  by_cases hy : y = 0
  · left
    intro hder
    have hx : x ^ 3 + a * x + b = 0 := by
      simpa [hy] using hEq.symm
    exact hΔ (disc_zero_of_common_root_cubic a b x hx hder)
  · right
    intro h2y
    exact hy ((mul_eq_zero.mp h2y).resolve_left hchar2)

lemma s3_addX_self (a b x z : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hS3 : S3F x x z a b = 0) :
    ∃ y : K, ∃ hns : (shortWeierstrass a b).Nonsingular x y,
      (WeierstrassCurve.Affine.Point.some x y hns +
        WeierstrassCurve.Affine.Point.some x y hns).xRep = ![z, 1] := by
  let W := shortWeierstrass a b
  have hcurve_ne : x ^ 3 + a * x + b ≠ 0 := by
    intro hcurve
    have hder_ne : 3 * x ^ 2 + a ≠ 0 := by
      intro hder
      exact hΔ (disc_zero_of_common_root_cubic a b x hcurve hder)
    have hident : S3F x x z a b =
        (3 * x ^ 2 + a) ^ 2 - (8 * x + 4 * z) * (x ^ 3 + a * x + b) := by
      unfold S3F
      ring
    rw [hident, hcurve] at hS3
    have hsq : (3 * x ^ 2 + a) ^ 2 = 0 := by simpa using hS3
    have hsq' : (3 * x ^ 2 + a) * (3 * x ^ 2 + a) = 0 := by
      simpa [pow_two] using hsq
    exact hder_ne (mul_self_eq_zero.mp hsq')
  obtain ⟨y, hns⟩ := exists_nonsingular_y a b x hchar2 hΔ
  have hEq : y ^ 2 = x ^ 3 + a * x + b := (nonsingular_short_iff a b x y).mp hns |>.1
  have hy_ne : y ≠ 0 := by
    intro hy
    apply hcurve_ne
    simpa [hy] using hEq.symm
  have h2y : 2 * y ≠ 0 := by
    intro h2
    exact hy_ne ((mul_eq_zero.mp h2).resolve_left hchar2)
  have hy_neg : y ≠ W.negY x y := by
    rw [show W.negY x y = -y by simp [W, shortWeierstrass]]
    intro h
    apply h2y
    calc
      2 * y = y + y := by ring
      _ = 0 := by linear_combination h
  have hslope : W.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne (hx := rfl) hy_neg]
    simp only [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
    rw [show y - (-y - 0 * x - 0) = 2 * y by ring]
    field_simp [h2y]
    ring
  have hrel : (3 * x ^ 2 + a) ^ 2 = 4 * y ^ 2 * (z + 2 * x) := by
    have hident : S3F x x z a b =
        (3 * x ^ 2 + a) ^ 2 - (8 * x + 4 * z) * (x ^ 3 + a * x + b) := by
      unfold S3F
      ring
    rw [hident, ← hEq] at hS3
    linear_combination hS3
  have haddX : W.addX x x (W.slope x x y y) = z := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, W, shortWeierstrass, zero_mul, add_zero]
    field_simp [h2y]
    linear_combination hrel
  refine ⟨y, hns, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (W := W) (h₁ := hns) hy_neg]
  rw [WeierstrassCurve.Affine.Point.xRep_some]
  rw [haddX]


lemma s3_addX_ne_l_zero (a b x1 x2 z : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hx : x1 ≠ x2) (hz : z = -x1 - x2)
    (hS3 : S3F x1 x2 z a b = 0) :
    ∃ y1 : K, ∃ y2 : K,
      ∃ h1 : (shortWeierstrass a b).Nonsingular x1 y1,
      ∃ h2 : (shortWeierstrass a b).Nonsingular x2 y2,
      (WeierstrassCurve.Affine.Point.some x1 y1 h1 +
        WeierstrassCurve.Affine.Point.some x2 y2 h2).xRep = ![z, 1] := by
  let W := shortWeierstrass a b
  rw [hz] at hS3
  have hF : a + x1 ^ 2 + x1 * x2 + x2 ^ 2 = 0 := by
    have hident : S3F x1 x2 (-x1 - x2) a b = (a + x1 ^ 2 + x1 * x2 + x2 ^ 2) ^ 2 := by
      unfold S3F
      ring
    rw [hident] at hS3
    have hsq : (a + x1 ^ 2 + x1 * x2 + x2 ^ 2) *
        (a + x1 ^ 2 + x1 * x2 + x2 ^ 2) = 0 := by
      simpa [pow_two] using hS3
    exact mul_self_eq_zero.mp hsq
  obtain ⟨y1, h1⟩ := exists_nonsingular_y a b x1 hchar2 hΔ
  have hEq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b :=
    (nonsingular_short_iff a b x1 y1).mp h1 |>.1
  have hEq2 : y1 ^ 2 = x2 ^ 3 + a * x2 + b := by
    linear_combination hEq1 + (x1 - x2) * hF
  have h2 : W.Nonsingular x2 y1 :=
    nonsingular_of_equation a b x2 y1 hchar2 hΔ hEq2
  have hslope : W.slope x1 x2 y1 y1 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne (W := W) hx]
    ring
  have haddX : W.addX x1 x2 (W.slope x1 x2 y1 y1) = z := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, W, shortWeierstrass, zero_mul, add_zero]
    linear_combination -hz
  refine ⟨y1, y1, h1, h2, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (W := W) (h₁ := h1) (h₂ := h2) hx]
  rw [WeierstrassCurve.Affine.Point.xRep_some]
  rw [haddX]

omit [IsAlgClosed K] in
lemma s3_addX_ne_l_ne (a b x1 x2 z l : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hx : x1 ≠ x2) (hl : l ≠ 0) (hz : z = l ^ 2 - x1 - x2)
    (hS3 : S3F x1 x2 z a b = 0) :
    ∃ y1 : K, ∃ y2 : K,
      ∃ h1 : (shortWeierstrass a b).Nonsingular x1 y1,
      ∃ h2 : (shortWeierstrass a b).Nonsingular x2 y2,
      (WeierstrassCurve.Affine.Point.some x1 y1 h1 +
        WeierstrassCurve.Affine.Point.some x2 y2 h2).xRep = ![z, 1] := by
  let W := shortWeierstrass a b
  let y1 : K := (a + l ^ 2 * x1 - l ^ 2 * x2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) / (2 * l)
  let y2 : K := y1 + l * (x2 - x1)
  have h2l : 2 * l ≠ 0 := by
    intro h0
    exact hl ((mul_eq_zero.mp h0).resolve_left hchar2)
  have h4 : (4 : K) ≠ 0 := by
    have h4' : (4 : K) = 2 * 2 := by norm_num
    rw [h4']
    exact mul_ne_zero hchar2 hchar2
  have h4l : (4 : K) * l ^ 2 ≠ 0 :=
    mul_ne_zero h4 (pow_ne_zero 2 hl)
  have hz' : z = l ^ 2 - x1 - x2 := hz
  have hS3' : S3F x1 x2 (l ^ 2 - x1 - x2) a b = 0 := by
    rwa [← hz']
  have hid : (2 * l * y1) ^ 2 - 4 * l ^ 2 * (x1 ^ 3 + a * x1 + b) =
      S3F x1 x2 (l ^ 2 - x1 - x2) a b := by
    unfold y1 S3F
    field_simp [h2l]
    ring
  have hEq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := by
    have hzero : (2 * l * y1) ^ 2 - 4 * l ^ 2 * (x1 ^ 3 + a * x1 + b) = 0 := by
      rw [hid, hS3']
    have hfac : 4 * l ^ 2 * (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) = 0 := by
      linear_combination hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h4l)
  let F1 : K := a + l ^ 2 * x1 - l ^ 2 * x2 - 2 * l * y1 + x1 ^ 2 + x1 * x2 + x2 ^ 2
  have hF1 : F1 = 0 := by
    unfold F1 y1
    field_simp [h2l]
    ring
  have hid2 : y2 ^ 2 - (x2 ^ 3 + a * x2 + b) =
      (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) + (x1 - x2) * F1 := by
    unfold y2 F1
    ring
  have hEq2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b := by
    have hzero : y2 ^ 2 - (x2 ^ 3 + a * x2 + b) = 0 := by
      rw [hid2, hEq1, hF1]
      ring
    exact sub_eq_zero.mp hzero
  have h1 : W.Nonsingular x1 y1 :=
    nonsingular_of_equation a b x1 y1 hchar2 hΔ hEq1
  have h2 : W.Nonsingular x2 y2 :=
    nonsingular_of_equation a b x2 y2 hchar2 hΔ hEq2
  have hxsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hslope : W.slope x1 x2 y1 y2 = l := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne (W := W) hx]
    unfold y2
    field_simp [hxsub]
    ring
  have haddX : W.addX x1 x2 (W.slope x1 x2 y1 y2) = z := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, W, shortWeierstrass, zero_mul, add_zero]
    linear_combination -hz'
  refine ⟨y1, y2, h1, h2, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (W := W) (h₁ := h1) (h₂ := h2) hx]
  rw [WeierstrassCurve.Affine.Point.xRep_some]
  rw [haddX]


lemma exists_add_some_xRep_of_S3F_eq_zero (a b x1 x2 z : K)
    (hchar2 : (2 : K) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hS3 : S3F x1 x2 z a b = 0) :
    ∃ y1 : K, ∃ y2 : K,
      ∃ h1 : (shortWeierstrass a b).Nonsingular x1 y1,
      ∃ h2 : (shortWeierstrass a b).Nonsingular x2 y2,
      (WeierstrassCurve.Affine.Point.some x1 y1 h1 +
        WeierstrassCurve.Affine.Point.some x2 y2 h2).xRep = ![z, 1] := by
  by_cases hx : x1 = x2
  · subst x2
    obtain ⟨y, h, hxy⟩ := s3_addX_self a b x1 z hchar2 hΔ hS3
    exact ⟨y, y, h, h, by simpa using hxy⟩
  · obtain ⟨l, hl2⟩ := IsAlgClosed.exists_pow_nat_eq (z + x1 + x2)
      (show 0 < 2 by norm_num)
    have hz : z = l ^ 2 - x1 - x2 := by linear_combination -hl2
    by_cases hl : l = 0
    · have hz0 : z = -x1 - x2 := by
        rw [hl] at hl2
        linear_combination -hl2
      exact s3_addX_ne_l_zero a b x1 x2 z hchar2 hΔ hx hz0 hS3
    · exact s3_addX_ne_l_ne a b x1 x2 z l hchar2 hΔ hx hl hz hS3


lemma resultant_eq_zero_common_or_deg_lt {K : Type*} [Field K] [IsAlgClosed K]
    (f g : K[X]) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hres : Polynomial.resultant f g m n = 0) :
    (∃ r : K, f.eval r = 0 ∧ g.eval r = 0) ∨
      (f.natDegree < m ∧ g.natDegree < n) := by
  by_cases hdeg : f.natDegree < m ∧ g.natDegree < n
  · exact Or.inr hdeg
  · left
    have hf_or_g : f.natDegree = m ∨ g.natDegree = n := by omega
    rcases hf_or_g with hfm | hgn
    · have hfne : f ≠ 0 := by
        rintro rfl
        simp at hfm
        omega
      have hprod : (f.roots.map g.eval).prod = 0 := by
        have hp := resultant_eq_prod_eval (f := f) (g := g) (n := n) hg
          (IsAlgClosed.splits f)
        rw [hfm] at hp
        rw [hp] at hres
        have hlc : f.leadingCoeff ^ n ≠ 0 :=
          pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hfne)
        exact (mul_eq_zero.mp hres).resolve_left hlc
      have hmem : (0 : K) ∈ f.roots.map g.eval := by
        rwa [Multiset.prod_eq_zero_iff] at hprod
      obtain ⟨r, hr, hgr⟩ := Multiset.mem_map.mp hmem
      exact ⟨r, by simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hr,
        by simpa [Polynomial.IsRoot] using hgr⟩
    · have hgne : g ≠ 0 := by
        rintro rfl
        simp at hgn
        omega
      have hres' : Polynomial.resultant g f n m = 0 := by
        rw [Polynomial.resultant_comm] at hres
        exact (mul_eq_zero.mp hres).resolve_left
          (pow_ne_zero _ (by norm_num : (-1 : K) ≠ 0))
      have hprod : (g.roots.map f.eval).prod = 0 := by
        have hp := resultant_eq_prod_eval (f := g) (g := f) (n := m) hf
          (IsAlgClosed.splits g)
        rw [hgn] at hp
        rw [hp] at hres'
        have hlc : g.leadingCoeff ^ m ≠ 0 :=
          pow_ne_zero m (Polynomial.leadingCoeff_ne_zero.mpr hgne)
        exact (mul_eq_zero.mp hres').resolve_left hlc
      have hmem : (0 : K) ∈ g.roots.map f.eval := by
        rwa [Multiset.prod_eq_zero_iff] at hprod
      obtain ⟨r, hr, hfr⟩ := Multiset.mem_map.mp hmem
      exact ⟨r, by simpa [Polynomial.IsRoot] using hfr,
        by simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hr⟩


end EllipticCoverage.M4Semaev

namespace EllipticCoverage.M4Semaev

lemma exists_sum_zero_of_prefix_append_two {K : Type*} [Field K] [DecidableEq K]
    (a b : K) (m : ℕ) (x : Fin (m + 4) → K)
    (ypre : Fin (m + 2) → K)
    (hnsPre : ∀ i : Fin (m + 2),
      (shortWeierstrass a b).Nonsingular (x (Fin.castAdd 2 i)) (ypre i))
    (ylast : Fin 2 → K)
    (hnsLast : ∀ j : Fin 2,
      (shortWeierstrass a b).Nonsingular (x (Fin.natAdd (m + 2) j)) (ylast j))
    (hpre : (∑ i : Fin (m + 2),
        WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i)) (ypre i) (hnsPre i)) =
      - (∑ j : Fin 2,
        WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m + 2) j)) (ylast j) (hnsLast j))) :
    ∃ (y : Fin (m + 4) → K)
      (hns : ∀ i, (shortWeierstrass a b).Nonsingular (x i) (y i)),
      (∑ i : Fin (m + 4),
        WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)) = 0 := by
  let W := shortWeierstrass a b
  let yfull : Fin (m + 2 + 2) → K := Fin.append ypre ylast
  have hnsfull : ∀ i : Fin (m + 2 + 2), W.Nonsingular (x i) (yfull i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simpa [W, yfull] using hnsPre i
    · intro j
      fin_cases j
      · simpa [W, yfull] using hnsLast 0
      · simpa [W, yfull] using hnsLast 1
  let P : Fin (m + 2 + 2) → W.Point := fun i =>
    WeierstrassCurve.Affine.Point.some (x i) (yfull i) (hnsfull i)
  refine ⟨yfull, hnsfull, ?_⟩
  have hsplit := Fin.sum_univ_add (f := P) (a := m + 2) (b := 2)
  have hleft : (∑ i : Fin (m + 2), P (Fin.castAdd 2 i)) =
      ∑ i : Fin (m + 2),
        WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i)) (ypre i) (hnsPre i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [P, yfull]
  have hright : (∑ j : Fin 2, P (Fin.natAdd (m + 2) j)) =
      ∑ j : Fin 2,
        WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m + 2) j)) (ylast j) (hnsLast j) := by
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j <;> simp [P, yfull]
  rw [hsplit, hleft, hright, hpre]
  exact neg_add_cancel _

lemma exists_sum_zero_of_S3F_eq_zero {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (a b x0 x1 x2 : K) (hchar2 : (2 : K) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hS3 : S3F x0 x1 x2 a b = 0) :
    ∃ (y : Fin 3 → K)
      (hns : ∀ i, (shortWeierstrass a b).Nonsingular (![x0, x1, x2] i) (y i)),
      (∑ i : Fin 3,
        WeierstrassCurve.Affine.Point.some (![x0, x1, x2] i) (y i) (hns i)) = 0 := by
  let W := shortWeierstrass a b
  let xvec : Fin 3 → K := ![x0, x1, x2]
  obtain ⟨y0, y1, h0, h1, hrep⟩ :=
    exists_add_some_xRep_of_S3F_eq_zero a b x0 x1 x2 hchar2 hΔ hS3
  obtain ⟨y2, h2⟩ := exists_nonsingular_y a b x2 hchar2 hΔ
  let P01 : W.Point :=
    WeierstrassCurve.Affine.Point.some x0 y0 h0 +
      WeierstrassCurve.Affine.Point.some x1 y1 h1
  let P2 : W.Point := WeierstrassCurve.Affine.Point.some x2 y2 h2
  have hP01 : P01.xRep = ![x2, 1] := by simpa [P01] using hrep
  have hP2 : P2.xRep = ![x2, 1] := by simp [P2]
  have hxrep : P01.xRep = P2.xRep := by rw [hP01, hP2]
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with h | h
  · let y2' : K := W.negY x2 y2
    have h2' : W.Nonsingular x2 y2' := by
      change W.Nonsingular x2 (W.negY x2 y2)
      exact (WeierstrassCurve.Affine.nonsingular_neg (W' := W) (x := x2) (y := y2)).mpr h2
    let P2' : W.Point := WeierstrassCurve.Affine.Point.some x2 y2' h2'
    have hP2' : P2' = -P2 := by
      simp only [P2', P2]
      rw [WeierstrassCurve.Affine.Point.neg_some]
    let yvec : Fin 3 → K := ![y0, y1, y2']
    have hnsvec : ∀ i, (shortWeierstrass a b).Nonsingular (xvec i) (yvec i) := by
      intro i
      fin_cases i
      · simpa [xvec, yvec] using h0
      · simpa [xvec, yvec] using h1
      · simpa [xvec, yvec, W] using h2'
    refine ⟨yvec, hnsvec, ?_⟩
    have hsum : (∑ i : Fin 3,
          WeierstrassCurve.Affine.Point.some (xvec i) (yvec i) (hnsvec i)) =
          P01 + P2' := by
      simp [Fin.sum_univ_three, xvec, yvec, P01, P2']
    rw [hsum, hP2', h]
    exact add_neg_cancel P2
  · let yvec : Fin 3 → K := ![y0, y1, y2]
    have hnsvec : ∀ i, (shortWeierstrass a b).Nonsingular (xvec i) (yvec i) := by
      intro i
      fin_cases i
      · simpa [xvec, yvec] using h0
      · simpa [xvec, yvec] using h1
      · simpa [xvec, yvec] using h2
    refine ⟨yvec, hnsvec, ?_⟩
    have hsum : (∑ i : Fin 3,
          WeierstrassCurve.Affine.Point.some (xvec i) (yvec i) (hnsvec i)) =
          P01 + P2 := by
      simp [Fin.sum_univ_three, xvec, yvec, P01, P2]
    rw [hsum, h]
    exact neg_add_cancel P2



lemma coeff_two_eval_S3 {S : Type*} [Field S] (x1 x2 a0 b0 : S) :
    (MvPolynomial.eval₂Hom ((Polynomial.C).comp (Int.castRingHom S))
      ![Polynomial.C x1, Polynomial.C x2, Polynomial.X,
        Polynomial.C a0, Polynomial.C b0] M1TwoTorsionSemaev.S3).coeff 2 =
      (x1 - x2)^2 := by
  have hq : MvPolynomial.eval₂Hom ((Polynomial.C).comp (Int.castRingHom S))
      ![Polynomial.C x1, Polynomial.C x2, Polynomial.X,
        Polynomial.C a0, Polynomial.C b0] M1TwoTorsionSemaev.S3 =
      Polynomial.C ((x1 - x2)^2) * Polynomial.X^2 +
      Polynomial.C (-2 * ((x1 + x2) * (x1 * x2 + a0) + 2 * b0)) * Polynomial.X +
      Polynomial.C ((x1 * x2 - a0)^2 - 4 * b0 * (x1 + x2)) := by
    simp [M1TwoTorsionSemaev.S3, M1TwoTorsionSemaev.X0, M1TwoTorsionSemaev.X1,
      M1TwoTorsionSemaev.X2, M1TwoTorsionSemaev.X3, M1TwoTorsionSemaev.X4,
      map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval₂Hom_X']
    ring_nf
  rw [hq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num

lemma coeff_two_map_embedQ {S : Type*} [Field S] (N : ℕ) (hN : 2 ≤ N)
    (v : Fin (N+2) → S) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v) (M1SemaevSn.embedQ N)).coeff 2 =
      (v ⟨N-2, by omega⟩ - v ⟨N-1, by omega⟩)^2 := by
  let x1 : S := v ⟨N-2, by omega⟩
  let x2 : S := v ⟨N-1, by omega⟩
  let a0 : S := v ⟨N, by omega⟩
  let b0 : S := v ⟨N+1, by omega⟩
  have hq : Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
      (M1SemaevSn.embedQ N) =
      MvPolynomial.eval₂Hom ((Polynomial.C).comp (Int.castRingHom S))
        ![Polynomial.C x1, Polynomial.C x2, Polynomial.X,
          Polynomial.C a0, Polynomial.C b0] M1TwoTorsionSemaev.S3 := by
    rw [M1SemaevSn.embedQ]
    rw [show Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (M1SemaevSn.embedQVar N) M1TwoTorsionSemaev.S3)
        = (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v))
          (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N + 2)) ℤ)) (M1SemaevSn.embedQVar N) M1TwoTorsionSemaev.S3) from rfl]
    rw [MvPolynomial.map_eval₂Hom]
    rw [show (fun i => (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v)) (M1SemaevSn.embedQVar N i)) =
        ![(Polynomial.C x1), (Polynomial.C x2), Polynomial.X,
          (Polynomial.C a0), (Polynomial.C b0)] by
      funext i
      fin_cases i
      all_goals simp [M1SemaevSn.embedQVar, Polynomial.map_C, Polynomial.map_X, x1, x2, a0, b0]]
    have hcoeff : ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v)).comp
          ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (N+2)) ℤ))) =
        (Polynomial.C.comp (Int.castRingHom S)) := by
      ext z; simp [Polynomial.mapRingHom]
    rw [hcoeff]
  rw [hq, coeff_two_eval_S3]

lemma coeff_two_map_embedP_Sn3 {S : Type*} [Field S] (v : Fin 6 → S) :
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
      (M1SemaevSn.embedP 4 (M1SemaevSn.Sn 3))).coeff 2 =
      (v ⟨0, by omega⟩ - v ⟨1, by omega⟩)^2 := by
  have hq : Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
      (M1SemaevSn.embedP 4 (M1SemaevSn.Sn 3)) =
      MvPolynomial.eval₂Hom ((Polynomial.C).comp (Int.castRingHom S))
        ![Polynomial.C (v ⟨0, by omega⟩), Polynomial.C (v ⟨1, by omega⟩), Polynomial.X,
          Polynomial.C (v ⟨4, by omega⟩), Polynomial.C (v ⟨5, by omega⟩)] M1TwoTorsionSemaev.S3 := by
    rw [M1SemaevSn.embedP]
    rw [show M1SemaevSn.Sn 3 = M1TwoTorsionSemaev.S3 by simp [M1SemaevSn.Sn]]
    rw [show Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom S) v)
        (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 6) ℤ)) (M1SemaevSn.embedPVar 4) M1TwoTorsionSemaev.S3)
        = (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v))
          (MvPolynomial.eval₂Hom ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 6) ℤ)) (M1SemaevSn.embedPVar 4) M1TwoTorsionSemaev.S3) from rfl]
    rw [MvPolynomial.map_eval₂Hom]
    rw [show (fun i => (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v)) (M1SemaevSn.embedPVar 4 i)) =
        ![(Polynomial.C (v ⟨0, by omega⟩)), (Polynomial.C (v ⟨1, by omega⟩)), Polynomial.X,
          (Polynomial.C (v ⟨4, by omega⟩)), (Polynomial.C (v ⟨5, by omega⟩))] by
      funext i
      fin_cases i
      all_goals simp [M1SemaevSn.embedPVar, Polynomial.map_C, Polynomial.map_X]]
    have hcoeff : ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) v)).comp
          ((Polynomial.C).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 6) ℤ))) =
        (Polynomial.C.comp (Int.castRingHom S)) := by
      ext z; simp [Polynomial.mapRingHom]
    rw [hcoeff]
  rw [hq, coeff_two_eval_S3]

theorem exists_zero_sum_of_Sn_eq_zero {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (hchar2 : (2 : K) ≠ 0) (N : ℕ) (hN : 3 ≤ N) (a b : K)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x : Fin N → K)
    (hSn : MvPolynomial.eval₂ (Int.castRingHom K) (pointEval N x a b)
      (Sn N) = 0) :
    ∃ (y : Fin N → K)
      (hns : ∀ i, (shortWeierstrass a b).Nonsingular (x i) (y i)),
      (∑ i : Fin N,
        WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)) = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · -- N = 3
      have hSn3 : Sn 3 = S3 := by simp [Sn]
      have hS3 : S3F (x 0) (x 1) (x 2) a b = 0 := by
        have h := hSn
        change MvPolynomial.eval₂ (Int.castRingHom K) (pointEval 3 x a b) (Sn 3) = 0 at h
        rw [hSn3] at h
        have hx : pointEval 3 x a b = ![x 0, x 1, x 2, a, b] := pointEval_three x a b
        rw [hx, S3_eval] at h
        exact h
      obtain ⟨y, hns, hsum⟩ :=
        exists_sum_zero_of_S3F_eq_zero a b (x 0) (x 1) (x 2) hchar2 hΔ hS3
      refine ⟨y, ?_, ?_⟩
      · intro i
        have hx : x i = ![x 0, x 1, x 2] i := by
          fin_cases i <;> simp
        rw [hx]
        exact hns i
      · trans (∑ i : Fin 3,
            WeierstrassCurve.Affine.Point.some (![x 0, x 1, x 2] i) (y i) (hns i))
        · apply Finset.sum_congr rfl
          intro i _
          have hxi : x i = ![x 0, x 1, x 2] i := by
            fin_cases i <;> simp
          simp [hxi]
        · simpa using hsum
    · -- N = m + 4
      let v := pointEval (m + 4) x a b
      let φc : MvPolynomial (Fin (m + 6)) ℤ →+* K :=
        MvPolynomial.eval₂Hom (Int.castRingHom K) v
      let Pp : Polynomial K := Polynomial.map φc (embedP (m + 4) (Sn (m + 3)))
      let Qp : Polynomial K := Polynomial.map φc (embedQ (m + 4))
      have hfdeg : Pp.natDegree ≤ 2 ^ (m + 1) :=
        (Polynomial.natDegree_map_le).trans (natDegree_embedP_Sn_le m)
      have hgdeg : Qp.natDegree ≤ 2 :=
        (Polynomial.natDegree_map_le).trans (natDegree_embedQ_le m)
      have hSnEq : Sn (m + 4) = Polynomial.resultant
          (embedP (m + 4) (Sn (m + 3))) (embedQ (m + 4)) (2 ^ ((m + 4) - 3)) 2 := by
        conv_lhs => unfold Sn
      have hres : Polynomial.resultant Pp Qp (2 ^ (m + 1)) 2 = 0 := by
        have h := hSn
        rw [hSnEq, show (m + 4) - 3 = m + 1 by omega] at h
        change φc (Polynomial.resultant (embedP (m + 4) (Sn (m + 3)))
          (embedQ (m + 4)) (2 ^ (m + 1)) 2) = 0 at h
        rwa [← Polynomial.resultant_map_map (f := embedP (m + 4) (Sn (m + 3)))
          (g := embedQ (m + 4)) (m := 2 ^ (m + 1)) (n := 2) φc] at h
      have hm : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) _
      have hn : 0 < 2 := by norm_num
      rcases resultant_eq_zero_common_or_deg_lt Pp Qp (2 ^ (m + 1)) 2 hm hn hfdeg hgdeg hres with
        ⟨z, hPz, hQz⟩ | ⟨hPdeg, hQdeg⟩
      · -- common root
        let x' : Fin (m + 3) → K := fun i =>
          if (i : ℕ) < m + 2 then x ⟨i, by omega⟩ else z
        have hSn' : MvPolynomial.eval₂ (Int.castRingHom K) (pointEval (m + 3) x' a b)
            (Sn (m + 3)) = 0 := by
          have h := hPz
          rw [eval_map_embedP (m + 4) (by omega) (Sn (m + 3)) v z] at h
          have hvec : (fun i : Fin (m + 5) =>
              if _h : (i : ℕ) < (m + 4) - 2 then v ⟨i, by omega⟩
              else if (i : ℕ) = (m + 4) - 2 then z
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
          rw [hvec] at h
          exact h
        have hS3z : S3F (x ⟨m + 2, by omega⟩) (x ⟨m + 3, by omega⟩) z a b = 0 := by
          have h := hQz
          rw [eval_map_embedQ (m + 4) (by omega) v z] at h
          simpa [v, pointEval] using h
        obtain ⟨yQ1, yQ2, hQ1, hQ2, hQrep⟩ :=
          exists_add_some_xRep_of_S3F_eq_zero a b (x ⟨m + 2, by omega⟩)
            (x ⟨m + 3, by omega⟩) z hchar2 hΔ hS3z
        let Q1 : (shortWeierstrass a b).Point :=
          WeierstrassCurve.Affine.Point.some (x ⟨m + 2, by omega⟩) yQ1 hQ1
        let Q2 : (shortWeierstrass a b).Point :=
          WeierstrassCurve.Affine.Point.some (x ⟨m + 3, by omega⟩) yQ2 hQ2
        let S : (shortWeierstrass a b).Point := Q1 + Q2
        have hSrep : S.xRep = ![z, 1] := by simpa [S, Q1, Q2] using hQrep
        obtain ⟨y', hns', hsum'⟩ := ih (m + 3) (by omega) (by omega) x' hSn'
        let R : (shortWeierstrass a b).Point :=
          WeierstrassCurve.Affine.Point.some (x' (Fin.last (m + 2)))
            (y' (Fin.last (m + 2))) (hns' (Fin.last (m + 2)))
        have hx'last : x' (Fin.last (m + 2)) = z := by simp [x', Fin.last]
        have hRrep : R.xRep = ![z, 1] := by
          rw [WeierstrassCurve.Affine.Point.xRep_some, hx'last]
        have hxrep : R.xRep = S.xRep := by rw [hRrep, hSrep]
        have hxpre : ∀ i : Fin (m + 2), x' i.castSucc = x (Fin.castAdd 2 i) := by
          intro i
          have hx' : x' i.castSucc = x ⟨(i.castSucc : ℕ), by omega⟩ := by
            simp [x']
          rw [hx']
          exact congrArg x (Fin.ext (by simp))
        rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with hRS | hRnegS
        · -- R = S
          let ypre : Fin (m + 2) → K := fun i =>
            y' (i.castSucc)
          have hnsPre : ∀ i : Fin (m + 2), (shortWeierstrass a b).Nonsingular
              (x (Fin.castAdd 2 i)) (ypre i) := by
            intro i
            simpa [ypre, x', Fin.castAdd, Fin.castLE] using
              hns' (i.castSucc)
          let ylast : Fin 2 → K := ![yQ1, yQ2]
          have hnsLast : ∀ j : Fin 2, (shortWeierstrass a b).Nonsingular
              (x (Fin.natAdd (m + 2) j)) (ylast j) := by
            intro j
            fin_cases j
            · simpa [ylast, Fin.natAdd] using hQ1
            · simpa [ylast, Fin.natAdd] using hQ2
          have hfirst : (∑ i : Fin (m + 3),
              WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)) =
              (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x' (i.castSucc))
                  (y' (i.castSucc))
                  (hns' (i.castSucc))) + R := by
            simpa [R, Fin.last] using
              (Fin.sum_univ_castSucc (fun i : Fin (m + 3) =>
                WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)))
          have hpreOrig : (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x' (i.castSucc))
                  (y' (i.castSucc))
                  (hns' (i.castSucc))) = -S := by
            have h0 := hsum'
            rw [hfirst] at h0
            rw [hRS] at h0
            exact eq_neg_of_add_eq_zero_left h0
          have hlast : (∑ j : Fin 2,
              WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m + 2) j)) (ylast j) (hnsLast j)) = S := by
            rw [Fin.sum_univ_two]
            have e0 : Fin.natAdd (m + 2) (0 : Fin 2) = ⟨m + 2, by omega⟩ :=
              Fin.ext (by simp)
            have e1 : Fin.natAdd (m + 2) (1 : Fin 2) = ⟨m + 3, by omega⟩ :=
              Fin.ext (by simp)
            have hx0 : x (Fin.natAdd (m + 2) (0 : Fin 2)) = x ⟨m + 2, by omega⟩ :=
              congrArg x e0
            have hx1 : x (Fin.natAdd (m + 2) (1 : Fin 2)) = x ⟨m + 3, by omega⟩ :=
              congrArg x e1
            simp [ylast, hx0, hx1, S, Q1, Q2]
          have hpre : (∑ i : Fin (m + 2),
              WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i)) (ypre i) (hnsPre i)) =
              - (∑ j : Fin 2,
                WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m + 2) j)) (ylast j) (hnsLast j)) := by
            rw [hlast]
            have hpre_conv : (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i)) (ypre i) (hnsPre i)) =
                (∑ i : Fin (m + 2),
                  WeierstrassCurve.Affine.Point.some (x' i.castSucc) (y' i.castSucc)
                    (hns' i.castSucc)) := by
              apply Finset.sum_congr rfl
              intro i _
              simp [ypre, ← hxpre i]
            rw [hpre_conv, hpreOrig]
          exact exists_sum_zero_of_prefix_append_two a b m x ypre hnsPre ylast hnsLast hpre
        · -- R = -S
          let ypre : Fin (m + 2) → K := fun i =>
            (shortWeierstrass a b).negY (x' (i.castSucc))
              (y' (i.castSucc))
          have hnsPre : ∀ i : Fin (m + 2), (shortWeierstrass a b).Nonsingular
              (x (Fin.castAdd 2 i)) (ypre i) := by
            intro i
            have h := (WeierstrassCurve.Affine.nonsingular_neg
              (W' := shortWeierstrass a b)
              (x := x' (i.castSucc))
              (y := y' (i.castSucc))).mpr
              (hns' (i.castSucc))
            simpa [ypre, x', Fin.castAdd, Fin.castLE] using h
          let ylast : Fin 2 → K := ![yQ1, yQ2]
          have hnsLast : ∀ j : Fin 2, (shortWeierstrass a b).Nonsingular
              (x (Fin.natAdd (m + 2) j)) (ylast j) := by
            intro j
            fin_cases j
            · simpa [ylast, Fin.natAdd] using hQ1
            · simpa [ylast, Fin.natAdd] using hQ2
          have hfirst : (∑ i : Fin (m + 3),
              WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)) =
              (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x' (i.castSucc))
                  (y' (i.castSucc))
                  (hns' (i.castSucc))) + R := by
            simpa [R, Fin.last] using
              (Fin.sum_univ_castSucc (fun i : Fin (m + 3) =>
                WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)))
          have hpreOrig : (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x' (i.castSucc))
                  (y' (i.castSucc))
                  (hns' (i.castSucc))) = S := by
            have h0 := hsum'
            rw [hfirst] at h0
            rw [hRnegS] at h0
            simpa using eq_neg_of_add_eq_zero_left h0
          have hneg : (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i)) (ypre i) (hnsPre i)) =
              - (∑ i : Fin (m + 2),
                WeierstrassCurve.Affine.Point.some (x' (i.castSucc))
                  (y' (i.castSucc))
                  (hns' (i.castSucc))) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp [ypre, WeierstrassCurve.Affine.Point.neg_some, hxpre i]
          have hlast : (∑ j : Fin 2,
              WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m + 2) j)) (ylast j) (hnsLast j)) = S := by
            rw [Fin.sum_univ_two]
            have e0 : Fin.natAdd (m + 2) (0 : Fin 2) = ⟨m + 2, by omega⟩ :=
              Fin.ext (by simp)
            have e1 : Fin.natAdd (m + 2) (1 : Fin 2) = ⟨m + 3, by omega⟩ :=
              Fin.ext (by simp)
            have hx0 : x (Fin.natAdd (m + 2) (0 : Fin 2)) = x ⟨m + 2, by omega⟩ :=
              congrArg x e0
            have hx1 : x (Fin.natAdd (m + 2) (1 : Fin 2)) = x ⟨m + 3, by omega⟩ :=
              congrArg x e1
            simp [ylast, hx0, hx1, S, Q1, Q2]
          have hpre : (∑ i : Fin (m + 2),
              WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i)) (ypre i) (hnsPre i)) =
              - (∑ j : Fin 2,
                WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m + 2) j)) (ylast j) (hnsLast j)) := by
            rw [hlast]
            rw [hneg, hpreOrig]
          exact exists_sum_zero_of_prefix_append_two a b m x ypre hnsPre ylast hnsLast hpre
      · -- degenerate degree case
        let W := shortWeierstrass a b
        have hQcoeff : Qp.coeff 2 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt hQdeg
        have hx23_sq : (x ⟨m+2, by omega⟩ - x ⟨m+3, by omega⟩)^2 = 0 := by
          have hq : Qp.coeff 2 = (x ⟨m+2, by omega⟩ - x ⟨m+3, by omega⟩)^2 := by
            simpa [Qp, φc, v, pointEval] using
              coeff_two_map_embedQ (N := m + 4) (by omega) v
          rwa [hq] at hQcoeff
        have hx23 : x ⟨m+2, by omega⟩ = x ⟨m+3, by omega⟩ := by
          have h : x ⟨m+2, by omega⟩ - x ⟨m+3, by omega⟩ = 0 :=
            sq_eq_zero_iff.mp hx23_sq
          exact sub_eq_zero.mp h
        by_cases hm0 : m = 0
        · subst m
          have hPcoeff : Pp.coeff 2 = 0 := by
            have h := Polynomial.coeff_eq_zero_of_natDegree_lt hPdeg
            simpa using h
          have hx01_sq : (x 0 - x 1)^2 = 0 := by
            have hp : Pp.coeff 2 = (x 0 - x 1)^2 := by
              simpa [Pp, φc, v, pointEval] using coeff_two_map_embedP_Sn3 (v := v)
            rwa [hp] at hPcoeff
          have hx01 : x 0 = x 1 := by
            have h : x 0 - x 1 = 0 := sq_eq_zero_iff.mp hx01_sq
            exact sub_eq_zero.mp h
          have hx23' : x 2 = x 3 := by
            simpa using hx23
          obtain ⟨y0, h0⟩ := exists_nonsingular_y a b (x 0) hchar2 hΔ
          obtain ⟨y2, h2⟩ := exists_nonsingular_y a b (x 2) hchar2 hΔ
          have h0' : W.Nonsingular (x 1) y0 := by
            simpa [W, hx01] using h0
          have h2' : W.Nonsingular (x 3) y2 := by
            simpa [W, hx23'] using h2
          let yvec : Fin 4 → K :=
            ![y0, W.negY (x 1) y0, y2, W.negY (x 3) y2]
          have hnsvec : ∀ i, W.Nonsingular (x i) (yvec i) := by
            intro i
            fin_cases i
            · simpa [yvec, W] using h0
            · change W.Nonsingular (x 1) (W.negY (x 1) y0)
              exact (WeierstrassCurve.Affine.nonsingular_neg (W' := W) (x := x 1) (y := y0)).mpr h0'
            · simpa [yvec, W] using h2
            · change W.Nonsingular (x 3) (W.negY (x 3) y2)
              exact (WeierstrassCurve.Affine.nonsingular_neg (W' := W) (x := x 3) (y := y2)).mpr h2'
          refine ⟨yvec, hnsvec, ?_⟩
          rw [Fin.sum_univ_four]
          simp [yvec, W, hx01, hx23']
          have hneg1 : WeierstrassCurve.Affine.Point.some (x 1)
              (W.negY (x 1) y0) (hnsvec 1) =
              - WeierstrassCurve.Affine.Point.some (x 1) y0 h0' := rfl
          have hneg2 : WeierstrassCurve.Affine.Point.some (x 3)
              (W.negY (x 3) y2) (hnsvec 3) =
              - WeierstrassCurve.Affine.Point.some (x 3) y2 h2' := rfl
          erw [hneg1, hneg2]
          abel
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          let xpre : Fin (m+2) → K := fun i => x ⟨i, by omega⟩
          let w : Fin (m+4+2) → K :=
            pointEval (m+4) (fun i : Fin (m+4) =>
              if h : (i:ℕ) < m+2 then x ⟨i, by omega⟩ else 0) a b
          have hPp_eq : Pp = Polynomial.map
              (MvPolynomial.eval₂Hom (Int.castRingHom K) w)
              (M1SemaevSn.embedP (m+4) (M1SemaevSn.Sn (m+3))) := by
            dsimp [Pp]
            exact map_embedP_congr_eval (N := m+4) (p := M1SemaevSn.Sn (m+3))
              (v := v) (w := w) (by
                intro i hi1 hi2
                have hi1' : (i:ℕ) ≠ m+2 := by omega
                have hi2' : (i:ℕ) ≠ m+3 := by omega
                by_cases hlt : (i:ℕ) < m+2
                · simp [v, w, pointEval, hlt]
                · have hge : m+2 ≤ (i:ℕ) := by omega
                  by_cases h4 : (i:ℕ) = m+4
                  · simp [v, w, pointEval, h4]
                  · have h5 : (i:ℕ) = m+5 := by
                      have hi_lt : (i:ℕ) < m+6 := i.isLt
                      omega
                    simp [v, w, pointEval, h5])
          have hPcoeff : Pp.coeff (2^(m+1)) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt hPdeg
          have hsq : (MvPolynomial.eval₂ (Int.castRingHom K)
              (pointEval (m+2) xpre a b) (M1SemaevSn.Sn (m+2)))^2 = 0 := by
            obtain ⟨u, hu⟩ := coeff_top_Sn_eq_sq_prev (F := K) (n := m+3)
              (by omega) xpre a b
            have h := hPcoeff
            rw [show Pp.coeff (2^(m+1)) = (u : K) *
                (MvPolynomial.eval₂ (Int.castRingHom K)
                  (pointEval (m+2) xpre a b) (M1SemaevSn.Sn (m+2)))^2 by
              rw [hPp_eq]
              simpa [w, xpre] using hu] at h
            have huK : (u : K) ≠ 0 := by
              rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> simp
            exact (mul_eq_zero.mp h).resolve_left huK
          have hSnPrefix : MvPolynomial.eval₂ (Int.castRingHom K)
              (pointEval (m+2) xpre a b) (M1SemaevSn.Sn (m+2)) = 0 :=
            sq_eq_zero_iff.mp hsq
          obtain ⟨ypre, hnsPre, hsumPre⟩ :=
            ih (m+2) (by omega) (by omega) xpre hSnPrefix
          have hxpre : ∀ i : Fin (m+2), xpre i = x (Fin.castAdd 2 i) := by
            intro i
            apply congrArg x
            exact Fin.ext (by simp)
          have hnsPre' : ∀ i : Fin (m+2),
              W.Nonsingular (x (Fin.castAdd 2 i)) (ypre i) := by
            intro i
            simpa [W, hxpre i] using hnsPre i
          obtain ⟨y0, h0⟩ := exists_nonsingular_y a b (x ⟨m+2, by omega⟩) hchar2 hΔ
          have h0' : W.Nonsingular (x ⟨m+3, by omega⟩) y0 := by
            simpa [W, hx23] using h0
          let ylast : Fin 2 → K :=
            ![y0, W.negY (x ⟨m+3, by omega⟩) y0]
          have hnsLast : ∀ j : Fin 2, W.Nonsingular
              (x (Fin.natAdd (m+2) j)) (ylast j) := by
            intro j
            fin_cases j
            · have e0 : Fin.natAdd (m+2) (0 : Fin 2) = ⟨m+2, by omega⟩ :=
                Fin.ext (by simp)
              have hx0 : x (Fin.natAdd (m+2) (0 : Fin 2)) = x ⟨m+2, by omega⟩ :=
                congrArg x e0
              simpa [ylast, W, hx0] using h0
            · have e1 : Fin.natAdd (m+2) (1 : Fin 2) = ⟨m+3, by omega⟩ :=
                Fin.ext (by simp)
              have hx1 : x (Fin.natAdd (m+2) (1 : Fin 2)) = x ⟨m+3, by omega⟩ :=
                congrArg x e1
              change W.Nonsingular (x (Fin.natAdd (m+2) (1 : Fin 2))) (ylast 1)
              rw [hx1]
              change W.Nonsingular (x ⟨m+3, by omega⟩) (W.negY (x ⟨m+3, by omega⟩) y0)
              exact (WeierstrassCurve.Affine.nonsingular_neg (W' := W)
                (x := x ⟨m+3, by omega⟩) (y := y0)).mpr h0'
          have hprefix : (∑ i : Fin (m+2),
              WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i))
                (ypre i) (hnsPre' i)) = 0 := by
            have hconv : (∑ i : Fin (m+2),
                WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i))
                  (ypre i) (hnsPre' i)) =
                (∑ i : Fin (m+2),
                  WeierstrassCurve.Affine.Point.some (xpre i) (ypre i)
                    (hnsPre i)) := by
              apply Finset.sum_congr rfl
              intro i _
              simp [hxpre i]
            rw [hconv, hsumPre]
          have hlast : (∑ j : Fin 2,
              WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m+2) j))
                (ylast j) (hnsLast j)) = 0 := by
            rw [Fin.sum_univ_two]
            have e0 : Fin.natAdd (m+2) (0 : Fin 2) = ⟨m+2, by omega⟩ :=
              Fin.ext (by simp)
            have e1 : Fin.natAdd (m+2) (1 : Fin 2) = ⟨m+3, by omega⟩ :=
              Fin.ext (by simp)
            have hx0 : x (Fin.natAdd (m+2) (0 : Fin 2)) = x ⟨m+2, by omega⟩ :=
              congrArg x e0
            have hx1 : x (Fin.natAdd (m+2) (1 : Fin 2)) = x ⟨m+3, by omega⟩ :=
              congrArg x e1
            simp [ylast, W, hx0, hx1, hx23]
            have hneg : WeierstrassCurve.Affine.Point.some (x ⟨m+3, by omega⟩)
                (W.negY (x ⟨m+3, by omega⟩) y0) (hnsLast 1) =
                - WeierstrassCurve.Affine.Point.some (x ⟨m+3, by omega⟩) y0 h0' := rfl
            erw [hneg]
            exact add_neg_cancel
              (WeierstrassCurve.Affine.Point.some (x ⟨m+3, by omega⟩) y0 h0')
          have hpre : (∑ i : Fin (m+2),
              WeierstrassCurve.Affine.Point.some (x (Fin.castAdd 2 i))
                (ypre i) (hnsPre' i)) =
              - (∑ j : Fin 2,
                WeierstrassCurve.Affine.Point.some (x (Fin.natAdd (m+2) j))
                  (ylast j) (hnsLast j)) := by
            rw [hprefix, hlast]
            simp
          exact exists_sum_zero_of_prefix_append_two a b m x ypre hnsPre'
            ylast hnsLast hpre

end EllipticCoverage.M4Semaev
