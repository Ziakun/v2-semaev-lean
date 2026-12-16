-- SPDX-License-Identifier: Apache-2.0
import V2Sharp

/-! Public statement of the prime-field inequality and its divisibility consequences. -/
set_option autoImplicit false
noncomputable section
open EllipticCoverage T4.Weighted T4.Separation T4.Signs T4.Lift V2Final
open scoped Classical
namespace V2

theorem representationBound (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hd : ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2))
    (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℤ) :
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    let k := (Finset.univ.filter fun i => (x i : ZMod p)^3+(A:ZMod p)*x i+B = 0).card
    N ≠ 0 → 2 ^ max 1 k *
      (Finset.univ.filter fun q : Fin n → (M4Core.shortWeierstrassMod p A B).Point =>
        (∑ i, q i) = 0 ∧ ∀ i, ∃ (y : ZMod p)
          (h : (M4Core.shortWeierstrassMod p A B).Nonsingular (x i : ZMod p) y),
          q i = WeierstrassCurve.Affine.Point.some (x i : ZMod p) y h).card
      ≤ 4 * padicValNat p N.natAbs := by
  exact V2Final.explicit A B p hp hd n hn x

theorem necessaryDivisor (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hd : ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2))
    (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℤ) :
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    let r := (zeroLifts A B p x).card
    let b := 2 ^ max 1 (branches p A B x) * r
    p ^ ((b + 3) / 4) ∣ N.natAbs := by
  intro N r b
  apply (padicValNat_dvd_iff _ _).mpr
  by_cases hN : N = 0
  · exact Or.inl (by simp [hN])
  · right
    have h : b ≤ 4 * padicValNat p N.natAbs :=
      V2Final.semaev_sharp A B p hp hd n hn x hN
    omega

theorem twoRepresentations (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) {n : ℕ} (x : Fin n → ℤ) (hk : branches p A B x < n)
    (hex : (zeroLifts A B p x).Nonempty) : 2 ≤ (zeroLifts A B p x).card := by
  classical
  obtain ⟨Q,hQ⟩ := hex
  obtain ⟨hs, hx⟩ := mem_zeroLifts_iff.mp hQ
  have hneg : (-Q) ∈ zeroLifts A B p x := by
    apply mem_zeroLifts_iff.mpr
    constructor
    · change (∑ i, -(Q i)) = 0
      rw [Finset.sum_neg_distrib, hs, neg_zero]
    · intro i
      exact ((xOpt_eq_iff ((-Q) i) (Q i)).mpr (Or.inr rfl)).trans (hx i)
  have hne : Q ≠ -Q := by
    intro e
    have hh : ∀ i, Q i = -Q i := fun i => congrFun e i
    rw [branches_eq hp hx] at hk
    apply (ne_of_lt hk)
    calc
      z Q = (Finset.univ : Finset (Fin n)).card := by
        unfold z
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (hh i)
      _ = n := by simp
  have sub : ({Q, -Q} : Finset _) ⊆ zeroLifts A B p x := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with hu|hu
    · exact hu ▸ hQ
    · exact hu ▸ hneg
  simpa [hne] using Finset.card_le_card sub

theorem fourBranches (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hd : ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2))
    (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℤ)
    (hk : branches p A B x = 4) (hl : 4 < n) (hex : (zeroLifts A B p x).Nonempty) :
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    p ^ 8 ∣ N.natAbs := by
  intro N
  have h2 := twoRepresentations A B p hp x (by rw [hk]; exact hl) hex
  apply (padicValNat_dvd_iff _ _).mpr
  by_cases hN : N = 0
  · exact Or.inl (by simp [hN])
  · right
    have h : 2 ^ max 1 (branches p A B x) * (zeroLifts A B p x).card ≤
        4 * padicValNat p N.natAbs :=
      V2Final.semaev_sharp A B p hp hd n hn x hN
    rw [hk] at h
    change 16 * (zeroLifts A B p x).card ≤ 4 * padicValNat p N.natAbs at h
    omega
end V2
end
#print axioms V2.representationBound
#print axioms V2.necessaryDivisor
#print axioms V2.twoRepresentations
#print axioms V2.fourBranches
