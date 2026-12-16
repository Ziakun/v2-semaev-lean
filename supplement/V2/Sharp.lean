-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
namespace LocalV6
open Finset
variable {A R : Type*} [Fintype A] [Fintype R]

/-- A is the active sign quotient, R the actual point tuples. -/
theorem active_count {k : ℕ}
    (split : (A × Bool) ≃ (R × (Fin k → Bool))) :
    2 * Fintype.card A = 2^k * Fintype.card R := by
  have h := Fintype.card_congr split
  simpa [Fintype.card_prod, Fintype.card_fun, Nat.mul_comm] using h

theorem depth_min (D : A → ℕ) (d : ℕ) (lo : ∀ a, d ≤ D a) :
    Fintype.card A * d ≤ ∑ a, D a := by
  simpa using (sum_le_sum (s := (univ : Finset A)) (f := fun _ => d)
    (g := D) (fun i _ => lo i))

theorem depth_eq (D : A → ℕ) (d : ℕ) (lo : ∀ a, d ≤ D a) :
    (Fintype.card A * d = ∑ a, D a) ↔ ∀ a, D a = d := by
  constructor
  · intro he a
    by_contra hn
    have hs : ∑ _i : A, d < ∑ i, D i := sum_lt_sum
      (fun i _ => lo i) ⟨a, mem_univ a, lt_of_le_of_ne (lo a) (Ne.symm hn)⟩
    simp [← he] at hs
  · intro h
    simp [h]

/-- The input depths are twice the usual depths. The geometric identity
and the compatibility of the sign quotient are explicit hypotheses. -/
theorem sharp {k v : ℕ} (split : (A × Bool) ≃ (R × (Fin k → Bool)))
    (D : A → ℕ) (total : (∑ a, D a) = 2*v)
    (lo : ∀ a, (if k=0 then 2 else 1) ≤ D a) :
    2^(max 1 k) * Fintype.card R ≤ 4*v ∧
    (2^(max 1 k) * Fintype.card R = 4*v ↔ ∀ a, D a = if k=0 then 2 else 1) := by
  have hc := active_count split
  have hl := depth_min D _ lo
  have he := depth_eq D _ lo
  cases k with
  | zero =>
    simp [total] at hc hl he ⊢
    constructor
    · omega
    · rw [← he]
      omega
  | succ k =>
    rw [max_eq_right (Nat.succ_le_succ (Nat.zero_le k)), ← hc]
    simp [total] at hl he ⊢
    constructor
    · omega
    · rw [← he]
      omega

theorem single_nonbranch {G : Type*} [AddCommGroup G] (u t : G)
    (hu : u ≠ -u) (ht : t = -t) : u + t ≠ 0 := by
  intro h
  have e := eq_neg_of_add_eq_zero_left h
  exact hu (by rw [e, neg_neg]; exact ht.symm)
end LocalV6
#print axioms LocalV6.active_count
#print axioms LocalV6.depth_min
#print axioms LocalV6.depth_eq
#print axioms LocalV6.sharp
#print axioms LocalV6.single_nonbranch
