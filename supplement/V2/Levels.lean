-- SPDX-License-Identifier: Apache-2.0
import Std
/-! Finite-precision part of local recognition.
Depths are doubled. An infinite depth can be represented by any common
sentinel at least as large as every threshold under consideration. -/
set_option autoImplicit false
namespace LocalV5
abbrev Labels := List (Nat × Nat)
def total (L : Labels) : Nat × Nat :=
  match L with
  | [] => (0,0)
  | (a,b)::t => (a+(total t).1,b+(total t).2)
def mass : Labels → Nat
  | [] => 0
  | (a,_)::t => (if a = 0 then 0 else 1) + mass t
def agree (m : Nat) (L : Labels) : Prop :=
  ∀ x ∈ L, min m x.1 = min m x.2

theorem tail_bound (s : Nat) (L : Labels) (h : agree (2*s+1) L) :
    mass L ≤ (total L).1 ∧ mass L ≤ (total L).2 ∧
    ((total L).1 = (total L).2 ∨
     (mass L + 2*s ≤ (total L).1 ∧ mass L + 2*s ≤ (total L).2)) := by
  induction L with
  | nil => simp [mass,total]
  | cons x t ih =>
    obtain ⟨a,b⟩ := x
    have hh : min (2*s+1) a = min (2*s+1) b :=
      h (a,b) (List.mem_cons_self ..)
    obtain ⟨hx,hy,hz⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [mass,total]
    split <;> omega

theorem transport_cap (s k : Nat) (L : Labels) (h : agree (2*s+1) L)
    (active : (total L).1 ≠ (total L).2 → k ≤ mass L) :
    min (2*s+k) (total L).1 = min (2*s+k) (total L).2 := by
  have hs := tail_bound s L h
  omega

theorem ternary_cap (s : Nat) (L : Labels) (h : agree (2*s+1) L)
    (active : (total L).1 ≠ (total L).2 → 4 ≤ mass L) :
    min (2*(s+2)) (total L).1 = min (2*(s+2)) (total L).2 := by
  simpa only [Nat.mul_add] using transport_cap s 4 L h active

theorem higher_cap (s : Nat) (L : Labels) (h : agree (2*s+1) L)
    (active : (total L).1 ≠ (total L).2 → 8 ≤ mass L) :
    min (2*(s+4)) (total L).1 = min (2*(s+4)) (total L).2 := by
  simpa only [Nat.mul_add] using transport_cap s 8 L h active

def tag (r d h x : Nat) := min x (max (r+1) (h+1-d))
theorem exact_jump (r d h x y : Nat) (hr : r+1 ≤ x) (xy : x<y) :
    tag r d h x ≠ tag r d h y ↔ x+d ≤ h := by
  unfold tag
  omega

-- At the first admissible depth the minimum separates distinct starting
-- layers, and the maximum separates a rank drop at the same layer.
def observed (s eps cap : Nat) := (min cap (s+1), min cap (s+1+eps))
theorem detecting (s t i j : Nat) (hj : j ≤ 1)
    (xy : s+i<t+j) :
    observed s i (s+2) ≠ observed t j (s+2) := by
  simp only [observed, ne_eq, Prod.mk.injEq]
  omega
end LocalV5
#print axioms LocalV5.tail_bound
#print axioms LocalV5.transport_cap
#print axioms LocalV5.ternary_cap
#print axioms LocalV5.higher_cap
#print axioms LocalV5.exact_jump
#print axioms LocalV5.detecting
