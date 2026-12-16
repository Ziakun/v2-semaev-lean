-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
namespace LocalV5
open Finset

-- One affine coordinate is fixed to remove global negation. Varying signs
-- at a set of independent branch positions leaves the residue unchanged.
variable {G I : Type*} [AddCommGroup G] [Fintype I]

def signed (s : I → Bool) (q : I → G) : G := ∑ i, if s i then q i else -q i

theorem flip_cube {k : ℕ} (j : Fin k ↪ I)
    (q : I → G) (fixed : ∀ a, q (j a) = -q (j a))
    (c : G) (s : I → Bool) (hs : c + signed s q = 0) :
    ∃ f : (Fin k → Bool) ↪ (I → Bool), ∀ w, c + signed (f w) q = 0 := by
  classical
  let f := fun (w : Fin k → Bool) (i : I) =>
    if h : ∃ a, j a = i then w (Classical.choose h) else s i
  have val (w : Fin k → Bool) (a : Fin k) : f w (j a) = w a := by
    have h : ∃ b, j b = j a := ⟨a,rfl⟩
    dsimp [f]
    rw [dite_eq_left h, j.injective (Classical.choose_spec h)]
  have inj : Function.Injective f := by
    intro u v he
    funext i
    exact (val u i).symm.trans ((congrFun he (j i)).trans (val v i))
  refine ⟨⟨f,inj⟩, fun w => ?_⟩
  have eq : signed (f w) q = signed s q := by
    apply sum_congr rfl
    intro i _
    by_cases h : ∃ a, j a = i
    · obtain ⟨a,rfl⟩ := h
      split <;> split <;> first | rfl | exact fixed a | exact (fixed a).symm
    · simp [f,h]
  exact (congrArg (c + ·) eq).trans hs

theorem cube_bound {J : Type*} [Fintype J] {k : ℕ}
    (E : (Fin k → Bool) ↪ J) (D : J → ℕ)
    (active : ∀ w, 1 ≤ D (E w)) (i : J) (s : ℕ) (big : 2*s+1 ≤ D i) :
    2*s + 2^k ≤ ∑ j, D j := by
  classical
  let d := fun j => D j - if j=i then 2*s else 0
  have hn (w : Fin k → Bool) : 1 ≤ d (E w) := by
    have hi := active w
    dsimp [d]
    split
    · rename_i eq; rw [eq]; omega
    · omega
  have low : 2^k ≤ ∑ j, d j := by
    calc
      2^k = ∑ _w : Fin k → Bool, (1:ℕ) := by simp
      _ ≤ ∑ w, d (E w) := sum_le_sum fun w _ => hn w
      _ = ∑ j ∈ univ.map E, d j := (sum_map _ E d).symm
      _ ≤ ∑ j, d j := sum_le_sum_of_subset (subset_univ _)
  have hd (j : J) : D j = (if j=i then 2*s else 0) + d j := by
    dsimp [d]
    by_cases h : j=i
    · subst j; simp; omega
    · simp [h]
  calc
    2*s + 2^k ≤ 2*s + ∑ j, d j := Nat.add_le_add_left low _
    _ = ∑ j, D j := by
      conv => rhs; arg 2; ext j; rw [hd j]
      rw [sum_add_distrib]
      simp

-- If a contribution changes only after a deep threshold and three (or k)
-- sign slots are independently flippable, the whole sum has the stronger cap.
theorem flip_transport [DecidableEq I] {k : ℕ} (j : Fin k ↪ I)
    (q : I → G) (fixed : ∀ a, q (j a) = -q (j a))
    (c : G) (D D' : (I → Bool) → ℕ) (s : ℕ)
    (pos : ∀ w, c + signed w q = 0 → 1 ≤ D w ∧ 1 ≤ D' w)
    (changed : ∀ w, D w ≠ D' w → c + signed w q = 0 ∧ 2*s+1 ≤ D w ∧ 2*s+1 ≤ D' w) :
    min (2*s+2^k) (∑ w, D w) = min (2*s+2^k) (∑ w, D' w) := by
  classical
  by_cases h : ∀ w, D w = D' w
  · exact congrArg (fun f : (I → Bool) → ℕ => min (2*s+2^k) (∑ w, f w)) (funext h)
  obtain ⟨w,hw⟩ := not_forall.mp h
  obtain ⟨hc,hd,hd'⟩ := changed w hw
  obtain ⟨E,hE⟩ := flip_cube j q fixed c w hc
  rw [min_eq_left (cube_bound E D (fun a => (pos _ (hE a)).1) w s hd),
      min_eq_left (cube_bound E D' (fun a => (pos _ (hE a)).2) w s hd')]
end LocalV5
#print axioms LocalV5.flip_cube
#print axioms LocalV5.cube_bound
#print axioms LocalV5.flip_transport
