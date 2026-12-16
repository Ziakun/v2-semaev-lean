-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring

/-! The finite tuple count in Theorem 10.4, proved by counting the missing
first coordinate, without invoking any character-sum formula. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace LocalV7
variable {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G)

abbrev Outside := {x : G // x ∉ H}

/-- The actual number of ordered tuples outside H with given sum, as an integer. -/
def count (n : ℕ) (y : G) : ℤ :=
  ∑ f : Fin n → Outside H, if ∑ i, (f i).val = y then 1 else 0

theorem count_card (n : ℕ) (y : G) :
    count H n y = (Finset.univ.filter
      (fun f : Fin n → Outside H => (∑ i, (f i).val) = y)).card := by
  simp [count, Finset.sum_boole]

/-- A fixed tail admits one completion if its sum lies outside H and none
otherwise. In the second case there is one witness of membership in H. -/
theorem completion {y : G} (hy : y ∈ H) (z : G) :
    (∑ x : Outside H, if x.val + z = y then (1:ℤ) else 0) +
    (∑ h : H, if z = h.val then (1:ℤ) else 0) = 1 := by
  by_cases hz : z ∈ H
  · have hzero (x : Outside H) : x.val + z ≠ y := by
      intro h
      exact x.property ((eq_sub_iff_add_eq.mpr h).symm ▸ H.sub_mem hy hz)
    have heq (h : H) : z = h.val ↔ (⟨z,hz⟩ : H) = h :=
      ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp only [hzero, ite_false, Finset.sum_const_zero, zero_add, heq]
    exact Fintype.sum_ite_eq (⟨z,hz⟩ : H) (fun _ => (1 : ℤ))
  · have hn : y-z ∉ H := by
      intro h
      apply hz
      simpa using H.sub_mem hy h
    have hzero (h : H) : z ≠ h.val := fun e => hz (e.symm ▸ h.property)
    have heq (x : Outside H) : x.val+z=y ↔ x = (⟨y-z,hn⟩ : Outside H) :=
      ⟨fun e => Subtype.ext (eq_sub_iff_add_eq.mpr e),
       fun e => eq_sub_iff_add_eq.mp (congrArg Subtype.val e)⟩
    simp only [hzero, ite_false, Finset.sum_const_zero, add_zero, heq]
    exact Fintype.sum_ite_eq' (⟨y-z,hn⟩ : Outside H) (fun _ => (1 : ℤ))

theorem count_step (n : ℕ) {y : G} (hy : y ∈ H) :
    count H (n+1) y + (∑ h : H, count H n h.val) =
      ((Fintype.card G : ℤ) - Fintype.card H)^n := by
  have split : count H (n+1) y =
      ∑ f : Fin n → Outside H, ∑ x : Outside H,
        if x.val + (∑ i, (f i).val) = y then (1:ℤ) else 0 := by
    unfold count
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Outside H)),
        Fintype.sum_prod_type_right]
    simp [Fin.consEquiv, Fin.sum_univ_succ]
  rw [split]
  unfold count
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [completion H hy]
  have hc : (Fintype.card (Outside H) : ℤ) = (Fintype.card G : ℤ) - Fintype.card H := by
    unfold Outside
    rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _)]
  rw [← hc]
  simp

/-- Closed formula in a form requiring no division, valid even for H=G. -/
theorem count_scaled (n : ℕ) {y : G} (hy : y ∈ H) :
    (Fintype.card G : ℤ) * count H (n+1) y =
      ((Fintype.card G : ℤ) - Fintype.card H)^(n+1) -
      ((Fintype.card G : ℤ) - Fintype.card H) * (-(Fintype.card H : ℤ))^n := by
  induction n generalizing y with
  | zero =>
    have hzero (x : Outside H) : x.val ≠ y := fun e => x.property (e.symm ▸ hy)
    simp [count, hzero]
  | succ n ih =>
    have e := congrArg (fun x : ℤ => (Fintype.card G : ℤ)*x) (count_step H (n+1) hy)
    rw [mul_add, Finset.mul_sum] at e
    simp_rw [fun h : H => ih h.property] at e
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    rw [eq_sub_of_add_eq e, pow_succ _ (n+1), pow_succ _ n]
    ring

/-- D_C(a), with a=n+1. The quotient is the exact index by Lagrange's theorem. -/
theorem count_formula (n : ℕ) {y : G} (hy : y ∈ H) :
    (Fintype.card G : ℤ) * count H (n+1) y =
      ((Fintype.card G : ℤ) - Fintype.card H)^(n+1) +
      (((Fintype.card G / Fintype.card H : ℕ) : ℤ) - 1) *
        (-(Fintype.card H : ℤ))^(n+1) := by
  have div : Fintype.card H ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using H.card_addSubgroup_dvd_card
  have hm : ((Fintype.card G / Fintype.card H : ℕ) : ℤ) * (Fintype.card H : ℤ)
      = (Fintype.card G : ℤ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel div]
  rw [count_scaled H n hy, pow_succ (-(Fintype.card H : ℤ))]
  conv_lhs => rhs; lhs; lhs; rw [← hm]
  ring

/-- The count is independent of the chosen target in H. -/
theorem count_uniform (n : ℕ) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    count H (n+1) x = count H (n+1) y := by
  exact add_right_cancel ((count_step H n hx).trans (count_step H n hy).symm)

/-- Specialization to the all-branch numerator in Theorem 10.4:
take G itself to be the common 2-torsion group, and exclude zero. -/
theorem count_nonzero (n : ℕ) :
    (Fintype.card G : ℤ) * count (⊥ : AddSubgroup G) (n+1) 0 =
      ((Fintype.card G : ℤ) - 1)^(n+1) +
      ((Fintype.card G : ℤ) - 1) * (-1 : ℤ)^(n+1) := by
  have hb : Fintype.card (⊥ : AddSubgroup G) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    simp
  have h := count_formula (⊥ : AddSubgroup G) n (AddSubgroup.zero_mem _)
  simpa only [hb, Nat.div_one, Nat.cast_one] using h


variable {K : Type*} [AddCommGroup K] (J : AddSubgroup K)

/-- The first subtotal determines the witness in H uniquely. The rule r can
be arbitrary. For the application, it sends h to the required subtotal on
the second side after subtracting h and the already chosen branches. -/
theorem stitch (r : H → J) (x : G) (y : K) :
    (if ∃ h : H, x = h.val ∧ y = (r h).val then (1:ℤ) else 0) =
      ∑ h : H, (if x = h.val then (1:ℤ) else 0) *
               (if y = (r h).val then (1:ℤ) else 0) := by
  by_cases e : ∃ h : H, x = h.val ∧ y = (r h).val
  · rw [ite_eq_left e]
    obtain ⟨h, hx, hy⟩ := e
    rw [Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
    · simp [hx, hy]
    · intro g _ hg
      have ne : x ≠ g.val := fun bad => hg (Subtype.ext (bad.symm.trans hx))
      simp [ne]
  · rw [ite_eq_right e]
    symm
    apply Finset.sum_eq_zero
    intro h _
    by_cases hx : x = h.val
    · have ne : y ≠ (r h).val := fun hy => e ⟨h,hx,hy⟩
      simp [ne]
    · simp [hx]

variable [Fintype K]

def joint (r : H → J) (n m : ℕ) : ℤ :=
  ∑ p : (Fin n → Outside H) × (Fin m → Outside J),
    if ∃ h : H, (∑ i, (p.1 i).val) = h.val ∧ (∑ i, (p.2 i).val) = (r h).val
      then 1 else 0

theorem joint_card (r : H → J) (n m : ℕ) :
    joint H J r n m = (Finset.univ.filter
      (fun p : (Fin n → Outside H) × (Fin m → Outside J) =>
       ∃ h : H, (∑ i, (p.1 i).val) = h.val ∧ (∑ i, (p.2 i).val) = (r h).val)).card := by
  simp [joint, Finset.sum_boole]

theorem joint_count (r : H → J) (n m : ℕ) :
    joint H J r (n+1) (m+1) =
      (Fintype.card H : ℤ) * (count H (n+1) 0 * count J (m+1) 0) := by
  unfold joint
  simp_rw [stitch H J r]
  rw [Finset.sum_comm]
  have part (h : H) :
      (∑ p : (Fin (n+1) → Outside H) × (Fin (m+1) → Outside J),
       (if (∑ i, (p.1 i).val) = h.val then (1:ℤ) else 0) *
       (if (∑ i, (p.2 i).val) = (r h).val then (1:ℤ) else 0)) =
      count H (n+1) 0 * count J (m+1) 0 := by
    rw [← count_uniform H n h.property H.zero_mem,
        ← count_uniform J m (r h).property J.zero_mem]
    unfold count
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [part]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The number of choices of l nonzero branches on H. -/
theorem branch_choices (l : ℕ) :
    (Fintype.card (Fin l → Outside (⊥ : AddSubgroup H)) : ℤ) =
      ((Fintype.card H : ℤ) - 1)^l := by
  have hb : Fintype.card (⊥ : AddSubgroup H) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    simp
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  unfold Outside
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _)]
  change ((Fintype.card H : ℤ) - Fintype.card (⊥ : AddSubgroup H))^l = _
  rw [hb, Nat.cast_one]

theorem single_with_branches (l n : ℕ)
    (target : (Fin l → Outside (⊥ : AddSubgroup H)) → H) :
    (∑ f, count H (n+1) (target f).val) =
      ((Fintype.card H : ℤ) - 1)^l * count H (n+1) 0 := by
  simp_rw [fun f => count_uniform H n (target f).property H.zero_mem]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, branch_choices]

theorem mixed_with_branches (l n m : ℕ)
    (target : (Fin l → Outside (⊥ : AddSubgroup H)) → H → J) :
    (∑ f, joint H J (target f) (n+1) (m+1)) =
      ((Fintype.card H : ℤ) - 1)^l * ((Fintype.card H : ℤ) *
      (count H (n+1) 0 * count J (m+1) 0)) := by
  simp_rw [joint_count]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, branch_choices]

end LocalV7
end
#print axioms LocalV7.count_card
#print axioms LocalV7.completion
#print axioms LocalV7.count_step
#print axioms LocalV7.count_scaled
#print axioms LocalV7.count_formula
#print axioms LocalV7.count_uniform
#print axioms LocalV7.count_nonzero
#print axioms LocalV7.stitch
#print axioms LocalV7.joint_card
#print axioms LocalV7.joint_count
#print axioms LocalV7.branch_choices
#print axioms LocalV7.single_with_branches
#print axioms LocalV7.mixed_with_branches
