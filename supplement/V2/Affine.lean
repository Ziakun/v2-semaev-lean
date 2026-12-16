-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! Recovery of a marked group on one nonbranch disc.
Here f maps the chosen oriented disc, and g is the map on its doubled disc.
The origin on the target first disc is defined using the image of the lift.
All groups may be taken modulo the working depth. -/
set_option autoImplicit false
namespace LocalV5
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem affine_recovery (f : A ≃ B) (g : A → B)
    (step : ∀ u v, g (u+v) = f u + f v) :
    ∃ T : A ≃+ B, (∀ x, f x = T x + f 0) ∧ (∀ x, g x = T x + (f 0 + f 0)) := by
  let t := fun x => f x - f 0
  have add : ∀ a b : A, t (a+b)=t a+t b := by
    intro a b
    have h := step (a+b) 0
    rw [add_zero,step] at h
    dsimp [t]
    rw [← add_sub_cancel_right (f (a+b)) (f 0), ←h]
    abel
  let T : A ≃+ B := { toFun := t, invFun := fun y => f.symm (y+f 0),
                       left_inv := by intro x; simp [t],
                       right_inv := by intro y; simp [t], map_add' := add }
  refine ⟨T, ?_, ?_⟩
  · intro x
    exact (sub_add_cancel (f x) (f 0)).symm
  · intro x
    have h := step x 0
    rw [add_zero] at h
    rw [h]
    change f x+f 0 = f x-f 0 + (f 0 + f 0)
    abel

-- Encoding by representatives, valid without any finiteness assumptions.
def relation (N : ℤ) (a x y : A) (i j : ℤ) : Prop :=
  ∃ k : ℤ, i-j=k*N ∧ x-y = -(k • a)

theorem carry_iff (N : ℤ) (a : A) (b : B) (T : A ≃+ B) (h : T a=b)
    (x y : A) (i j : ℤ) :
    relation N a x y i j ↔ relation N b (T x) (T y) i j := by
  constructor
  · rintro ⟨k,hk,e⟩
    refine ⟨k,hk,?_⟩
    rw [←map_sub,e,map_neg,map_zsmul,h]
  · rintro ⟨k,hk,e⟩
    refine ⟨k,hk,T.injective ?_⟩
    rw [map_sub,e,map_neg,map_zsmul,h]


variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

-- A cyclic quotient with kernel A, expressed by coordinates eval x i.
structure Marked (A G : Type*) [AddCommGroup A] [AddCommGroup G] (N : ℤ) (a : A) where
  eval : A → ℤ → G
  cover : ∀ z : G, ∃ x i, eval x i = z
  eq : ∀ x i y j, eval x i = eval y j ↔ relation N a x y i j
  plus : ∀ x i y j, eval (x+y) (i+j) = eval x i + eval y j

theorem marked_lift {N : ℤ} {a : A} {b : B} (L : Marked A G N a) (R : Marked B H N b)
    (T : A ≃+ B) (h : T a=b) :
    ∃ F : G ≃+ H, ∀ x i, F (L.eval x i) = R.eval (T x) i := by
  have pair (x y : A) (i j : ℤ) :
      L.eval x i = L.eval y j ↔ R.eval (T x) i = R.eval (T y) j := by
    rw [L.eq,R.eq,carry_iff _ _ _ T h]
  have lift (z : G) : ∃ w : H, ∀ x i, L.eval x i=z → R.eval (T x) i=w := by
    obtain ⟨y,j,e⟩ := L.cover z
    exact ⟨R.eval (T y) j,fun x i he => (pair x y i j).mp (he.trans e.symm)⟩
  let f := fun z => Classical.choose (lift z)
  have app (x : A) (i : ℤ) : f (L.eval x i) = R.eval (T x) i :=
    (Classical.choose_spec (lift (L.eval x i)) x i rfl).symm
  have inj : Function.Injective f := by
    intro z w
    obtain ⟨x,i,rfl⟩ := L.cover z
    obtain ⟨y,j,rfl⟩ := L.cover w
    rw [app,app]
    exact (pair x y i j).mpr
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨y,j,rfl⟩ := R.cover z
    exact ⟨L.eval (T.symm y) j,by rw [app,T.apply_symm_apply]⟩
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro z w
    obtain ⟨x,i,rfl⟩ := L.cover z
    obtain ⟨y,j,rfl⟩ := L.cover w
    rw [←L.plus,app,app,app,map_add,R.plus]
  exact ⟨{ toFun := f, invFun := Function.surjInv surj,
           left_inv := fun z => inj (Function.rightInverse_surjInv surj (f z)),
           right_inv := Function.rightInverse_surjInv surj,
           map_add' := add },app⟩

-- Correction of a lifted cyclic generator without changing its residue class.
theorem correct (N : ℤ) (s t : B) (inc : B →+ H) (v : H)
    (initial : N • v = inc s) (error : ∃ w : B, t - s = N • w) :
    ∃ w : B, N • (v + inc w) = inc t := by
  obtain ⟨w,h⟩ := error
  refine ⟨w,?_⟩
  rw [zsmul_add,initial,←map_zsmul,←h,←map_add]
  congr 1
  abel
end LocalV5
#print axioms LocalV5.affine_recovery
#print axioms LocalV5.carry_iff
#print axioms LocalV5.marked_lift
#print axioms LocalV5.correct
