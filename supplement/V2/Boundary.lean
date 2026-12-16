-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Prod
import V2.Affine

/-! Shears on a truncated formal kernel, and their effect on cyclic extensions.
    No assumption of freeness on the second summand. -/
set_option autoImplicit false
namespace LocalV6

variable {T F : Type*} [AddCommGroup T] [AddCommGroup F]

def shear (φ : T →+ F) : (T × F) ≃+ (T × F) where
  toFun := fun x => (x.1, x.2 + φ x.1)
  invFun := fun x => (x.1, x.2 - φ x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' := by
    rintro ⟨t,x⟩ ⟨s,y⟩
    simp only [Prod.mk_add_mk, map_add, Prod.mk.injEq, true_and]
    abel

theorem shear_fixes (φ : T →+ F) (w : F) :
    shear φ (0,w) = (0,w) := by
  change (0,w + φ 0) = _
  rw [map_zero, add_zero]

-- D may be any step of a filtration supported in the second summand.
theorem deep_step (S : (T × F) ≃+ (T × F)) (fix : ∀ w, S (0,w) = (0,w))
    (D : T × F → Prop) (deep : ∀ x, D x → x.1 = 0) :
    (∀ x, D x → S x = x) ∧ (∀ x, D (S x) ↔ D x) := by
  have pointwise : ∀ x, D x → S x = x := by
    rintro ⟨t,w⟩ hw
    have ht : t = 0 := deep (t,w) hw
    rw [ht, fix]
  refine ⟨pointwise, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h : S x = x := S.injective (pointwise _ hx)
    exact h ▸ hx
  · rw [pointwise _ hx]
    exact hx

theorem multiple_mod (p : ℕ) (z : F) (hz : p • z = 0) (n : ℕ) :
    (n % p) • z = n • z := by
  have h := congrArg (fun i : ℕ => i • z) (Nat.mod_add_div n p)
  rw [add_nsmul, mul_nsmul, hz, nsmul_zero, add_zero] at h
  exact h

theorem hom_from_generator {p : ℕ} (hp : 1 < p) (z : F) (hz : p • z = 0) :
    ∃ φ : ZMod p →+ F, φ 1 = z := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, p = n + 2 := ⟨p - 2, by omega⟩
  change ∃ φ : Fin (n + 2) →+ F, φ 1 = z
  let φ : Fin (n + 2) →+ F :=
    { toFun := fun t => t.val • z
      map_zero' := by simp
      map_add' := by
        intro t u
        rw [Fin.val_add, multiple_mod _ _ hz, add_nsmul] }
  refine ⟨φ, ?_⟩
  change (1 : Fin (n+2)).val • z = z
  rw [Fin.val_one, one_nsmul]

theorem modulus_kills_one {p : ℕ} (hp : 1 < p) :
    p • (1 : ZMod p) = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, p = n + 2 := ⟨p - 2, by omega⟩
  change (n + 2) • (1 : Fin (n+2)) = 0
  have val (i : ℕ) : (i • (1 : Fin (n+2))).val = i % (n+2) := by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one, Nat.mod_add_mod]
  exact Fin.ext (by rw [val, Nat.mod_self, Fin.val_zero])

/-- Exact orbit test under automorphisms fixing the entire second summand. -/
theorem merge_iff {p : ℕ} (hp : 1 < p) (x y : F) :
    (∃ S : (ZMod p × F) ≃+ (ZMod p × F),
      (∀ w, S (0,w) = (0,w)) ∧ S (1,x) = (1,y)) ↔ p • x = p • y := by
  constructor
  · rintro ⟨S,fix,h⟩
    have e := map_nsmul S p ((1 : ZMod p),x)
    rw [h, Prod.smul_mk, Prod.smul_mk, modulus_kills_one hp, fix] at e
    exact congrArg Prod.snd e
  · intro h
    obtain ⟨φ,hφ⟩ := hom_from_generator hp (y-x) (by rw [nsmul_sub,h,sub_self])
    refine ⟨shear φ,shear_fixes φ,?_⟩
    change (1,x + φ 1) = _
    rw [hφ, add_sub_cancel]

/-- A torsion mark can be moved precisely to another p-torsion mark,
    even if arbitrary automorphisms of the kernel are allowed. -/
theorem first_mark_iff {p : ℕ} (hp : 1 < p) (z : F) :
    (∃ S : (ZMod p × F) ≃+ (ZMod p × F), S (1,0) = (1,z)) ↔ p • z = 0 := by
  constructor
  · rintro ⟨S,h⟩
    have e := map_nsmul S p ((1 : ZMod p),(0 : F))
    rw [h, Prod.smul_mk, Prod.smul_mk, modulus_kills_one hp, nsmul_zero] at e
    change S 0 = _ at e
    rw [map_zero] at e
    exact congrArg Prod.snd e.symm
  · intro h
    obtain ⟨S,_,he⟩ := (merge_iff hp 0 z).mpr (by rw [nsmul_zero,h])
    exact ⟨S,he⟩

/-- Changing the lift of a generator of a quotient of order p allows a
    correction by p times a kernel element. In these coordinates the new
    obstruction is exactly the congruence of px and py modulo p²F. -/
theorem merge_mod_iff {p : ℕ} (hp : 1 < p) (x y : F) :
    (∃ S : (ZMod p × F) ≃+ (ZMod p × F),
      (∀ w, S (0,w) = (0,w)) ∧ ∃ v : F, S (1,x) = (1,y + p • v)) ↔
    ∃ v : F, p • x - p • y = (p*p) • v := by
  constructor
  · rintro ⟨S,fix,v,h⟩
    have e := (merge_iff hp x (y + p • v)).mp ⟨S,fix,h⟩
    refine ⟨v, ?_⟩
    rw [e,nsmul_add,add_sub_cancel_left,mul_nsmul]
  · rintro ⟨v,h⟩
    have e : p • x = p • (y + p • v) := by
      rw [nsmul_add, ←mul_nsmul, ←h, add_sub_cancel]
    obtain ⟨S,fix,he⟩ := (merge_iff hp x (y + p • v)).mpr e
    exact ⟨S,fix,v,he⟩

variable {A G H : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]

/-- An isomorphism in the specified coordinates has to transport the mark. -/
theorem mark_necessary {N : ℤ} (hN : N ≠ 0) {a b : A}
    (L : LocalV5.Marked A G N a) (R : LocalV5.Marked A H N b)
    (S : A ≃+ A) (E : G ≃+ H)
    (h : ∀ x i, E (L.eval x i) = R.eval (S x) i) :
    S a = b := by
  have eq : L.eval 0 N = L.eval a 0 :=
    (L.eq 0 N a 0).mpr ⟨1, by simp, by simp⟩
  have he := congrArg E eq
  rw [h,h,map_zero] at he
  obtain ⟨k,hk,hb⟩ := (R.eq 0 N (S a) 0).mp he
  have heq : k = 1 := Int.eq_of_mul_eq_mul_right hN (by rw [←hk,sub_zero,one_mul])
  rw [heq,one_zsmul,zero_sub,neg_inj] at hb
  exact hb

/-- Cyclic extensions with the chosen quotient generator and its lift
    transported, and with the entire second summand fixed pointwise. -/
theorem extension_iff {p : ℕ} (hp : 1 < p) {N : ℤ} (hN : N ≠ 0) (x y : F)
    (L : LocalV5.Marked (ZMod p × F) G N (1,x))
    (R : LocalV5.Marked (ZMod p × F) H N (1,y)) :
    (∃ (S : (ZMod p × F) ≃+ (ZMod p × F)) (E : G ≃+ H),
     (∀ w, S (0,w) = (0,w)) ∧ ∀ u i, E (L.eval u i) = R.eval (S u) i) ↔
    p • x = p • y := by
  constructor
  · rintro ⟨S,E,fix,h⟩
    exact (merge_iff hp x y).mp ⟨S,fix,mark_necessary hN L R S E h⟩
  · intro h
    obtain ⟨S,fix,hs⟩ := (merge_iff hp x y).mpr h
    obtain ⟨E,he⟩ := LocalV5.marked_lift L R S hs
    exact ⟨S,E,fix,he⟩
end LocalV6

#print axioms LocalV6.shear
#print axioms LocalV6.shear_fixes
#print axioms LocalV6.deep_step
#print axioms LocalV6.multiple_mod
#print axioms LocalV6.hom_from_generator
#print axioms LocalV6.modulus_kills_one
#print axioms LocalV6.merge_iff
#print axioms LocalV6.first_mark_iff
#print axioms LocalV6.merge_mod_iff
#print axioms LocalV6.mark_necessary
#print axioms LocalV6.extension_iff
