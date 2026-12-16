-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! Lifting the signed-pair operation with a fixed, nonzero anchor.
All input on quotients is expressed by equalities in a common label space X. -/
set_option autoImplicit false
namespace LocalV5

variable {A B X : Type*} [AddCommGroup A] [AddCommGroup B]

def Same (x y u v : X) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

structure Fold (f : A → X) (g : B → X) : Prop where
  af : ∀ x y, f x = f y ↔ x = y ∨ x = -y
  bg : ∀ x y, g x = g y ↔ x = y ∨ x = -y
  toB : ∀ x, ∃ u, f x = g u
  toA : ∀ u, ∃ x, f x = g u
  pair : ∀ x y u v, f x = g u → f y = g v →
    Same (f (x+y)) (f (x-y)) (g (u+v)) (g (u-v))

def Oriented (f : A → X) (g : B → X) (w : A) (W : B) (x : A) (u : B) : Prop :=
  f x = g u ∧ f (x+w) = g (u+W)

variable {f : A → X} {g : B → X} {w : A} {W : B}

theorem orient (H : Fold f g) (hw : f w = g W) (x : A) :
    ∃ u, Oriented f g w W x u := by
  obtain ⟨u, hu⟩ := H.toB x
  rcases H.pair x w u W hu hw with h | h
  · exact ⟨u,hu,h.1⟩
  · refine ⟨-u, hu.trans ((H.bg _ _).mpr (.inr (by abel))), ?_⟩
    exact h.1.trans ((H.bg _ _).mpr (.inr (by abel)))

theorem separate (H : Fold f g) (hw : W ≠ 0)
    (odd : ∀ u : B, u = -u → u = 0) (u v : B)
    (h : g u = g v) (s : g (u+W) = g (v+W)) : u = v := by
  rcases (H.bg _ _).mp h with a|a
  · exact a
  rcases (H.bg _ _).mp s with b|b
  · exact add_right_cancel b
  · exfalso
    apply hw
    apply odd
    calc
      W = (u+W)-u := by abel
      _ = -(v+W)-(-v) := by rw [b,a]
      _ = -W := by abel

theorem advance (H : Fold f g) (hw : f w = g W) {x : A} {u : B}
    (a : Oriented f g w W x u) : Oriented f g w W (x+w) (u+W) := by
  refine ⟨a.2,?_⟩
  have b := H.pair (x+w) w (u+W) W a.2 hw
  simp only [add_sub_cancel_right] at b
  rcases b with b|b
  · exact b.1
  · exact b.1.trans (a.1.symm.trans b.2)

theorem no_constant (H : Fold f g) (odd : ∀ u : B, u = -u → u = 0)
    (U d : B) (dne : d ≠ 0) (a : g U = g (U+d)) (b : g U = g (U+d+d)) : False := by
  rcases (H.bg _ _).mp a with h|h
  · exact dne (add_left_cancel (show U+d=U+0 by rw [←h,add_zero]))
  rcases (H.bg _ _).mp b with k|k
  · apply dne
    apply odd
    calc
      d = (U+d+d)-U-d := by abel
      _ = -d := by rw [←k]; abel
  · have e := neg_injective (h.symm.trans k)
    exact dne (add_left_cancel (show U+d+d=U+d+0 by rw [add_zero,←e]))

theorem sum_label (H : Fold f g) (hw : f w = g W) (wn : W ≠ 0)
    (odd : ∀ u : B, u = -u → u = 0)
    {x y : A} {u v : B} (a : Oriented f g w W x u) (b : Oriented f g w W y v) :
    f (x+y) = g (u+v) := by
  have data (i : A) (j : B) (h : f (x+i) = g (u+j)) (k : f (y+i) = g (v+j)) :
      Same (f (x+y+(i+i))) (f (x-y)) (g (u+v+(j+j))) (g (u-v)) := by
    have e := H.pair _ _ _ _ h k
    rwa [show x+i+(y+i)=x+y+(i+i) by abel,show x+i-(y+i)=x-y by abel,
         show u+j+(v+j)=u+v+(j+j) by abel,show u+j-(v+j)=u-v by abel] at e
  have h0 := H.pair x y u v a.1 b.1
  have h1 := data w W a.2 b.2
  have h2 := data (w+w) (W+W) (by simpa only [add_assoc] using (advance H hw a).2)
                               (by simpa only [add_assoc] using (advance H hw b).2)
  have k : f (x-y) = g (u-v) := by
    by_contra hn
    rcases h0 with h0|h0
    · exact hn h0.2
    rcases h1 with h1|h1
    · exact hn h1.2
    rcases h2 with h2|h2
    · exact hn h2.2
    have d : W+W ≠ 0 := fun t => wn (odd W (eq_neg_of_add_eq_zero_left t))
    apply no_constant H odd (u+v) (W+W) d (h0.2.symm.trans h1.2)
    rw [add_assoc (u+v)]
    exact h0.2.symm.trans h2.2
  rcases h0 with h0|h0
  · exact h0.1
  · exact h0.1.trans (k.symm.trans h0.2)

theorem lift_fold (H : Fold f g) (hw : f w = g W) (wn : W ≠ 0)
    (odd : ∀ u : B, u = -u → u = 0) :
    ∃ T : A ≃+ B, (∀ x, f x = g (T x)) ∧ T w = W := by
  let T := fun x => Classical.choose (orient H hw x)
  have ht (x : A) : Oriented f g w W x (T x) := Classical.choose_spec (orient H hw x)
  have hadd (x y : A) : T (x+y) = T x + T y := by
    apply separate H wn odd
    · exact (ht (x+y)).1.symm.trans (sum_label H hw wn odd (ht x) (ht y))
    · apply (ht (x+y)).2.symm.trans
      rw [add_assoc x, add_assoc (T x)]
      exact sum_label H hw wn odd (ht x) (advance H hw (ht y))
  have zero : T 0 = 0 := by
    apply add_left_cancel (a:=T 0)
    rw [←hadd,zero_add,add_zero]
  have neg (x : A) : T (-x) = -T x :=
    eq_neg_of_add_eq_zero_left (by rw [←hadd,neg_add_cancel,zero])
  have hinj : Function.Injective T := by
    intro x y e
    have q : f (x+ -y) = f 0 := by
      rw [(ht _).1,(ht 0).1,zero,hadd,neg,e,add_neg_cancel]
    rcases (H.af _ _).mp q with h|h
    · exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
    · rw [neg_zero] at h
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  have hsurj : Function.Surjective T := by
    intro v
    obtain ⟨x,h⟩ := H.toA v
    rcases (H.bg _ _).mp ((ht x).1.symm.trans h) with a|a
    · exact ⟨x,a⟩
    · exact ⟨-x,by rw [neg,a,neg_neg]⟩
  refine ⟨{ toFun := T, invFun := Function.surjInv hsurj,
            left_inv := fun x => hinj (Function.rightInverse_surjInv hsurj (T x)),
            right_inv := Function.rightInverse_surjInv hsurj,
            map_add' := hadd }, fun x => (ht x).1, ?_⟩
  change T w = W
  apply separate H wn odd
  · exact (ht w).1.symm.trans hw
  · exact (ht w).2.symm.trans (by simpa [zero] using (advance H hw (ht 0)).2)

end LocalV5
#print axioms LocalV5.orient
#print axioms LocalV5.separate
#print axioms LocalV5.advance
#print axioms LocalV5.no_constant
#print axioms LocalV5.sum_label
#print axioms LocalV5.lift_fold
