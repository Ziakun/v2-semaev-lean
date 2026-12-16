-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
The algebra of three branch discs in residue field F₃. A and B describe
the deep groups at the finer precision. The marks a, b are the triples
of the base points. The cosets have been oriented on their first layer.
-/
set_option autoImplicit false
namespace ThreeCharts

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def Shell (a : A) (b : B) (f g k : A ≃ B) : Prop :=
  ∀ x y z : A, a + x + y + z = 0 → b + f x + g y + k z = 0

/-- The exchange argument requires only forward incidence. -/
theorem exchange {a : A} {b : B} {f g k : A ≃ B} (h : Shell a b f g k)
    (x y t : A) : f (x+t) - f x = g (y+t) - g y := by
  let z := -(a + x + y + t)
  have u := h (x+t) y z (by dsimp [z]; abel)
  have v := h x (y+t) z (by dsimp [z]; abel)
  have w := add_right_cancel (u.trans v.symm)
  calc
    _ = (b + f (x+t) + g y) - (b + f x + g y) := by abel
    _ = _ := by rw [w]; abel

/-- All three maps are translates of one additive equivalence, including
the exact compatibility condition on their three constants. -/
theorem recover {a : A} {b : B} {f g k : A ≃ B} (h : Shell a b f g k) :
    ∃ T : A ≃+ B, (∀ x, f x = f 0 + T x) ∧ (∀ x, g x = g 0 + T x) ∧
      (∀ x, k x = k 0 + T x) ∧ b + f 0 + g 0 + k 0 = T a := by
  have hk : Shell a b f k g := by
    intro x y z e
    rw [add_right_comm]
    apply h
    rw [add_right_comm]
    exact e
  have u (x y : A) : f (x+y) - f x = f y - f 0 := by
    exact (exchange h x 0 y).trans (by simpa using (exchange h 0 0 y).symm)
  let T : A ≃+ B := {
    toFun := fun x => f x - f 0
    invFun := fun y => f.symm (y + f 0)
    left_inv := by intro x; simp
    right_inv := by intro y; simp
    map_add' := by
      intro x y
      calc
        _ = (f x - f 0) + (f (x+y) - f x) := by abel
        _ = _ := by rw [u]
  }
  have tf (x : A) : f x = f 0 + T x := by
    change f x = f 0 + (f x - f 0)
    abel
  have tg (x : A) : g x = g 0 + T x := by
    have e : T x = g x - g 0 := by
      change f x - f 0 = g x - g 0
      simpa using exchange h 0 0 x
    rw [e]
    abel
  have tk (x : A) : k x = k 0 + T x := by
    have e : T x = k x - k 0 := by
      change f x - f 0 = k x - k 0
      simpa using exchange hk 0 0 x
    rw [e]
    abel
  refine ⟨T,tf,tg,tk,?_⟩
  have e := h 0 0 (-a) (by simp)
  rw [tk, map_neg] at e
  calc
    _ = (b + f 0 + g 0 + (k 0 + -T a)) + T a := by abel
    _ = _ := by rw [e, zero_add]

/-- The shell relation is transported in both directions. -/
theorem reflect {a : A} {b : B} {f g k : A ≃ B} (h : Shell a b f g k) (x y z : A) :
    b + f x + g y + k z = 0 ↔ a + x + y + z = 0 := by
  refine ⟨?_, h x y z⟩
  intro r
  have w := h x y (-(a+x+y)) (by simp)
  have eq := k.injective (add_left_cancel (r.trans w.symm))
  rw [eq, add_neg_cancel]

def translate (T : A ≃+ B) (u : B) : A ≃ B where
  toFun := fun x => u + T x
  invFun := fun y => T.symm (y-u)
  left_inv := by
    intro x
    change T.symm ((u + T x) - u) = x
    rw [add_sub_cancel_left, T.symm_apply_apply]
  right_inv := by
    intro y
    change u + T (T.symm (y-u)) = y
    rw [T.apply_symm_apply]
    abel

theorem translate_zero (T : A ≃+ B) (u : B) : translate T u 0 = u := by
  change u + T 0 = u
  rw [map_zero,add_zero]

theorem put_back (a : A) (b : B) (T : A ≃+ B) (u v w : B)
    (r : b + u + v + w = T a) :
    Shell a b (translate T u) (translate T v) (translate T w) := by
  intro x y z e
  change b + (u + T x) + (v + T y) + (w + T z) = 0
  calc
    _ = b + u + v + w + T x + T y + T z := by abel
    _ = _ := by rw [r, ← map_add, ← map_add, ← map_add, e, map_zero]

/-- The projection p forgets the last digit. Agreement of the three
projected constants is equivalent to one relation at the coarser level. -/
theorem overlap_iff (a : A) (b : B) (p : B →+ C) :
    (∃ f g k : A ≃ B, Shell a b f g k ∧ p (f 0) = p (g 0) ∧ p (f 0) = p (k 0)) ↔
    (∃ (T : A ≃+ B) (u : B), p (T a) = p (b + u + u + u)) := by
  constructor
  · rintro ⟨f,g,k,h,eg,ek⟩
    obtain ⟨T,_,_,_,em⟩ := recover h
    exact ⟨T, f 0, by rw [← em]; simp only [map_add, ← eg, ← ek]⟩
  · rintro ⟨T,u,e⟩
    let w := T a - (b + u + u)
    have r : b + u + u + w = T a := by dsimp [w]; abel
    have h : p u = p w := by
      dsimp [w]
      rw [map_sub, e, map_add (f := p) (b+u+u) u]
      abel
    refine ⟨_,_,_,put_back a b T u u w r,rfl,?_⟩
    rw [translate_zero, translate_zero,h]

variable {J : Type*} [AddCommGroup J]

/-- Compatibility at the coarser precision is forced by a filtered
equivalence on deep groups. The last digit is forgotten by r and p. -/
theorem descend (T : A ≃+ B) (r : A →+ J) (p : B →+ C)
    (sr : Function.Surjective r) (sp : Function.Surjective p)
    (cut : ∀ x, r x = 0 ↔ p (T x) = 0) :
    ∃ S : J ≃+ C, ∀ x, S (r x) = p (T x) := by
  have eq (x y : A) : r x = r y ↔ p (T x) = p (T y) := by
    simpa only [map_sub, sub_eq_zero] using cut (x-y)
  let F := fun j => p (T (Function.surjInv sr j))
  have app (x : A) : F (r x) = p (T x) :=
    (eq _ _).mp (Function.rightInverse_surjInv sr (r x))
  have inj : Function.Injective F := by
    intro i j
    obtain ⟨x,rfl⟩ := sr i
    obtain ⟨y,rfl⟩ := sr j
    rw [app,app]
    exact (eq x y).mpr
  have surj : Function.Surjective F := by
    intro z
    obtain ⟨y,rfl⟩ := sp z
    exact ⟨r (T.symm y), by rw [app, T.apply_symm_apply]⟩
  have hadd : ∀ x y, F (x+y) = F x + F y := by
    intro i j
    obtain ⟨x,rfl⟩ := sr i
    obtain ⟨y,rfl⟩ := sr j
    rw [← map_add r, app, app, app, map_add, map_add]
  exact ⟨{ toFun := F, invFun := Function.surjInv surj,
           left_inv := fun z => inj (Function.rightInverse_surjInv surj (F z)),
           right_inv := Function.rightInverse_surjInv surj,
           map_add' := hadd },app⟩

/-- Doubled depths are integers. The geometric common-output test on the
two pairs (u₀+t,u₀) and (u₀-t,u₀) gives precisely this inequality after
using the pair distance formula. -/
def Common (D n : ℕ) (v : B → ℕ) (t : A) (f g : A ≃ B) : Prop :=
  D + n ≤ v ((f t - g 0) - (f (-t) - g 0)) + v ((f t - g 0) + (f (-t) - g 0))

def Isometric (w : A → ℕ) (v : B → ℕ) (f : A ≃ B) : Prop :=
  ∀ x y, v (f x - f y) = w (x-y)

theorem increment_depth (T : A ≃+ B) (w : A → ℕ) (v : B → ℕ) (f : A ≃ B)
    (iso : Isometric w v f) (hf : ∀ x, f x = f 0 + T x) :
    ∀ x, v (T x) = w x := by
  intro x
  have e := iso x 0
  rw [hf x, add_sub_cancel_left, sub_zero] at e
  exact e

theorem translate_depth (T : A ≃+ B) (w : A → ℕ) (v : B → ℕ)
    (ht : ∀ x, v (T x) = w x) (u : B) :
    Isometric w v (translate T u) := by
  intro x y
  change v ((u + T x) - (u + T y)) = w (x-y)
  rw [show u + T x - (u + T y) = T x - T y by abel, ← map_sub, ht]

/-- One witness at the next layer is enough to force equality of the
projected constants. The converse works for every such witness. -/
theorem common_iff {D n : ℕ} {t : A} {T : A ≃+ B}
    {f g : A ≃ B} {p : B →+ C} {v : B → ℕ}
    (dbl : ∀ y, v (y+y) = v y)
    (cut : ∀ y, p y = 0 ↔ D ≤ v y + 2)
    (hf : ∀ x, f x = f 0 + T x) (ht : v (T t) = n + 2) :
    Common D n v t f g ↔ p (f 0) = p (g 0) := by
  have d : f t - g 0 - (f (-t) - g 0) = T t + T t := by
    rw [hf t, hf (-t), map_neg]
    abel
  have s : f t - g 0 + (f (-t) - g 0) = (f 0 - g 0) + (f 0 - g 0) := by
    rw [hf t, hf (-t), map_neg]
    abel
  unfold Common
  rw [d, s, dbl, dbl, ht, ← sub_eq_zero, ← map_sub, cut]
  omega

/-- Combined equivalence. Left: three oriented isometries with shell
incidence and two common deeper outputs measured by the distance test.
Right: an additive deep isometry and compatible coarser equivalence with
the triple relation on a lift of the first-layer generator. -/
theorem filtered_overlap_iff (a : A) (b : B) (r : A →+ J) (p : B →+ C)
    (sr : Function.Surjective r) (sp : Function.Surjective p)
    (D n : ℕ) (w : A → ℕ) (v : B → ℕ)
    (cutA : ∀ x, r x = 0 ↔ D ≤ w x + 2)
    (cutB : ∀ y, p y = 0 ↔ D ≤ v y + 2)
    (dbl : ∀ y, v (y+y) = v y)
    (t : A) (layer : w t = n+2) :
    (∃ f g k : A ≃ B, Shell a b f g k ∧
        Isometric w v f ∧ Isometric w v g ∧ Isometric w v k ∧
        Common D n v t f g ∧ Common D n v t f k) ↔
    (∃ (T : A ≃+ B) (S : J ≃+ C) (u : B),
        (∀ x, v (T x) = w x) ∧ (∀ x, S (r x) = p (T x)) ∧
        S (r a) = p (b + u + u + u)) := by
  constructor
  · rintro ⟨f,g,k,h,iso,_,_,cg,ck⟩
    obtain ⟨T,hf,_,_,em⟩ := recover h
    have i := increment_depth T w v f iso hf
    have l := (i t).trans layer
    have e := (common_iff dbl cutB hf l).mp cg
    have e' := (common_iff dbl cutB hf l).mp ck
    obtain ⟨S,hs⟩ := descend T r p sr sp (by intro x; rw [cutA,cutB,i])
    refine ⟨T,S,f 0,i,hs,?_⟩
    rw [hs, ← em]
    simp only [map_add, ← e, ← e']
  · rintro ⟨T,S,u,i,hs,mark⟩
    rw [hs] at mark
    let z := T a - (b + u + u)
    have eq : b + u + u + z = T a := by dsimp [z]; abel
    have hz : p u = p z := by
      dsimp [z]
      rw [map_sub, mark, map_add (f := p) (b+u+u) u]
      abel
    have h := put_back a b T u u z eq
    have hf (x : A) : translate T u x = translate T u 0 + T x := by
      rw [translate_zero]
      rfl
    have l := (i t).trans layer
    exact ⟨_,_,_,h,translate_depth T w v i u,translate_depth T w v i u,
      translate_depth T w v i z,(common_iff dbl cutB hf l).mpr rfl,
      (common_iff dbl cutB hf l).mpr (by rw [translate_zero,translate_zero,hz])⟩

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A presentation by a subgroup and a lift of a specified generator of a
quotient of order three. The kernel relation is derived below. -/
structure Layer (i : J →+ G) (u : G) (a : J) : Prop where
  inj : Function.Injective i
  cover : ∀ z, ∃ (x : J) (n : ℤ), i x + n • u = z
  index : ∀ (x : J) (n : ℤ), i x + n • u = 0 → ∃ k : ℤ, n = k * 3
  triple : (3 : ℤ) • u = i a

variable {i : J →+ G} {j : C →+ H} {u : G} {v₀ : H} {a₀ : J} {b₀ : C}

def coordinates (i : J →+ G) (u : G) : (J × ℤ) →+ G where
  toFun z := i z.1 + z.2 • u
  map_zero' := by change i 0 + (0 : ℤ) • u = 0; simp
  map_add' := by
    intro x y
    change i (x.1 + y.1) + (x.2 + y.2) • u =
      i x.1 + x.2 • u + (i y.1 + y.2 • u)
    rw [map_add, add_zsmul]
    abel

theorem kernel (L : Layer i u a₀) (x : J) (n : ℤ) :
    i x + n • u = 0 ↔ ∃ k : ℤ, n = k * 3 ∧ x + k • a₀ = 0 := by
  have eq (k : ℤ) : i x + (k * 3) • u = i (x + k • a₀) := by
    rw [mul_zsmul, L.triple, map_add, map_zsmul]
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := L.index x n h
    exact ⟨k,rfl,L.inj (by rw [← eq, h, map_zero])⟩
  · rintro ⟨k,rfl,he⟩
    rw [eq,he,map_zero]

theorem rebase (R : Layer j v₀ b₀) (S : J ≃+ C) (y : C)
    (mark : S a₀ = b₀ + y + y + y) :
    Layer (j.comp S.toAddMonoidHom) (v₀ + j y) a₀ where
  inj := R.inj.comp S.injective
  cover := by
    intro z
    obtain ⟨x,n,h⟩ := R.cover z
    refine ⟨S.symm (x - n • y),n,?_⟩
    change j (S (S.symm (x-n • y))) + n • (v₀+j y) = z
    rw [S.apply_symm_apply,map_sub,map_zsmul,zsmul_add,← h]
    abel
  index := by
    intro x n h
    apply R.index (S x + n • y)
    change j (S x) + n • (v₀+j y) = 0 at h
    rw [zsmul_add] at h
    rw [map_add,map_zsmul, add_right_comm]
    exact (add_assoc _ _ _).trans h
  triple := by
    change (3 : ℤ) • (v₀ + j y) = j (S a₀)
    rw [zsmul_add, R.triple,mark,map_add,map_add,map_add]
    abel

theorem layer_equiv (L : Layer i u a₀) (R : Layer j v₀ b₀)
    (S : J ≃+ C) (y : C) :
    (∃ F : G ≃+ H, (∀ x, F (i x) = j (S x)) ∧ F u = v₀ + j y) ↔
    S a₀ = b₀ + y + y + y := by
  constructor
  · rintro ⟨F,h,e⟩
    apply R.inj
    rw [← h, ← L.triple, map_zsmul,e,zsmul_add,R.triple,map_add,map_add,map_add]
    abel
  · intro h
    let w := v₀ + j y
    let k := j.comp S.toAddMonoidHom
    have R' : Layer k w a₀ := rebase R S y h
    have sr : Function.Surjective (coordinates i u) := by
      intro z
      obtain ⟨x,n,hx⟩ := L.cover z
      exact ⟨(x,n),hx⟩
    have sp : Function.Surjective (coordinates k w) := by
      intro z
      obtain ⟨x,n,hx⟩ := R'.cover z
      exact ⟨(x,n),hx⟩
    have cut (z : J × ℤ) : coordinates i u z = 0 ↔ coordinates k w z = 0 :=
      (kernel L z.1 z.2).trans (kernel R' z.1 z.2).symm
    obtain ⟨F,hF⟩ := descend (AddEquiv.refl (J × ℤ)) _ _ sr sp cut
    have app (x : J) (n : ℤ) : F (i x + n • u) = k x + n • w := hF (x,n)
    refine ⟨F,?_,?_⟩
    · intro x
      change F (i x) = k x
      simpa using app x 0
    · change F u = w
      simpa using app 0 1

/-- In the three-disc case the coarser factor is a genuine group,
not merely a list of marks. First-layer generators are oriented alike. -/
theorem three_disc_criterion (a : A) (b : B) (r : A →+ J) (p : B →+ C)
    (sr : Function.Surjective r) (sp : Function.Surjective p)
    (L : Layer i u (r a)) (R : Layer j v₀ (p b))
    (D n : ℕ) (w : A → ℕ) (v : B → ℕ)
    (cutA : ∀ x, r x = 0 ↔ D ≤ w x + 2)
    (cutB : ∀ y, p y = 0 ↔ D ≤ v y + 2)
    (dbl : ∀ y, v (y+y) = v y)
    (t : A) (layer : w t = n+2) :
    (∃ f g k : A ≃ B, Shell a b f g k ∧
        Isometric w v f ∧ Isometric w v g ∧ Isometric w v k ∧
        Common D n v t f g ∧ Common D n v t f k) ↔
    (∃ (T : A ≃+ B) (F : G ≃+ H),
        (∀ x, v (T x) = w x) ∧ (∀ x, F (i (r x)) = j (p (T x))) ∧
        ∃ y : C, F u = v₀ + j y) := by
  rw [filtered_overlap_iff a b r p sr sp D n w v cutA cutB dbl t layer]
  constructor
  · rintro ⟨T,S,z,e,hs,h⟩
    simp only [map_add] at h
    obtain ⟨F,hF,hu⟩ := (layer_equiv L R S (p z)).mpr h
    exact ⟨T,F,e,fun x => by rw [hF, hs],p z,hu⟩
  · rintro ⟨T,F,e,hF,y,hu⟩
    obtain ⟨S,hs⟩ := descend T r p sr sp (by intro x; rw [cutA, cutB, e])
    have h (x : J) : F (i x) = j (S x) := by
      obtain ⟨z,rfl⟩ := sr x
      rw [hs, hF]
    have mark := (layer_equiv L R S y).mp ⟨F,h,hu⟩
    obtain ⟨z,rfl⟩ := sp y
    exact ⟨T,S,z,e,hs,by simpa only [map_add] using mark⟩


/-- One branch, q=3. A depth-three-halves output with oriented leading
coefficient detects both equality and opposition. Only one visible output
l and its negative are needed. b is three times the chosen image of u₀. -/
def DeepTest (a l : A) (b : B) (f : A ≃ B) : Prop :=
  ∀ x y z x' y' z' : A, a+x+y+z = l →
    (a+x'+y'+z' = l →
      b + f x + f y + f z = b + f x' + f y' + f z') ∧
    (a+x'+y'+z' = -l →
      b + f x + f y + f z = -(b + f x' + f y' + f z'))

theorem one_branch (a l : A) (b : B) (f : A ≃ B)
    (zero : f 0 = 0) (odd : ∀ x : B, x+x=0 → x=0) :
    DeepTest a l b f ↔ ∃ T : A ≃+ B, (∀ x, f x = T x) ∧ T a = b := by
  constructor
  · intro h
    have add (x y : A) : f (x+y) = f x + f y := by
      let z := l - (a+x+y)
      have u := (h x y z (x+y) 0 z (by dsimp [z]; abel)).1 (by dsimp [z]; abel)
      rw [zero, add_zero, add_assoc b (f x) (f y)] at u
      exact (add_left_cancel (add_right_cancel u)).symm
    let T : A ≃+ B := {f with map_add' := add}
    have eq := (h (l-a) 0 0 (-l-a) 0 0 (by abel)).2 (by abel)
    rw [zero, add_zero, add_zero, add_zero, add_zero] at eq
    change b + T (l-a) = -(b + T (-l-a)) at eq
    rw [map_sub, map_sub, map_neg] at eq
    refine ⟨T,fun _ => rfl,?_⟩
    apply sub_eq_zero.mp
    apply odd
    calc
      _ = -(b + (T l - T a)) - (b + (-T l - T a)) := by abel
      _ = 0 := by rw [eq]; abel
  · rintro ⟨T,ht,e⟩
    intro x y z x' y' z' u
    simp only [ht, ← e, ← map_add, u]
    constructor
    · intro h
      rw [h]
    · intro h
      rw [h,map_neg,neg_neg]

/-- The one-branch test therefore recovers the full extension at its
working precision, with prescribed image for the chosen generator. -/
theorem one_branch_lift (a l : A) (b : B) (f : A ≃ B)
    {iA : A →+ G} {jB : B →+ H}
    (L : Layer iA u a) (R : Layer jB v₀ b)
    (zero : f 0 = 0) (odd : ∀ x : B, x+x=0 → x=0) (test : DeepTest a l b f) :
    ∃ F : G ≃+ H, (∀ x, F (iA x) = jB (f x)) ∧ F u = v₀ := by
  obtain ⟨T,h,e⟩ := (one_branch a l b f zero odd).mp test
  obtain ⟨F,hF,hv⟩ := (layer_equiv L R T 0).mpr (by simpa using e)
  exact ⟨F,fun x => by rw [h,hF],by simpa using hv⟩


/-- At doubled depth D = 2h-9, the abscissa comparison from a common
quartic output is the lower bound D+3 after doubling. The depth-three
summand is fixed by the oriented leading coefficients. -/
def Visible (D : ℕ) (v : B → ℕ) (P Q : B) : Prop :=
  D + 3 ≤ v (P - Q) + v (P + Q) ∧ v (P + Q) = 3

theorem one_branch_metric (a l : A) (b : B) (f : A ≃ B)
    {iA : A →+ G} {jB : B →+ H}
    (L : Layer iA u a) (R : Layer jB v₀ b)
    (zero : f 0 = 0) (odd : ∀ x : B, x+x=0 → x=0)
    (D : ℕ) (v : B → ℕ) (cut : ∀ x, D ≤ v x → x=0)
    (test : ∀ x y z x' y' z' : A, a+x+y+z = l →
      (a+x'+y'+z' = l →
        Visible D v (b + f x + f y + f z) (b + f x' + f y' + f z')) ∧
      (a+x'+y'+z' = -l →
        Visible D v (b + f x + f y + f z) (-(b + f x' + f y' + f z')))) :
    ∃ F : G ≃+ H, (∀ x, F (iA x) = jB (f x)) ∧ F u = v₀ := by
  have force (P Q : B) (e : Visible D v P Q) : P = Q := by
    obtain ⟨r,s⟩ := e
    apply sub_eq_zero.mp
    exact cut _ (by omega)
  apply one_branch_lift a l b f L R zero odd
  intro x y z x' y' z' h
  obtain ⟨ep,en⟩ := test x y z x' y' z' h
  exact ⟨fun r => force _ _ (ep r), fun r => force _ _ (en r)⟩

/-- Pure numerical part of the one-branch saturation argument. Here d
denotes twice the effective precision including the first layer. -/
theorem one_branch_caps (h : ℕ) :
    let d := max 3 (2*h-9)
    2*h ≤ 2*d+6 ∧ 2*h ≤ d+15 ∧ 2*h ≤ d+3+6 := by
  dsimp
  omega

/-- Numerical part of the overlap argument. n is twice the first depth,
d twice the finer precision, and W is an integral total order. -/
theorem three_branch_caps (h n d W : ℕ) (hn : n=1 ∨ n=2)
    (hd : d+3*n=2*h) (large : n+4 ≤ d)
    (labels : d-2+7 ≤ 2*W ∨ d+3*n ≤ 2*W ∨ d-2+(n+2)+2*n ≤ 2*W) :
    h ≤ W := by
  omega


end ThreeCharts
#print axioms ThreeCharts.exchange
#print axioms ThreeCharts.recover
#print axioms ThreeCharts.reflect
#print axioms ThreeCharts.translate_zero
#print axioms ThreeCharts.put_back
#print axioms ThreeCharts.overlap_iff
#print axioms ThreeCharts.descend
#print axioms ThreeCharts.increment_depth
#print axioms ThreeCharts.translate_depth
#print axioms ThreeCharts.common_iff
#print axioms ThreeCharts.filtered_overlap_iff
#print axioms ThreeCharts.kernel
#print axioms ThreeCharts.rebase
#print axioms ThreeCharts.layer_equiv
#print axioms ThreeCharts.three_disc_criterion
#print axioms ThreeCharts.one_branch
#print axioms ThreeCharts.one_branch_lift
#print axioms ThreeCharts.one_branch_metric
#print axioms ThreeCharts.one_branch_caps
#print axioms ThreeCharts.three_branch_caps
