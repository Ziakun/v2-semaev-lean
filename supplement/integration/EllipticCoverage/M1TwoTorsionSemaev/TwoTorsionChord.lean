-- SPDX-License-Identifier: Apache-2.0
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# The 2-torsion chord/tangent identity

For a short Weierstrass curve `y^2 = x^3 + a x + b`, if `T = (t, 0)` is a
2-torsion point and `P + Q = T`, then
`(x(P) - t) * (x(Q) - t) = 3 t^2 + a = g'(t)`.
The proof covers both the chord case `P ≠ Q` and the tangent/doubling case
`P = Q`.

We also record the resulting integral finiteness bound: the number of integer
pairs satisfying the shifted product equation is at most twice the number of
positive divisors of `3 t^2 + a`.
-/

namespace EllipticCoverage.M1TwoTorsionSemaev

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- The short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def shortWeierstrass (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

@[simp] lemma shortWeierstrass_equation (a b x y : F) :
    (shortWeierstrass a b).Equation x y ↔ y^2 = x^3 + a*x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortWeierstrass]

@[simp] lemma shortWeierstrass_negY (a b x y : F) :
    (shortWeierstrass a b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortWeierstrass]

/-- The core algebraic identity.  It is the Semaev `S_3` identity specialized to
the case where `t` is a root of `g` and where the line through the two points
has slope `l`. -/
lemma semaev_key (x y t a b y1 l : F)
    (hz : t = l^2 - x - y)
    (hy1 : y1^2 = x^3 + a*x + b)
    (hrel : 2*l*y1 = a - x*y - l^2*(y-x) + (x+y)^2)
    (hroot : t^3 + a*t + b = 0) :
    (x - t)*(y - t) = 3*t^2 + a := by
  have hL : l^2 = x + y + t := by linear_combination -hz
  have hrel' : 2*l*y1 = a - x*y - (x+y+t)*(y-x) + (x+y)^2 := by
    rw [← hL]
    exact hrel
  have hsq : 4 * l^2 * y1^2 = (a - x*y - (x+y+t)*(y-x) + (x+y)^2)^2 := by
    linear_combination (2*l*y1 + (a - x*y - (x+y+t)*(y-x) + (x+y)^2)) * hrel'
  rw [hL, hy1] at hsq
  have hS3 : (x - y)^2*t^2 - 2*((x+y)*(x*y+a)+2*b)*t + (x*y-a)^2 - 4*b*(x+y) = 0 := by
    linear_combination -hsq
  have hfac : (x - y)^2*t^2 - 2*((x+y)*(x*y+a)+2*b)*t + (x*y-a)^2 - 4*b*(x+y)
      = ((x - t)*(y - t) - (3*t^2 + a))^2 := by
    linear_combination (-4*(t+x+y))*hroot
  have hzero : ((x - t)*(y - t) - (3*t^2 + a))^2 = 0 := by rwa [hfac] at hS3
  have := sq_eq_zero_iff.mp hzero
  linear_combination this

/-- The chord case: for a secant line with distinct abscissas, the slope
relation gives the needed linear equation. -/
lemma chord_relation (x₁ x₂ y₁ y₂ a b : F) (hx : x₁ ≠ x₂)
    (hP : y₁^2 = x₁^3 + a*x₁ + b)
    (hQ : y₂^2 = x₂^3 + a*x₂ + b) :
    2 * ((y₁ - y₂) / (x₁ - x₂)) * y₁ =
      a - x₁*x₂ - ((y₁ - y₂) / (x₁ - x₂))^2 * (x₂ - x₁) + (x₁ + x₂)^2 := by
  have hline : y₂ = y₁ + ((y₁ - y₂) / (x₁ - x₂))*(x₂ - x₁) := by
    field_simp
    ring
  have hdiff : (y₂ - y₁)*(y₂ + y₁) = (x₂ - x₁)*(x₂^2 + x₁*x₂ + x₁^2 + a) := by
    linear_combination hQ - hP
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hdiv : ((y₁ - y₂) / (x₁ - x₂))*(y₂ + y₁) = x₂^2 + x₁*x₂ + x₁^2 + a := by
    have h := hdiff
    rw [show y₂ - y₁ = ((y₁ - y₂) / (x₁ - x₂))*(x₂ - x₁) by linear_combination hline] at h
    have h' : (x₂ - x₁) * (((y₁ - y₂) / (x₁ - x₂))*(y₂ + y₁))
        = (x₂ - x₁)*(x₂^2 + x₁*x₂ + x₁^2 + a) := by
      linear_combination h
    exact mul_left_cancel₀ hd h'
  linear_combination hdiv - ((y₁ - y₂) / (x₁ - x₂))*hline

/-- **2-torsion chord/tangent identity.**  Over any field, for a short
Weierstrass curve `y^2 = x^3 + a x + b` with a nonsingular 2-torsion point
`T = (t, 0)`, if `P + Q = T` with `P` and `Q` affine, then
`(x(P) - t) * (x(Q) - t) = 3 t^2 + a`. -/
theorem twoTorsion_chord [DecidableEq F]
    (a b t x₁ y₁ x₂ y₂ : F)
    (hT : (shortWeierstrass a b).Nonsingular t 0)
    (hP : (shortWeierstrass a b).Nonsingular x₁ y₁)
    (hQ : (shortWeierstrass a b).Nonsingular x₂ y₂)
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ hP +
      WeierstrassCurve.Affine.Point.some x₂ y₂ hQ =
      WeierstrassCurve.Affine.Point.some t 0 hT) :
    (x₁ - t) * (x₂ - t) = 3*t^2 + a := by
  let W := shortWeierstrass a b
  have hPcurve : y₁^2 = x₁^3 + a*x₁ + b := by
    simpa [W] using (shortWeierstrass_equation a b x₁ y₁).mp hP.1
  have hQcurve : y₂^2 = x₂^3 + a*x₂ + b := by
    simpa [W] using (shortWeierstrass_equation a b x₂ y₂).mp hQ.1
  have hTroot : t^3 + a*t + b = 0 := by
    have h := (shortWeierstrass_equation a b t 0).mp hT.1
    norm_num at h
    linear_combination -h
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    have hzero : WeierstrassCurve.Affine.Point.some x₁ y₁ hP +
        WeierstrassCurve.Affine.Point.some x₂ y₂ hQ = 0 :=
      WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy
    rw [hsum] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hT hzero
  have hsum' := hsum
  rw [WeierstrassCurve.Affine.Point.add_some hxy] at hsum'
  have hx3 : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = t := by
    injection hsum' with hx _
  have haddX : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
      = (W.slope x₁ x₂ y₁ y₂)^2 - x₁ - x₂ := by
    simp [W, shortWeierstrass, WeierstrassCurve.Affine.addX]
  have hz : t = (W.slope x₁ x₂ y₁ y₂)^2 - x₁ - x₂ := by
    rw [← hx3]
    exact haddX
  have hrel : 2 * W.slope x₁ x₂ y₁ y₂ * y₁ =
      a - x₁*x₂ - (W.slope x₁ x₂ y₁ y₂)^2*(x₂-x₁) + (x₁+x₂)^2 := by
    by_cases hx : x₁ = x₂
    · have hYne : y₁ ≠ W.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have hy : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hP.1 hQ.1 hx hYne
      subst x₂
      subst y₂
      have hYne' : y₁ ≠ W.negY x₁ y₁ := by simpa using hYne
      have hslope : W.slope x₁ x₁ y₁ y₁ = (3*x₁^2 + a)/(2*y₁) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne']
        simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
        ring
      have hden : (2:F)*y₁ ≠ 0 := by
        intro hzero
        apply hYne'
        simp [W, shortWeierstrass, WeierstrassCurve.Affine.negY]
        linear_combination hzero
      have hy0 : y₁ ≠ 0 := by
        intro hy0
        apply hden
        rw [hy0]
        ring
      have h2 : (2:F) ≠ 0 := by
        intro h2
        apply hden
        rw [h2]
        ring
      have htan : 2 * W.slope x₁ x₁ y₁ y₁ * y₁ = 3*x₁^2 + a := by
        rw [hslope]
        field_simp [hden, hy0, h2]
      linear_combination htan
    · have hslope : W.slope x₁ x₂ y₁ y₂ = (y₁-y₂)/(x₁-x₂) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
      have hchord_div := chord_relation x₁ x₂ y₁ y₂ a b hx hPcurve hQcurve
      have hchord : 2 * W.slope x₁ x₂ y₁ y₂ * y₁ =
          a - x₁*x₂ - (W.slope x₁ x₂ y₁ y₂)^2*(x₂-x₁) + (x₁+x₂)^2 := by
        rw [hslope]
        exact hchord_div
      exact hchord
  exact semaev_key x₁ x₂ t a b y₁ (W.slope x₁ x₂ y₁ y₂) hz hPcurve hrel hTroot

namespace Int

/-- The number of ordered pairs `(u, v)` of positive integers with `u * v = n`
equals the number of positive divisors of `n`. -/
lemma card_divisorsAntidiagonal (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.image_fst_divisorsAntidiagonal]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have hy' := Nat.mem_divisorsAntidiagonal.mp hy
  have hy0 : y.fst ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hy
  ext
  · exact hxy
  · have hmul : x.fst * x.snd = y.fst * y.snd := by rw [hx'.1, hy'.1]
    rw [hxy] at hmul
    exact mul_left_cancel₀ hy0 hmul

/-- The number of ordered integer pairs with product `d` is twice the number of
positive divisors of `d`. -/
lemma card_divisorsAntidiag (d : ℤ) :
    (Int.divisorsAntidiag d).card = 2 * d.natAbs.divisors.card := by
  obtain hn | hn := Int.natAbs_eq d
  · rw [hn, Int.divisorsAntidiag_natCast, Finset.card_disjUnion, Finset.card_map,
      Finset.card_map, card_divisorsAntidiagonal]
    simp [Int.natAbs_abs]
    ring
  · rw [hn, Int.divisorsAntidiag_neg_natCast, Finset.card_disjUnion, Finset.card_map,
      Finset.card_map, card_divisorsAntidiagonal]
    simp [Int.natAbs_abs]
    ring

end Int

/-- **Integral finiteness corollary.**  For integers `a, b, t` with `g(t) = 0`
and nonzero discriminant, the number of integer pairs satisfying
`(x₁ - t)(x₂ - t) = 3 t^2 + a` is bounded by
`2 * (3 t^2 + a).natAbs.divisors.card`. -/
theorem integral_chord_solutions_card_le (a b t : ℤ)
    (hroot : t^3 + a*t + b = 0)
    (hns : 4*a^3 + 27*b^2 ≠ 0) :
    {p : ℤ × ℤ | (p.1 - t)*(p.2 - t) = 3*t^2 + a}.ncard ≤
      2 * (3*t^2 + a).natAbs.divisors.card := by
  have hd : 3*t^2 + a ≠ 0 := by
    intro hd
    apply hns
    have hb : b = -(t^3 + a*t) := by linear_combination hroot
    have hD : 4*a^3 + 27*b^2 = (3*t^2 + a)^2*(4*a + 3*t^2) := by
      rw [hb]
      ring
    rw [hd] at hD
    simpa using hD
  let S : Set (ℤ × ℤ) := {p | (p.1 - t)*(p.2 - t) = 3*t^2 + a}
  have hle : S.ncard ≤ (Int.divisorsAntidiag (3*t^2 + a)).card := by
    calc
      S.ncard ≤ (Int.divisorsAntidiag (3*t^2 + a) : Set (ℤ × ℤ)).ncard := by
        apply Set.ncard_le_ncard_of_injOn (fun p : ℤ × ℤ => (p.1 - t, p.2 - t))
        · intro p hp
          exact (Int.prodMk_mem_divisorsAntidiag hd).mpr (by simpa [S] using hp)
        · intro p hp q hq hpq
          have h1 : p.1 - t = q.1 - t := congrArg Prod.fst hpq
          have h2 : p.2 - t = q.2 - t := congrArg Prod.snd hpq
          ext
          · exact sub_left_injective h1
          · exact sub_left_injective h2
      _ = (Int.divisorsAntidiag (3*t^2 + a)).card := by simp
  simpa [S, Int.card_divisorsAntidiag] using hle

end EllipticCoverage.M1TwoTorsionSemaev
