-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LocalV5.Quartic
variable {R : Type*} [CommRing R]

-- Descending coefficients, retaining the nominal degrees even after specialisation.
def res (a b c d e f : R) : R :=
  a^2*f^2 - a*b*e*f - 2*a*c*d*f + a*c*e^2 + b^2*d*f - b*c*d*e + c^2*d^2

def J (r d s : R) := 4*s*(s^2+3*r*s+d)
def G (d s : R) := (s^2-d)^2
def B (r d s z : R) := 2*s*z*(s+z)+12*r*s*z+2*d*(s+z)
def four (r d x y s z : R) :=
  res ((x-y)^2) (-B r d x y) ((x*y-d)^2) ((s-z)^2) (-B r d s z) ((s*z-d)^2)
def quad (r d s z : R) :=
  (s-z)^2*(G d s)^2-B r d s z*G d s*J r d s+(s*z-d)^2*(J r d s)^2

theorem branch (r d s z : R) :
    four r d 0 s s z = (z * (G d s*z - d*J r d s))^2 := by
  unfold four res G J B
  ring

theorem triple (r d s z : R) :
    four r d s s s z = (s-z)^2*quad r d s z := by
  unfold four res quad G J B
  ring

def M (r d s : R) :=
  -5*d^6-60*d^5*r*s-(62*d+144*r^2)*d^4*s^2-240*d^4*r*s^3+105*d^4*s^4+
  1080*d^3*r*s^5+300*d^3*s^6+2160*d^2*r^2*s^6+1104*d^2*r*s^7+125*d^2*s^8+
  1728*d*r^3*s^7+1440*d*r^2*s^8+420*d*r*s^9+50*d*s^10-s^12

theorem cleared (r d s z : R) (h : G d s*z = d*J r d s) :
    (G d s)^2 * quad r d s z =
    s^2*(3*d^2+12*d*r*s+6*d*s^2-s^4)*M r d s := by
  let g := G d s
  let j := J r d s
  have step : g^2 * quad r d s z =
      (s*g-g*z)^2*g^2 -
      (2*s*(g*z)*(s*g+g*z)+12*r*s*(g*z)*g+2*d*(s*g+g*z)*g)*g*j+
      (s*(g*z)-d*g)^2*j^2 := by
    unfold quad B
    dsimp [g,j]
    ring
  rw [step, show g*z = d*j from h]
  dsimp [g,j,G,J,M]
  ring

-- Split off terms in (5*s,s^4), without any division.
theorem initial (r d s : R) :
    ∃ A C : R, M r d s =
      -5*d^6-2*(d-3*r^2)*d^4*s^2+5*s*A+s^4*C := by
  refine ⟨-12*d^5*r-12*d^5*s-30*d^4*r^2*s-48*d^4*r*s^2,
      105*d^4+1080*d^3*r*s+300*d^3*s^2+2160*d^2*r^2*s^2+1104*d^2*r*s^3+
      125*d^2*s^4+1728*d*r^3*s^3+1440*d*r^2*s^4+420*d*r*s^5+50*d*s^6-s^8, ?_⟩
  unfold M
  ring

theorem digit (r d u a t : R) (h : d-3*r^2 = t*a) (ht : t^3 = 5) :
    ∃ C : R, M r d (t*u) = t^3*(-d^4*(d^2+2*a*u^2)+t*C) := by
  obtain ⟨A,B',e⟩ := initial r d (t*u)
  refine ⟨u*A+u^4*B',?_⟩
  rw [e,h,←ht]
  ring
end LocalV5.Quartic
#print axioms LocalV5.Quartic.branch
#print axioms LocalV5.Quartic.triple
#print axioms LocalV5.Quartic.cleared
#print axioms LocalV5.Quartic.initial
#print axioms LocalV5.Quartic.digit
