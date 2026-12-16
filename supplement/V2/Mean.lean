-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
set_option autoImplicit false
namespace LocalV6.Mean

def den (q : ℤ) : ℤ := q^2+q+1
def residues (q t : ℤ) : ℤ := q*(q-1)+t^2
def code (q t s : ℤ) : ℤ := residues q t * den q + s*q^2

theorem two_sides (q t : ℤ) :
    (q-t)*(q-1-t)+(q+t)*(q-1+t) = 2*residues q t := by
  unfold residues
  ring

theorem law_numerator (q t s : ℤ) :
    (residues q t-s)*den q + s*(2*q^2+q+1) = code q t s := by
  unfold code den
  ring

theorem decode_digit (q t s : ℤ) (hq : 3 ≤ q) (hs : s=0 ∨ s=6) :
    (code q t s*q) % den q = s := by
  have h : code q t s*q = s + (residues q t*q+s*(q-1))*den q := by
    unfold code den
    ring
  have hp : 9 ≤ q^2 := by
    have hh : (3:ℤ)*3 ≤ q*q := mul_le_mul hq hq (by decide) (by omega)
    rw [sq]
    exact hh
  have hsmall : s < den q := by unfold den; omega
  rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hsmall]

theorem decode (q t v s b : ℤ) (hq : 3 ≤ q) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hs : s=0 ∨ s=6) (hb : b=0 ∨ b=6)
    (eq : code q t s = code q v b) :
    t = v ∧ s = b := by
  have es : s = b := by
    rw [← decode_digit q t s hq hs, ← decode_digit q v b hq hb, eq]
  subst b
  have hp : 0 < den q := by
    have hn : 0 ≤ q^2 := sq_nonneg q
    unfold den
    omega
  unfold code at eq
  have e := mul_right_cancel₀ (ne_of_gt hp) (add_right_cancel eq)
  unfold residues at e
  have ee : (t-v)*(t+v)=0 := by
    calc
      _ = t^2-v^2 := by ring
      _ = 0 := by omega
  rcases mul_eq_zero.mp ee with he | he <;> constructor <;> omega

theorem recover_H (t u w : ℤ)
    (hu : u=1 ∨ u=2 ∨ u=4) (hw : w=1 ∨ w=2 ∨ w=4)
    (pu : u=1 ↔ t%2=1) (pw : w=1 ↔ t%2=1)
    (hs : (u-1)*(u-2) = (w-1)*(w-2)) : u = w := by
  rcases hu with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> omega
end LocalV6.Mean
#print axioms LocalV6.Mean.two_sides
#print axioms LocalV6.Mean.law_numerator
#print axioms LocalV6.Mean.decode_digit
#print axioms LocalV6.Mean.decode
#print axioms LocalV6.Mean.recover_H
