-- SPDX-License-Identifier: Apache-2.0
-- Uses the local excerpt of T4Complete. The proof in sharp_at
-- reuses the setup in T4.Geometric.valuation_bound_at.
import T4Local
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace V2Final
open T4.Orbit
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "Γ" => Gal((PadicAlgCl p)/ℚ_[p])

structure BinaryAction {I : Type} (c : Γ → I) (u : K) : Prop where
  square : ∀ σ : Γ, σ (σ u) = u
  exchange : ∀ σ τ : Γ, σ (τ u) = τ (σ u)
  same : ∀ σ τ : Γ, c σ = c τ → σ u = τ u

theorem two_unit (hp : 3 < p) : ‖(2 : K)‖ = 1 := by
  have hn : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    omega
  have h : ‖((2:ℤ) : K)‖ = 1 := by
    refine le_antisymm (T4.PadicBound.norm_int_le _) (not_lt.mp ?_)
    rw [T4.PadicBound.norm_int, Padic.norm_intCast_lt_one_iff]
    exact hn
  norm_num at h
  exact h



theorem split_step {I : Type} {c : Γ → I} {u : K} (hp : 3 < p) (act : BinaryAction c u) (g : Γ) :
    ∃ v : K, ‖v‖ = ‖u‖ ∧ BinaryAction c v ∧ (g v = v ∨ g v = -v) ∧
       ∀ σ : Γ, (σ u = u ∨ σ u = -u) → σ v = v ∨ σ v = -v := by
  have h₁ := PadicAlgCl.isNonarchimedean p u (g u)
  have h₂ := PadicAlgCl.isNonarchimedean p u (-(g u))
  have h₃ := PadicAlgCl.isNonarchimedean p (u + g u) (u - g u)
  rw [norm_conj, max_self] at h₁
  rw [← sub_eq_add_neg, norm_neg, norm_conj, max_self] at h₂
  rw [show u + g u + (u - g u) = 2*u by ring, norm_mul, two_unit hp, one_mul] at h₃
  have step1 (σ : Γ) : σ (σ (g u)) = g u := by
    have h : σ (σ (g u)) = g (σ (σ u)) := act.exchange (σ.trans σ) g
    rw [h, act.square]
  have step2 (σ τ : Γ) : σ (τ (g u)) = τ (σ (g u)) := by
    have h : σ (τ (g u)) = τ (g (σ u)) := act.exchange σ (g.trans τ)
    rw [h, act.exchange g σ]
  by_cases he : ‖u + g u‖ = ‖u‖
  · refine ⟨u + g u, he, ⟨?_, ?_, ?_⟩, Or.inl ?_, ?_⟩
    · intro σ
      rw [map_add, map_add, act.square, step1]
    · intro σ τ
      simp only [map_add ]
      rw [act.exchange σ τ, step2]
    · intro σ τ h
      rw [map_add, map_add, act.exchange σ g, act.exchange τ g, act.same σ τ h]
    · rw [map_add, act.square, add_comm]
    · intro σ h
      rw [map_add, act.exchange σ g]
      rcases h with h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, map_neg]; abel)
  · have hd : ‖u - g u‖ = ‖u‖ := by
      rcases le_max_iff.mp h₃ with h|h
      · exact False.elim (he (le_antisymm h₁ h))
      · exact le_antisymm h₂ h
    refine ⟨u - g u, hd, ⟨?_, ?_, ?_⟩, Or.inr ?_, ?_⟩
    · intro σ
      rw [map_sub, map_sub, act.square, step1]
    · intro σ τ
      simp only [map_sub ]
      rw [act.exchange σ τ, step2]
    · intro σ τ h
      rw [map_sub, map_sub, act.exchange σ g, act.exchange τ g, act.same σ τ h]
    · rw [map_sub, act.square, neg_sub]
    · intro σ h
      rw [map_sub, act.exchange σ g]
      rcases h with h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, map_neg]; abel)

theorem simultaneous {I : Type} {c : Γ → I} {u : K} (hp : 3 < p) (act : BinaryAction c u) (s : Finset Γ) :
    ∃ v : K, ‖v‖ = ‖u‖ ∧ BinaryAction c v ∧ ∀ σ ∈ s, σ v = v ∨ σ v = -v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨u, rfl, act, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨v, hv, av, h⟩ := ih
    obtain ⟨w, hw, aw, hg, keep⟩ := split_step hp av g
    refine ⟨w, hw.trans hv, aw, ?_⟩
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl|hm
    · exact hg
    · exact keep σ (h σ hm)

/-- The bound is independent of the number of quadratic generators. -/
theorem norm_half {I : Type} {c : Γ → I} {u : K} [Fintype I] (hp : 3 < p) (act : BinaryAction c u)
    (small : ‖u‖ < 1) : ‖u‖ ^ 2 ≤ (p:ℝ)⁻¹ := by
  classical
  let rep : I → Γ := fun i => if h : ∃ σ, c σ = i then h.choose else 1
  obtain ⟨v, hv, av, good⟩ := simultaneous hp act (Finset.univ.image rep)
  rw [← hv]
  refine norm_pow_le (hv.trans_lt small) {v, -v} ?_ ?_
  · intro σ
    have hex : ∃ τ, c τ = c σ := ⟨σ,rfl⟩
    have hh : c (rep (c σ)) = c σ := by
      unfold rep
      rw [dite_eq_left hex]
      exact hex.choose_spec
    rw [← av.same _ _ hh]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      good (rep (c σ)) (Finset.mem_image.mpr ⟨c σ, Finset.mem_univ _,rfl⟩)
  · exact (Finset.card_insert_le _ _).trans (by simp)

end V2Final
end
#print axioms V2Final.two_unit
#print axioms V2Final.split_step
#print axioms V2Final.simultaneous
#print axioms V2Final.norm_half

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
noncomputable section
namespace V2Final
open T4 T4.Orbit T4.Signs T4.Separation T4.Lift T4.PadicBound
open WeierstrassCurve.Affine EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev
open scoped Classical
variable {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)] {A B : ℤ}
local notation "K" => PadicAlgCl p
local notation "Γ" => Gal((PadicAlgCl p)/ℚ_[p])

theorem coordinate_half {n : ℕ} {P : Fin n → (Curve p A B).Point}
    (hp : 3 < p)
    (hfix : ∀ σ : Γ, ∀ i, conjPoint A B σ (P i) = P i ∨ conjPoint A B σ (P i) = -P i)
    (s : Fin n → Bool) (f : (Curve p A B).Point → K)
    (hf : ∀ (σ : Γ) Z, f (conjPoint A B σ Z) = σ (f Z))
    (small : ‖f (signedSum P s)‖ < 1) :
    ‖f (signedSum P s)‖ ^ 2 ≤ (p:ℝ)⁻¹ := by
  let c : Γ → (Fin n → Bool) := fun σ i => decide (conjPoint A B σ (P i) = P i)
  have hs (σ : Γ) (i : Fin n) :
      conjPoint A B σ (P i) = if c σ i then P i else -P i := by
    simp only [c, decide_eq_true_eq]
    split
    · assumption
    · exact (hfix σ i).resolve_left (by assumption)
  refine norm_half (c:=c) hp ⟨?_,?_,?_⟩ small
  · intro σ
    rw [← hf, ← hf, map_signedSum, map_signedSum]
    have e : (fun i => conjPoint A B σ (conjPoint A B σ (P i))) = P := by
      funext i
      have h := hs σ i
      cases hi : c σ i <;> simp [hi] at h <;> simp [h]
    rw [e]
  · intro σ τ
    rw [← hf, ← hf, ← hf, ← hf, map_signedSum, map_signedSum, map_signedSum, map_signedSum]
    have e : (fun i => conjPoint A B σ (conjPoint A B τ (P i))) =
        (fun i => conjPoint A B τ (conjPoint A B σ (P i))) := by
      funext i
      have h := hs σ i
      have k := hs τ i
      cases hi : c σ i <;> cases hj : c τ i <;> simp [hi] at h <;> simp [hj] at k <;> simp [h,k]
    rw [e]
  · intro σ τ eq
    rw [← hf, ← hf, map_signedSum, map_signedSum]
    have e : (fun i => conjPoint A B σ (P i)) = (fun i => conjPoint A B τ (P i)) := by
      funext i
      rw [hs, hs, eq]
    rw [e]

omit [DecidableEq (PadicAlgCl p)] in
theorem branch_estimate (x A B : ℤ) (r y : K)
    (small : ‖r-(x:K)‖ < 1) (bound : ‖y‖^2 ≤ (p:ℝ)⁻¹)
    (heq : y^2 = r^3+(A:K)*r+B)
    (root : (x:ZMod p)^3+(A:ZMod p)*x+B = 0)
    (simple : 3*(x:ZMod p)^2+A ≠ 0) :
    ‖r-(x:K)‖ ≤ (p:ℝ)⁻¹ := by
  have near : ‖((x^3+A*x+B:ℤ):K)‖ < 1 := by
    rw [norm_int, Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact root
  have ne : ‖((x^3+A*x+B:ℤ):K)‖ ≤ (p:ℝ)⁻¹ := by
    simpa using (norm_pow_le near {((x^3+A*x+B:ℤ):K)}
      (fun σ => by simp) (d:=1) (by simp))
  have he : ‖((3*x^2+A:ℤ):K)‖ = 1 := by
    refine le_antisymm (norm_int_le _) (not_lt.mp ?_)
    rw [norm_int, Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact simple
  have hr : ‖r‖ ≤ 1 := by
    have t := (PadicAlgCl.isNonarchimedean p (r-x) x).trans
      (max_le small.le (norm_int_le x))
    rwa [sub_add_cancel] at t
  have hm : ‖r+((2*x:ℤ):K)‖ ≤ 1 :=
    (PadicAlgCl.isNonarchimedean p _ _).trans (max_le hr (norm_int_le _))
  have hb : ‖y^2 - ((x^3+A*x+B:ℤ):K)‖ ≤ (p:ℝ)⁻¹ := by
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans
      (max_le (by rw [norm_pow]; exact bound) (by rw [norm_neg]; exact ne))
  have id : ((3*x^2+A:ℤ):K)*(r-x) =
      (y^2 - ((x^3+A*x+B:ℤ):K)) + (-((r-x)^2 * (r+((2*x:ℤ):K)))) := by
    rw [heq]
    push_cast
    ring
  by_contra! hn
  have lt : ‖-((r-x)^2 * (r+((2*x:ℤ):K)))‖ < ‖r-(x:K)‖ := by
    rw [norm_neg, norm_mul, norm_pow]
    have pos : 0 < ‖r-(x:K)‖ := lt_of_le_of_lt (by positivity) hn
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hm)
      (by rw [sq]; exact mul_lt_of_lt_one_right pos small)
  have con := lt_of_le_of_lt (PadicAlgCl.isNonarchimedean p _ _) (max_lt (hb.trans_lt hn) lt)
  rw [← id, norm_mul, he, one_mul] at con
  exact lt_irrefl _ con

omit [DecidableEq (PadicAlgCl p)] in
theorem head_data (hp : 3 < p) {Q : (ModCurve p A B).Point} {x : ℤ}
    (h : xOpt Q = some (x : ZMod p)) (hh : Q = -Q) :
    Q.yCoord = 0 ∧ (x:ZMod p)^3+(A:ZMod p)*x+B = 0 ∧ 3*(x:ZMod p)^2+A ≠ 0 := by
  obtain ⟨y, ns, rfl⟩ := xOpt_eq_some_iff.mp h
  rw [Point.neg_some, Point.some.injEq] at hh
  have hy : y = -y := by
    simpa [WeierstrassCurve.Affine.negY, ModCurve, M4Core.shortWeierstrassMod,
      M3HasseChebyshev.shortWeierstrass] using hh.2
  have ht : (2:ZMod p) ≠ 0 := by
    have ha : ¬ p ∣ 2 := fun d => (by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp ha)
  have hzero : y = 0 := (mul_eq_zero.mp
    (show (2:ZMod p)*y = 0 from by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hy)).resolve_left ht
  subst y
  have c := ((ModCurve p A B).nonsingular_iff' _ _).mp ns
  have h1 : (0:ZMod p)^2 = (x:ZMod p)^3+(A:ZMod p)*x+B :=
    (shortWeierstrass_equation _ _ _ _).mp c.1
  refine ⟨rfl, by simpa using h1.symm, ?_⟩
  intro he
  have hn := c.2
  change (0*(0:ZMod p) - (3 * (x:ZMod p)^2 + 2 * 0 * x + A) ≠ 0 ∨
    2 * (0:ZMod p) + 0 * x + 0 ≠ 0) at hn
  simp only [mul_zero, zero_mul, add_zero, he, sub_zero, ne_eq, not_true_eq_false, or_self] at hn

omit [DecidableEq (PadicAlgCl p)] in
theorem affine_eq {P : (Curve p A B).Point} (hn : P ≠ 0) :
    P.yCoord^2 = P.xCoord^3+(A:K)*P.xCoord+B := by
  cases P with
  | zero => exact False.elim (hn rfl)
  | some x y ns => exact (shortWeierstrass_equation _ _ _ _).mp ns.1

theorem first_branch {n : ℕ} {G : Type} [AddCommGroup G]
    {ρ : (Curve p A B).Point →+ G} {j : (ModCurve p A B).Point →+ G}
    (hr : Reduces ρ j)
    {P : Fin (n+1) → (Curve p A B).Point}
    {Q : Fin (n+1) → (ModCurve p A B).Point}
    {L : (ModCurve p A B).Point} {x : ℤ}
    (hL : xOpt L = some (x : ZMod p)) (hh : L = -L)
    (hrP : ∀ i, ρ (P i) = j (Q i)) (hi : Function.Injective (signedSum P))
    {s : Fin (n+1) → Bool} (hs : s ∈ reps Q L 0) (hp : 3 < p)
    (hfix : ∀ σ : Γ, ∀ i, conjPoint A B σ (P i) = P i ∨ conjPoint A B σ (P i) = -P i) :
    ‖(signedSum P s).xCoord - (x:K)‖ ≤ (p:ℝ)⁻¹ := by
  obtain ⟨h0, hx⟩ := xOpt_some.mp hL
  obtain ⟨hy, hg, hd⟩ := head_data hp hL hh
  have he : ρ (signedSum P s) = j (∑ i, signed Q s i) := by
    simp only [signedSum, signed, map_sum, apply_ite ρ, apply_ite j, map_neg, hrP]
  have hu : ∑ i, signed Q s i = L :=
    (mem_reps.mp hs).2.elim id (fun e => e.trans hh.symm)
  rw [hu] at he
  obtain ⟨sx, sy⟩ := (hr _ _ (signedSum_ne_zero hi s) h0 x hx).2.mp he
  rw [hy, ZMod.val_zero, Nat.cast_zero, sub_zero] at sy
  exact branch_estimate x A B _ _ sx
    (coordinate_half hp hfix s (fun Z => Z.yCoord) (yCoord_conjPoint A B) sy)
    (affine_eq (signedSum_ne_zero hi s)) hg hd

end V2Final
end
#print axioms V2Final.coordinate_half
#print axioms V2Final.branch_estimate
#print axioms V2Final.head_data
#print axioms V2Final.affine_eq
#print axioms V2Final.first_branch

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
noncomputable section
namespace V2Final
open T4 T4.Orbit T4.Slices T4.Weighted T4.Signs T4.Separation T4.Lift
open WeierstrassCurve.Affine EllipticCoverage EllipticCoverage.M1TwoTorsionSemaev
open scoped Classical

def branches (p : ℕ) (A B : ℤ) {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i => (x i : ZMod p)^3+(A:ZMod p)*x i+B = 0).card

theorem branches_eq {p : ℕ} [Fact p.Prime] (hp : 3 < p) {A B : ℤ}
    {n : ℕ} {Q : Fin n → (ModCurve p A B).Point} {x : Fin n → ℤ}
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) :
    branches p A B x = z Q := by
  unfold branches z
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun h => (head_data hp (hQ i) h).2.1⟩
  intro eq
  obtain ⟨y, ns, h⟩ := xOpt_eq_some_iff.mp (hQ i)
  have e : y^2 = (x i:ZMod p)^3+(A:ZMod p)*x i+B :=
    (shortWeierstrass_equation _ _ _ _).mp ns.1
  rw [eq] at e
  have hy : y = 0 := by simpa using e
  rw [h, Point.neg_some, Point.some.injEq]
  simp [WeierstrassCurve.Affine.negY, hy, ModCurve, M4Core.shortWeierstrassMod,
    M3HasseChebyshev.shortWeierstrass]

theorem sharp_at {A B : ℤ} {p : ℕ} [Fact p.Prime] [DecidableEq (PadicAlgCl p)]
    (hg : M4Core.IsGoodPrime A B p) {n : ℕ} (hn : 3 ≤ (n+1)+1)
    (x : Fin ((n+1)+1) → ℤ) (Q : Fin ((n+1)+1) → (ModCurve p A B).Point)
    (hQ : ∀ i, xOpt (Q i) = some (x i : ZMod p)) (N : ℤ) (hN : N ≠ 0)
    (heval : (snSlice A B (fun i : Fin (n+1) => x i.succ)).eval (x 0) = N) :
    2 ^ branches p A B x * (zeroLifts A B p x).card ≤ 4 * padicValNat p N.natAbs := by
  classical
  obtain ⟨G,instG,ρ,j,hj,hr⟩ := Reduction.exists_reduction hg
  let _ : AddCommGroup G := instG
  let Qt := fun i : Fin (n+1) => Q i.succ
  let xt := fun i : Fin (n+1) => x i.succ
  have hQt : ∀ i, xOpt (Qt i) = some (xt i : ZMod p) := fun i => hQ i.succ
  have hred : Reduces (A := A) (B := B) (p := p) ρ j := hr
  obtain ⟨P,y,hy,hP,hrP,hi⟩ := choose_lifts hg hred Qt xt hQt (padicValNat p N.natAbs)
  let r := fun s : Fin (n+1) → Bool => (signedSum P s).xCoord
  have hop (s : Fin (n+1) → Bool) : xOpt (signedSum P s) = some (r s) :=
    xOpt_some.mpr ⟨signedSum_ne_zero hi s, rfl⟩
  have hc := eval_snSlice_modEq_pow A B (x 0) hy
  change (snSlice A B xt).eval (x 0) = N at heval
  rw [heval] at hc
  let S := reps Qt (Q 0) 0
  have inj : ∀ s ∈ S, ∀ t ∈ S, r s = r t → s = t := by
    intro s hs t ht hst
    exact signedSum_xOpt_injOn hi (show s 0 = true from (mem_reps.mp hs).1)
      (show t 0 = true from (mem_reps.mp ht).1) ((hop s).trans ((congrArg Option.some hst).trans (hop t).symm))
  have root : ∀ s ∈ S, (snSlice A B y).eval₂ (Int.castRingHom (PadicAlgCl p)) (r s) = 0 :=
    fun s _ => snSlice_signed_root hn hP s (hop s)
  have sm : ∀ s ∈ S, ‖r s - (x 0 : PadicAlgCl p)‖ < 1 :=
    fun _ hs => close_at_label hred (hQ 0) hrP hi hs
  have fixP : ∀ σ : Gal((PadicAlgCl p)/ℚ_[p]), ∀ i,
      conjPoint A B σ (P i) = P i ∨ conjPoint A B σ (P i) = -P i :=
    fun σ i => (conjugate_lift hred hj (hQt i) (hP i) (hrP i) σ).imp_right And.left
  have count : 2 * S.card = 2 ^ z Qt * (zeroLifts A B p x).card := sign_count_zeroLifts hQ 0
  have hz : z Q = (if Q 0 = -Q 0 then 1 else 0) + z Qt := by
    unfold z
    simp only [Finset.card_filter, Qt]
    rw [Fin.sum_univ_succ]
    apply congrArg₂ (· + ·)
    · split <;> rfl
    · refine Finset.sum_congr rfl ?_
      intro i _
      split <;> rfl
  rw [branches_eq hg.2.1 hQ, hz, pow_add, mul_assoc, ← count]
  by_cases h0 : Q 0 = -Q 0
  · have h := PadicBound.root_bound (p:=p) S r (snSlice A B y) (x 0) N 0 (2*S.card)
      hN hc inj root sm (fun _ hs => by
        simpa only [pow_zero, pow_one] using first_branch hred (hQ 0) h0 hrP hi hs hg.2.1 fixP)
      (by simp)
    rw [ite_eq_left h0, pow_one]
    omega
  · have h := PadicBound.root_bound (p:=p) S r (snSlice A B y) (x 0) N 1 S.card
      hN hc inj root sm (fun s hs => by
        rw [pow_one]
        exact coordinate_half hg.2.1 fixP s (fun Z => Z.xCoord - (x 0:PadicAlgCl p))
          (fun σ Z => by rw [xCoord_conjPoint, map_sub, map_intCast]) (sm s hs))
      (by simp)
    rw [ite_eq_right h0, pow_zero, one_mul]
    omega

/-- The sharpened inequality with no representation, lift, valuation or
    depth hypotheses. The exponent counts the roots in all slots. -/
theorem semaev_sharp (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hd : ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2))
    (m : ℕ) (hm : 3 ≤ m) (x : Fin m → ℤ) :
    let N := MvPolynomial.eval (M1SemaevEval.pointEval m x A B) (M1SemaevSn.Sn m)
    N ≠ 0 → 2 ^ max 1 (branches p A B x) * (zeroLifts A B p x).card ≤
       4 * padicValNat p N.natAbs := by
  classical
  have hg : M4Core.IsGoodPrime A B p := ⟨Fact.out, hp, hd⟩
  intro N hN
  by_cases hb : branches p A B x ≤ 1
  · rw [max_eq_left hb, pow_one]
    have h := T4.Geometric.semaev_V2 A B p hg m hm x hN
    change (zeroLifts A B p x).card ≤ 2 * padicValNat p N.natAbs at h
    omega
  rw [max_eq_right (le_of_not_ge hb)]
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      by_cases he : (zeroLifts A B p x).Nonempty
      · obtain ⟨Q,hQ⟩ := he
        refine sharp_at hg hm x Q (mem_zeroLifts_iff.mp hQ).2 N hN ?_
        rw [eval_snSlice]
        have hx : (Fin.cons (x 0) (fun i : Fin (n+1) => x i.succ) :
            Fin ((n+1)+1) → ℤ) = x := by
          funext i
          cases i using Fin.cases <;> simp
        rw [hx]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, mul_zero]
        exact Nat.zero_le _

theorem explicit (A B : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hd : ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2))
    (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℤ) :
    let N := MvPolynomial.eval (M1SemaevEval.pointEval n x A B) (M1SemaevSn.Sn n)
    let k := (Finset.univ.filter fun i => (x i : ZMod p)^3+(A:ZMod p)*x i+B = 0).card
    N ≠ 0 → 2 ^ max 1 k *
      (Finset.univ.filter fun q : Fin n → (M4Core.shortWeierstrassMod p A B).Point =>
        (∑ i, q i) = 0 ∧ ∀ i, ∃ (y : ZMod p)
          (h : (M4Core.shortWeierstrassMod p A B).Nonsingular (x i : ZMod p) y),
          q i = WeierstrassCurve.Affine.Point.some (x i : ZMod p) y h).card
      ≤ 4 * padicValNat p N.natAbs := by
  exact semaev_sharp A B p hp hd n hn x

end V2Final
end
#print axioms V2Final.branches_eq
#print axioms V2Final.sharp_at
#print axioms V2Final.semaev_sharp

#check @V2Final.explicit
#print axioms V2Final.explicit
