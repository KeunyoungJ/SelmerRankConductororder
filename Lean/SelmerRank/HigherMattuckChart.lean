import SelmerRank.HigherReductionKernel

/-! Formal parameters around infinity for an integral Weierstrass
equation, including singular reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "w" => A.valuation
local notation "E" => W.map A.subtype
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map A.subtype))

def nearOrigin : P → Prop
  | .zero => True
  | .some x y _ => ¬(x ∈ A ∧ y ∈ A)

theorem nearOrigin_zero : nearOrigin A W 0 := trivial

theorem formal_chart_small (Q : P) (h : nearOrigin A W Q) :
    w (reductionParam A W Q) < 1 ∧ (Q ≠ 0 → reductionParam A W Q ≠ 0) := by
  cases Q with
  | zero => exact ⟨by rw [reductionParam,map_zero]; exact zero_lt_one,fun e => (e rfl).elim⟩
  | some x y hn =>
    obtain ⟨hy,ht,_⟩ := reduction_pole_chart A W x y hn.1 h
    have hx := (reduction_pole_orders A W x y hn.1 h).1
    exact ⟨ht,fun _ => div_ne_zero ((w).ne_zero_iff.mp (zero_lt_one.trans hx).ne') hy⟩

theorem formal_chart_add (Q R : P) (hq : nearOrigin A W Q)
    (hr : nearOrigin A W R) :
    let t := reductionParam A W Q
    let u := reductionParam A W R
    let M := max (w t) (w u)
    nearOrigin A W (Q+R) ∧ w (reductionParam A W (Q+R)-(t+u)) ≤ M^2 ∧
      w (reductionParam A W (Q+R)) ≤ M := by
  cases Q with
  | zero => simp [reductionParam,hr,←Affine.Point.zero_def]
  | some x y h =>
    cases R with
    | zero => simp [reductionParam,hq,←Affine.Point.zero_def]
    | some u v h' =>
      intro t l M
      have hx := hq
      have hu := hr
      by_cases hn : x=u ∧ y=(E).toAffine.negY u v
      · obtain ⟨rfl,he⟩ := hn
        rw [Affine.Point.add_of_Y_eq rfl he,show reductionParam A W 0 = 0 from rfl,zero_sub,
          Valuation.map_neg,map_zero]
        exact ⟨nearOrigin_zero A W,formal_vertical A W _ _ _ h.1 h'.1 hx hu he,zero_le⟩
      rw [Affine.Point.add_some hn]
      obtain ⟨ha,hb,hc⟩ := formal_add_chart A W x y u v h.1 h'.1 hx hu hn
      exact ⟨ha,hb,hc⟩


theorem formal_chart_nsmul (Q : P) (h : nearOrigin A W Q) (m : ℕ) :
    let t := reductionParam A W Q
    nearOrigin A W (m • Q) ∧ w (reductionParam A W (m • Q) - m • t) ≤ (w t)^2 ∧
      w (reductionParam A W (m • Q)) ≤ w t := by
  intro t
  induction m with
  | zero => simp [show reductionParam A W 0 = 0 from rfl,nearOrigin_zero]
  | succ m ih =>
    rw [succ_nsmul,succ_nsmul]
    obtain ⟨he,hb,hc⟩ := formal_chart_add A W _ _ ih.1 h
    have hi : w (reductionParam A W (m • Q)) ≤ w (reductionParam A W Q) := ih.2.2
    rw [max_eq_right hi] at hb hc
    refine ⟨he,?_,hc⟩
    rw [show reductionParam A W (m • Q + Q) - (m • t + t) =
      (reductionParam A W (m • Q + Q) - (reductionParam A W (m • Q)+t)) +
        (reductionParam A W (m • Q)-m • t) by ring]
    exact (w).map_add_le hb ih.2.1

theorem formal_chart_neg (Q : P) (h : nearOrigin A W Q) : nearOrigin A W (-Q) := by
  cases Q with
  | zero => simp [←Affine.Point.zero_def,nearOrigin_zero]
  | some x y he =>
    rw [Affine.Point.neg_some]
    intro h'
    apply h
    refine ⟨h'.1,?_⟩
    rw [←(E).toAffine.negY_negY x y,Affine.negY]
    exact sub_mem (sub_mem (neg_mem h'.2) (mul_mem W.a₁.property h'.1)) W.a₃.property

def formalSubgroup (b : A.ValueGroup) : AddSubgroup P where
  carrier := { Q | nearOrigin A W Q ∧ w (reductionParam A W Q) ≤ b }
  zero_mem' := ⟨nearOrigin_zero A W,by rw [show reductionParam A W 0 = 0 from rfl,map_zero]; exact zero_le⟩
  add_mem' := by
    intro Q R hq hr
    obtain ⟨he,_,hc⟩ := formal_chart_add A W Q R hq.1 hr.1
    exact ⟨he,hc.trans (max_le hq.2 hr.2)⟩
  neg_mem' := by
    intro Q hq
    have hn := formal_chart_neg A W Q hq.1
    refine ⟨hn,?_⟩
    by_cases he : Q = 0
    · rw [he,neg_zero,show reductionParam A W 0 = 0 from rfl,map_zero]
      exact zero_le
    have h := (formal_chart_add A W Q (-Q) hq.1 hn).2.1
    rw [add_neg_cancel,show reductionParam A W 0 = 0 from rfl,zero_sub,Valuation.map_neg] at h
    by_contra! hgt
    have ha := hq.2.trans_lt hgt
    rw [max_eq_right ha.le,(w).map_add_eq_of_lt_right ha,pow_two] at h
    have hs := (formal_chart_small A W (-Q) hn).1
    exact (mul_lt_of_lt_one_right (zero_le.trans_lt hgt) hs).not_ge h

end SelmerRank.HigherRecord
