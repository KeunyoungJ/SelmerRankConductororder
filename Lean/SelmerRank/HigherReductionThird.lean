import SelmerRank.HigherReductionSum

/-! A nonvertical chord through two points reducing to infinity has its
third intersection in the same chart. Its formal parameter is controlled
by the sum of the first two. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "w" => A.valuation
local notation "E" => W.map A.subtype

theorem formal_third (x y u v : L) (h : (E).toAffine.Equation x y)
    (h' : (E).toAffine.Equation u v) (hx : ¬(x ∈ A ∧ y ∈ A)) (hu : ¬(u ∈ A ∧ v ∈ A))
    (hn : ¬(x=u ∧ y=(E).toAffine.negY u v)) :
    let m := (E).toAffine.slope x u y v
    let p := (E).toAffine.addX x u m
    let q := (E).toAffine.negAddY x u y m
    let M := max (w (x/y)) (w (u/v))
    q ≠ 0 ∧ w (x/y + u/v + p/q) ≤ M^2 := by
  intro m p q M
  obtain ⟨hy,_,_⟩ := reduction_pole_chart A W x y h hx
  obtain ⟨hv,_,_⟩ := reduction_pole_chart A W u v h' hu
  let b := y-m*x
  obtain ⟨hM,hb,hr,hs⟩ := formal_slope_bound A W x y u v h h' hx hu hn
  change M < 1 at hM
  change b ≠ 0 at hb
  obtain ⟨hd,he⟩ := formal_sum_bounds A W (m/b) b⁻¹ M hM hr hs
  obtain ⟨h₁,h₂⟩ := formal_vieta E x y u v h h' hn
  change y*v*q = b^3-(E).a₂*b^2*m+(E).a₄*b*m^2-(E).a₆*m^3 at h₁
  change x*v*q+u*y*q+p*y*v =
    -(E).a₁*m*b^2-(E).a₂*b^2+(E).a₃*m^2*b+2*(E).a₄*m*b-3*(E).a₆*m^2 at h₂
  have hd₀ : formalLeading E (m/b) ≠ 0 := fun e => one_ne_zero (hd.symm.trans (e ▸ map_zero _))
  have hq : q ≠ 0 := by
    intro e
    apply hd₀
    unfold formalLeading
    rw [e,mul_zero] at h₁
    field_simp
    linear_combination -h₁
  refine ⟨hq,?_⟩
  rw [show x/y + u/v + p/q = formalSum E (m/b) b⁻¹ / formalLeading E (m/b) from by
    rw [eq_div_iff hd₀]
    unfold formalSum formalLeading
    field_simp
    linear_combination (x*v*q+u*y*q+p*y*v)*(-h₁)+(y*v*q)*h₂,
    map_div₀,hd,div_one]
  exact he

theorem formal_neg (p q : L) (hq : q ≠ 0) (M : A.ValueGroup)
    (hM : M < 1) (hp : w (p/q) ≤ M) (hz : w q⁻¹ ≤ M^3) :
    let y := (E).toAffine.negY p q
    ¬(p ∈ A ∧ y ∈ A) ∧ w (p/y + p/q) ≤ M^2 ∧ w (p/y) ≤ M := by
  intro y
  have h₂ : M^2 ≤ M := by rw [pow_two]; exact mul_le_of_le_one_right zero_le hM.le
  have h₃ : M^3 ≤ M^2 := by rw [pow_succ _ 2]; exact mul_le_of_le_one_right zero_le hM.le
  let r := (W.a₁:L)*(p/q)+(W.a₃:L)*q⁻¹
  have hr : w r ≤ M := by
    apply (w).map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₁)).trans hp
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₃)).trans
        (hz.trans (h₃.trans h₂))
  have hs : w (1+r) = 1 := by
    rw [(w).map_add_eq_of_lt_left (hr.trans_lt (by rw [map_one]; exact hM)),map_one]
  have hs' : 1+r ≠ 0 := fun e => one_ne_zero (hs.symm.trans (e ▸ map_zero _))
  have he : y = -q*(1+r) := by
    unfold y r
    rw [Affine.negY]
    change -q-(W.a₁:L)*p-(W.a₃:L) = _
    field_simp
    ring
  have hy : y ≠ 0 := he.trans_ne (mul_ne_zero (neg_ne_zero.mpr hq) hs')
  refine ⟨fun e => ?_,?_,?_⟩
  · have hv : w y = w q := by rw [he,map_mul,Valuation.map_neg,hs,mul_one]
    have hq' := (A.valuation_le_one_iff _).mpr e.2
    rw [hv] at hq'
    have hq'' : 1 < w q := by
      rw [map_inv₀] at hz
      exact (inv_lt_one₀ ((w).pos_iff.mpr hq)).mp (hz.trans_lt ((h₃.trans h₂).trans_lt hM))
    exact hq''.not_ge hq'
  · rw [show p/y+p/q = (p/q)*r/(1+r) from by rw [he]; field_simp; ring,
      map_div₀,hs,div_one,map_mul,pow_two]
    exact mul_le_mul' hp hr
  · rw [he,map_div₀,map_mul,Valuation.map_neg,hs,mul_one,←map_div₀]
    exact hp


end SelmerRank.HigherRecord
