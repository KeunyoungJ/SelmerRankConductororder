import SelmerRank.HigherReductionSlope
import SelmerRank.HigherMattuckChart

/-! Quantitative control of subtraction near an affine point. -/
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

theorem formal_pole_parameter (x y : L) (h : (E).toAffine.Equation x y)
    (hx : ¬(x ∈ A ∧ y ∈ A)) : w x * (w (x/y))^2 = 1 := by
  obtain ⟨_,_,he⟩ := reduction_pole_orders A W x y h hx
  have hy := (reduction_pole_chart A W x y h hx).1
  rw [map_div₀,div_pow,he]
  have hx₀ := (zero_lt_one.trans (reduction_pole_orders A W x y h hx).1).ne'
  field_simp

theorem formal_slope_pole (x u l : L) (h : 1 < w l) (hx : w x < (w l)^2) (hu : w u < (w l)^2) :
    w ((E).toAffine.addX x u l) = (w l)^2 := by
  have h₂ : w l < (w l)^2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans h) h
  have h₃ : w ((W.a₁:L)*l) < (w l)^2 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (A.valuation_le_one _)).trans_lt h₂
  have h₄ : w (W.a₂:L) < (w l)^2 := (A.valuation_le_one _).trans_lt (h.trans h₂)
  have he : w (l^2+(W.a₁:L)*l) = (w l)^2 := by
    rw [(w).map_add_eq_of_lt_left (by rw [map_pow]; exact h₃),map_pow]
  have he' : w (l^2+(W.a₁:L)*l-(W.a₂:L)) = (w l)^2 := by
    rw [(w).map_sub_eq_of_lt_left (he.symm ▸ h₄),he]
  have he'' : w (l^2+(W.a₁:L)*l-(W.a₂:L)-x) = (w l)^2 := by
    rw [(w).map_sub_eq_of_lt_left (he'.symm ▸ hx),he']
  change w (l^2+(W.a₁:L)*l-(W.a₂:L)-x-u) = _
  rw [(w).map_sub_eq_of_lt_left (he''.symm ▸ hu),he'']

theorem formal_chart_bounded (r : L) (hr : 0 < w r) (hr' : w r < 1)
    (x y : L) (h : (E).toAffine.Nonsingular x y)
    (hn : Affine.Point.some x y h ∉ formalSubgroup A W (w r)) :
    w x ≤ (w r)⁻¹ ^ 2 ∧ w y ≤ (w r)⁻¹ ^ 3 := by
  by_cases hx : x ∈ A ∧ y ∈ A
  · have ht := (one_le_inv₀ hr).mpr hr'.le
    exact ⟨((A.valuation_le_one_iff _).mpr hx.1).trans (one_le_pow₀ ht),
      ((A.valuation_le_one_iff _).mpr hx.2).trans (one_le_pow₀ ht)⟩
  have hu : w r < w (x/y) := lt_of_not_ge fun e => hn ⟨hx,e⟩
  have ht := formal_pole_parameter A W x y h.1 hx
  have he := (reduction_pole_chart A W x y h.1 hx).2.2
  rw [map_inv₀] at he
  have hq : w x = (w (x/y))⁻¹ ^ 2 := by
    rw [inv_pow,←one_div,eq_div_iff (pow_ne_zero _ (hr.trans hu).ne')]
    exact ht
  refine ⟨hq.trans_le (pow_le_pow_left₀ zero_le (inv_le_inv₀ (hr.trans hu) hr |>.mpr hu.le) _),?_⟩
  rw [←inv_inv (w y),inv_pow,he]
  exact (inv_le_inv₀ (pow_pos (hr.trans hu) _) (pow_pos hr _)).mpr (pow_le_pow_left₀ zero_le hu.le _)

theorem formal_slope_bounded (r : L) (hr : 0 < w r) (hr' : w r < 1)
    (x y u v : L) (h : (E).toAffine.Nonsingular x y) (h' : (E).toAffine.Nonsingular u v)
    (hx : w x ≤ (w r)⁻¹^2) (hu : w u ≤ (w r)⁻¹^2)
    (hn : Affine.Point.some x y h - Affine.Point.some u v h' ∉ formalSubgroup A W (w r)) :
    ∃ l : L, w l ≤ (w r)⁻¹ ∧ l*(x-u)=y-(E).toAffine.negY u v ∧
      l*(y-v)=slopeFactor E x y u := by
  rw [sub_eq_add_neg,Affine.Point.neg_some] at hn
  have hneq : ¬(x=u ∧ y=(E).toAffine.negY u ((E).toAffine.negY u v)) := by
    intro e
    rw [Affine.Point.add_of_Y_eq e.1 e.2] at hn
    exact hn (zero_mem _)
  obtain ⟨h₁,h₂⟩ := slope_relations E x y u _ h.1 ((Affine.equation_neg _ _).mpr h'.1) hneq
  rw [Affine.negY_negY] at h₂
  rw [Affine.Point.add_some hneq] at hn
  let l := (E).toAffine.slope x u y ((E).toAffine.negY u v)
  refine ⟨l,?_,h₁,h₂⟩
  have hX := (formal_chart_bounded A W r hr hr' _ _ _ hn).1
  by_contra! he
  have hl := pow_lt_pow_left₀ he zero_le (by decide : 2 ≠ 0)
  have he₁ := (one_le_inv₀ hr).mpr hr'.le
  rw [formal_slope_pole A W _ _ _ (he₁.trans_lt he) (hx.trans_lt hl) (hu.trans_lt hl)] at hX
  exact hl.not_ge hX

end SelmerRank.HigherRecord
