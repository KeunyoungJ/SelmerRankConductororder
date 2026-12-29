import SelmerRank.HigherKramerOddUnitPair
import SelmerRank.HigherKramerOddTwo
import SelmerRank.HigherKramerOddPairClass
import SelmerRank.HigherKramerRootResidual

/-! With even order of the pair discriminant and nonsquare
separation, there is a rational affine point of nonsquare difference. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenPointChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_point (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (r : F) (hr : shortRhs W r = 0)
    (hd : w (-3*r^2-4*W.a₄) < 1) (ho : (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄))
    (hb : w (-(3*r/2)) = 1) (hs : ∀ z : F, z^2 ≠ -(3*r/2)) :
    ∃ x y : F, W.toAffine.Nonsingular x y ∧ ∀ z : F, z^2 ≠ x-r := by
  let a := finiteUnitsMap v d
  let D := -3*r^2-4*W.a₄
  let b := -(3*r/2)
  have h₂ := kramer_odd_v2 v hv
  have ha : w a.val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  have hD : D ≠ 0 := by
    intro hz
    apply W.Δ'.ne_zero
    change W.Δ = 0
    have h₁ : W.Δ = -16*(4*W.a₄^3+27*W.a₆^2) := by
      simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    rw [h₁,show W.a₆ = -(r^3+W.a₄*r) by unfold shortRhs at hr; linear_combination hr]
    unfold D at hz
    linear_combination 16*(3*r^2+W.a₄)^2*hz
  have ht : ∃ z u : F, w z < 1 ∧ z^2-D = a.val*u^2 := by
    rcases kramer_odd_pair_class v hv d he h D hD ho with ⟨z,hz⟩|⟨t,_,ht⟩
    · refine ⟨z,0,?_,by rw [hz]; simp⟩
      by_contra! h'
      apply hd.not_ge
      change 1 ≤ w D
      rw [←hz,map_pow]
      exact one_le_pow₀ h'
    obtain ⟨x,y,hx,_,hxy⟩ := kramer_odd_unit_pair v hv d he h
    have ht' : w t < 1 := by
      by_contra! h'
      apply hd.not_ge
      change 1 ≤ w D
      rw [ht,map_mul,ha,one_mul,map_pow]
      exact one_le_pow₀ h'
    refine ⟨t*x,t*y,?_,?_⟩
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hx).trans_lt ht'
    · rw [ht]
      change x^2-a.val*y^2 = a.val at hxy
      linear_combination t^2*hxy
  obtain ⟨z,u,hz,hu⟩ := ht
  let x := (-r+z)/2
  have h₁ : w (x-r) = 1 := by
    rw [show x-r = z/2+b by unfold x b; ring,
      (w).map_add_eq_of_lt_right (by rw [map_div₀,h₂,div_one,hb]; exact hz)]
    exact hb
  have h₃ : ∀ y : F, y^2 ≠ x-r := by
    intro y hy
    have hb' : b ≠ 0 := (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero)
    obtain ⟨q,hq⟩ := kramer_odd_perturb v hv 1 (-(z/2/b)) (by
      rw [(w).map_neg,map_div₀,map_div₀,h₂,hb,map_one,one_pow,div_one,div_one]
      exact hz)
    have hq' : q^2 = (x-r)/b := by
      rw [hq,show x-r = z/2+b by unfold x b; ring]
      field_simp
      ring
    have hn : x-r ≠ 0 := (w).ne_zero_iff.mp (h₁.trans_ne one_ne_zero)
    apply hs (y/q)
    change (y/q)^2 = b
    rw [div_pow,hy,hq',div_div_cancel₀ hn]
  have hn : x-r ≠ 0 := (w).ne_zero_iff.mp (h₁.trans_ne one_ne_zero)
  have h₄ : ∃ y : F, x-r = a.val*y^2 := by
    rcases kramer_odd_pair_class v hv d he h _ hn
      (by rw [completionOrder,h₁,WithZero.log_one,neg_zero]; exact dvd_zero _) with ⟨y,hy⟩|⟨y,_,hy⟩
    · exact (h₃ y hy).elim
    · exact ⟨y,hy⟩
  obtain ⟨y,hy⟩ := h₄
  refine ⟨x,a.val*y*u/2,?_,h₃⟩
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
  rw [Affine.equation_iff]
  simp
  have h₅ : x^3+W.a₄*x+W.a₆ = (x-r)*(z^2-D)/4 := by
    unfold D x
    unfold shortRhs at hr
    linear_combination hr
  rw [h₅,hy,hu]
  ring

end SelmerRank.HigherRecord
