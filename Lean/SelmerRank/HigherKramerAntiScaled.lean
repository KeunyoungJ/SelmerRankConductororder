import SelmerRank.HigherKramerAntiIndex
import SelmerRank.HigherKramerTwistIndex
import SelmerRank.HigherKramerLocal
import SelmerRank.HigherKramerHalfExplicit

/-! The additive case with a ramified pair and isolated root of
order one reduces to the unit case by twisting. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerAntiScaledChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_anti_scaled (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r t : F) (hr : shortRhs W r = 0)
    (ht : t ≠ 0) (hD : -3*r^2-4*W.a₄ = (finiteUnitsMap v d).val*t^2)
    (hb : w r = w (finiteUnitsMap v d).val)
    (hu : w ((finiteUnitsMap v d).val*t^2) < w (finiteUnitsMap v d).val^2) :
    let a := finiteUnitsMap v d
    let V := localShort (W.a₄ / a.val^2) (W.a₆ / a.val^3)
    quadraticNormDimension a h W =
      if ∃ y : F, y^2 = 3*(r/a.val)^2+V.a₄ ∧ ∃ m : F, m^2 = 3*(r/a.val)+2*y then 1 else 0 := by
  let a := finiteUnitsMap v d
  let V := localShort (W.a₄ / a.val^2) (W.a₆ / a.val^3)
  let x := r/a.val
  let y := t/a.val
  have ha := a.ne_zero
  have hV : localShortTwist V.a₄ V.a₆ a = W := by
    ext1
    · exact W.a₁_of_isShortNF.symm
    · exact W.a₂_of_isShortNF.symm
    · exact W.a₃_of_isShortNF.symm
    · exact mul_div_cancel₀ _ (pow_ne_zero _ ha)
    · exact mul_div_cancel₀ _ (pow_ne_zero _ ha)
  have hΔ : W.Δ = a.val^6 * V.Δ := by
    rw [←hV]
    simp [localShortTwist,localShort,V,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hd : V.Δ ≠ 0 := fun e => W.Δ'.ne_zero (by change W.Δ = 0; rw [hΔ,e,mul_zero])
  let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : V.IsElliptic := V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hx : shortRhs V x = 0 := by
    change (r/a.val)^3+(W.a₄/a.val^2)*(r/a.val)+W.a₆/a.val^3 = 0
    field_simp
    unfold shortRhs at hr
    linear_combination hr
  have hxy : V.toAffine.Nonsingular x 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero V.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [shortRhs] using hx.symm
  have h₁ : -3*x^2-4*V.a₄ = a.val*y^2 := by
    change -3*(r/a.val)^2-4*(W.a₄/a.val^2) = a.val*(t/a.val)^2
    field_simp
    linear_combination hD
  have h₂ : w (-(3*x/2)) = 1 := by
    have h₃ : w (3:F) = 1 := by
      rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
        (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
    rw [(w).map_neg,map_div₀,map_mul,h₃,one_mul,(localTame_constants v hv).1,div_one,
      show x = r/a.val from rfl,map_div₀,hb,div_self ((w).ne_zero_iff.mpr ha)]
  have h₃ : w (a.val*y^2) < 1 := by
    rw [show y = t/a.val from rfl,div_pow,←mul_div_assoc,map_div₀,map_pow,div_lt_iff₀
      (pow_pos ((w).pos_iff.mpr ha) _),one_mul]
    exact hu
  have hi := kramer_twist_index v hv a h V.a₄ V.a₆ hd (hV.symm ▸ W.Δ'.ne_zero)
  rw [hV] at hi
  dsimp only
  rw [←hi,show localShort V.a₄ V.a₆ = V from rfl,
    kramer_anti_index v hv d he h V x y hx hxy (div_ne_zero ht ha) h₁ h₂ h₃]
  congr 1
  apply propext
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨u,m,_,hu',hm⟩ := kramer_half_root V x hx hxy P hP
    exact ⟨u,hu',m,hm⟩
  · rintro ⟨u,hu',m,hm⟩
    apply kramer_half_explicit V x _ _ hxy 0 u m
    · simp
    · linear_combination hu'
    · simp
    · linear_combination hm

end SelmerRank.HigherRecord

