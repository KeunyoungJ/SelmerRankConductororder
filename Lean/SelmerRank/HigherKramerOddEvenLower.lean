import SelmerRank.HigherKramerOddExtensionSquare
import SelmerRank.HigherKramerOddEvenPoint
import SelmerRank.HigherKramerNormSquare
import SelmerRank.HigherKramerOddTwistIndex

/-! A non-norm at even pair order is detected either on the original
curve or on its unit twist, whose norm index is equal. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenLowerChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_nonzero (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (r : F) (hr : shortRhs W r = 0)
    (hc : w (3*r^2+W.a₄) = 1) (hd : w (-3*r^2-4*W.a₄) < 1)
    (ho : (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄))
    (hb : w (-(3*r/2)) = 1) (hs : ∀ z : F, z^2 ≠ -(3*r/2)) :
    quadraticNormDimension (finiteUnitsMap v d) h W ≠ 0 := by
  obtain ⟨x,y,hxy,hn⟩ := kramer_odd_even_point v hv d he h W r hr hd ho hb hs
  intro he'
  have hh := kramer_finite_card v _ h W W.Δ'.ne_zero
  rw [he',pow_zero] at hh
  let : Subsingleton (quadraticNormQuotient (finiteUnitsMap v d) h W) :=
    (Nat.card_eq_one_iff_unique.mp hh).1
  let P := Affine.Point.some x y hxy
  let N := ellipticNorm (L:=QuadraticField (finiteUnitsMap v d) h) W
  have hP : (QuotientAddGroup.mk P : W.toAffine.Point ⧸ N.range) = 0 := Subsingleton.elim _ _
  obtain ⟨Q,hQ⟩ := (QuotientAddGroup.eq_zero_iff _).mp hP
  have hx : x ≠ r := by
    intro e
    exact hn 0 (by rw [e,sub_self,zero_pow (by decide)])
  obtain ⟨z,hz⟩ := kramer_norm_square _ h W r hr
    (fun p q hp _ => kramer_odd_extension_square v hv d he h W r hr hc hd p q hp)
    x y hxy hx Q hQ
  exact hn z hz

theorem kramer_odd_even_lower (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (r : F) (hr : shortRhs W r = 0)
    (hc : w (3*r^2+W.a₄) = 1) (hd : w (-3*r^2-4*W.a₄) < 1)
    (ho : (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v d) h W ≠ 0 := by
  let a := finiteUnitsMap v d
  let D := -3*r^2-4*W.a₄
  let b := -(3*r/2)
  have ha : w a.val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  have hb : w b = 1 := by
    have hh : w ((3*r)^2) = 1 := by
      have h₄ := kramer_odd_v4 v hv
      rw [show (3*r)^2 = D+4*(3*r^2+W.a₄) by unfold D; ring,
        (w).map_add_eq_of_lt_right (by rw [map_mul,h₄,hc,one_mul]; exact hd),
        map_mul,h₄,hc,one_mul]
    rw [map_pow] at hh
    rw [show b = -(3*r/2) from rfl,(w).map_neg,map_div₀,kramer_odd_v2 v hv,div_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hh
  by_cases hs : ∃ y : F, y^2 = b
  · obtain ⟨y,hy⟩ := hs
    have hn : y ≠ 0 := fun hz => (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero)
      (by rw [←hy,hz]; simp)
    let V := localShortTwist W.a₄ W.a₆ a
    have hw : W = localShort W.a₄ W.a₆ := by
      ext1
      · exact W.a₁_of_isShortNF
      · exact W.a₂_of_isShortNF
      · exact W.a₃_of_isShortNF
      · rfl
      · rfl
    have ht : V.Δ ≠ 0 := by
      have hh : V.Δ = a.val^6 * W.Δ := by
        simp [V,localShortTwist,localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
          WeierstrassCurve.b₆,WeierstrassCurve.b₈]
        ring
      rw [hh]
      exact mul_ne_zero (pow_ne_zero _ a.ne_zero) W.Δ'.ne_zero
    let : V.IsElliptic := V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr ht)
    let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
    have hr' : shortRhs V (a.val*r) = 0 := by
      change (a.val*r)^3+(a.val^2*W.a₄)*(a.val*r)+a.val^3*W.a₆ = 0
      unfold shortRhs at hr
      linear_combination a.val^3*hr
    have hc' : w (3*(a.val*r)^2+V.a₄) = 1 := by
      rw [show 3*(a.val*r)^2+V.a₄ = a.val^2*(3*r^2+W.a₄) by change _+a.val^2*W.a₄ = _; ring,
        map_mul,map_pow,ha,one_pow,one_mul,hc]
    have hD : -3*(a.val*r)^2-4*V.a₄ = a.val^2*D := by
      change _-4*(a.val^2*W.a₄) = _
      unfold D
      ring
    have hd' : w (-3*(a.val*r)^2-4*V.a₄) < 1 := by
      rw [hD,map_mul,map_pow,ha,one_pow,one_mul]
      exact hd
    have ho' : (2:ℤ) ∣ completionOrder v (-3*(a.val*r)^2-4*V.a₄) := by
      rw [completionOrder,hD,map_mul,map_pow,ha,one_pow,one_mul]
      exact ho
    have hb' : -(3*(a.val*r)/2) = a.val*b := by unfold b; ring
    have hs' (z : F) : z^2 ≠ -(3*(a.val*r)/2) := by
      intro e
      apply h (z/y)
      rw [div_pow,e,hb',←hy,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
    have hi := kramer_odd_even_nonzero v hv d he h V _ hr' hc' hd' ho'
      (by rw [hb',map_mul,ha,hb,one_mul]) hs'
    have ht' : (localShort W.a₄ W.a₆).Δ ≠ 0 := by rw [←hw]; exact W.Δ'.ne_zero
    have htw := kramer_odd_twist_index v hv a h W.a₄ W.a₆ ht' ht
    rw [←hw] at htw
    exact htw.trans_ne hi
  push Not at hs
  exact kramer_odd_even_nonzero v hv d he h W r hr hc hd ho hb hs

end SelmerRank.HigherRecord
