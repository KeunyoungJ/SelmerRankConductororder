import SelmerRank.HigherKramerOddExtensionUnit
import SelmerRank.HigherKramerOddTwo
import SelmerRank.HigherKramerOddPairClass

/-! A simple root separated from a close pair by a unit gives
square differences on all affine extension points. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddExtSquareChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_extension_square (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] (r : F) (hr : shortRhs W r = 0)
    (hc : w (3*r^2+W.a₄) = 1) (hd : w (-3*r^2-4*W.a₄) < 1)
    (x y : QuadraticField (finiteUnitsMap v d) h)
    (hxy : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Nonsingular x y) :
    ∃ z, z^2 = x - algebraMap F _ r := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=L) (LocalIntegers v)
  have ha : w a.val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  let D := -3*r^2-4*W.a₄
  let b := -(3*r/2)
  let u := x+i (r/2)
  have h₂ := kramer_odd_v2 v hv
  have h₄ := kramer_odd_v4 v hv
  have hb : w b = 1 := by
    have hh : w ((3*r)^2) = 1 := by
      rw [show (3*r)^2 = D+4*(3*r^2+W.a₄) by unfold D; ring,
        (w).map_add_eq_of_lt_right (by rw [map_mul,h₄,hc,one_mul]; exact hd),
        map_mul,h₄,hc,one_mul]
    rw [map_pow] at hh
    rw [show b = -(3*r/2) from rfl,(w).map_neg,map_div₀,h₂,div_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hh
  by_cases hu : B.valuation u < 1
  · have hb' : B.valuation (i b) = 1 := (kramer_extension_unit v a h B hB b hb.le).1.mpr hb
    have hn : i b ≠ 0 := (B.valuation).ne_zero_iff.mp (hb'.trans_ne one_ne_zero)
    have hs : ∃ z : L, z^2 = i b := by
      have h₁ : b ≠ 0 := (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero)
      have ho : (2:ℤ) ∣ completionOrder v b := by rw [completionOrder,hb,WithZero.log_one,neg_zero]; exact dvd_zero _
      rcases kramer_odd_pair_class v hv d he h b h₁ ho with ⟨z,hz⟩|⟨z,_,hz⟩
      · exact ⟨i z,by rw [←map_pow,hz]⟩
      · exact ⟨quadraticRoot a h * i z,by rw [mul_pow,quadraticRoot_sq,←map_pow,←map_mul,←hz]⟩
    obtain ⟨z,hz⟩ := hs
    obtain ⟨q,hq⟩ := kramer_odd_extension_close v a h B hB hv ha (1+u/i b) (by
      rw [add_sub_cancel_left,map_div₀,hb',div_one]
      exact hu)
    refine ⟨z*q,?_⟩
    rw [mul_pow,hz,hq,mul_add,mul_one,mul_div_cancel₀ _ hn]
    unfold u b
    rw [map_neg,map_div₀,map_mul,map_ofNat,map_ofNat,map_div₀,map_ofNat]
    ring
  have hδ : w (D/4) < 1 := by rw [map_div₀,h₄,div_one]; exact hd
  have hδ' : B.valuation (i (D/4)) < 1 := (kramer_extension_unit v a h B hB _ hδ.le).2.mpr hδ
  have hn : u ≠ 0 := (B.valuation).ne_zero_iff.mp (one_pos.trans_le (le_of_not_gt hu)).ne'
  obtain ⟨q,hq⟩ := kramer_odd_extension_close v a h B hB hv ha (1-i (D/4)/u^2) (by
    rw [sub_right_comm,sub_self,zero_sub,(B.valuation).map_neg,map_div₀,map_pow,div_lt_iff₀
      (pow_pos (one_pos.trans_le (le_of_not_gt hu)) _),one_mul]
    exact hδ'.trans_le (one_le_pow₀ (le_of_not_gt hu)))
  have hq' : q ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),eq_comm,sub_eq_zero,eq_comm,div_eq_iff (pow_ne_zero _ hn),one_mul] at hq
    rw [hq,map_pow] at hδ'
    exact hδ'.not_ge (one_le_pow₀ (le_of_not_gt hu))
  have hy : y^2 = (x-i r)*(u^2-i (D/4)) := by
    rw [shortPoint_equation V _ _ hxy]
    have hroot : (i r)^3 + i W.a₄*i r + i W.a₆ = 0 := by
      rw [←map_pow,←map_mul,←map_add,←map_add,show r^3+W.a₄*r+W.a₆=0 from hr,map_zero]
    unfold shortRhs u D
    rw [map_div₀,map_div₀,map_sub,map_mul,map_mul,map_neg,map_ofNat,map_pow,map_ofNat,map_ofNat]
    change x^3+i W.a₄*x+i W.a₆ = _
    linear_combination hroot
  have hh : (u*q)^2 = u^2-i (D/4) := by
    rw [mul_pow,hq,mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  exact ⟨y/(u*q),by rw [div_pow,hy,←hh,mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero hn hq'))]⟩

end SelmerRank.HigherRecord
