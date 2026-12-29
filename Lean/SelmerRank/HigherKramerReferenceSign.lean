import SelmerRank.HigherKramerPotentialUnit
import SelmerRank.HigherKramerPotentialRatio

/-! The separated-root sign condition follows from a split reference and the two local sign properties. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

theorem kramer_reference_sign (hS : PotentialSignInput R) (hI : IntegralJSignStability R)
    (H : TamePotentialReference R) : TameIsolatedSign R := by
  intro v p a r b hd hb he ha
  let F := LocalField v
  let w := localValuation v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  let d := finiteUnitsMap v a
  let W := localEquation v p
  let V := localTwistEquation v a p
  have hv := hd.2.2.2.1
  have ht := kramer_tame_six v hv
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v ht).2,neg_zero,WithZero.exp_zero]
  have h₆ : w (6:F) = 1 := by
    rw [show (6:F)=2*3 by ring,map_mul,(localTame_constants v ht).1,h₃,mul_one]
  have h₁ : w d.val = WithZero.exp (-1) := by
    change w (algebraMap K F a.val) = _
    rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,hd.2.2.1]
  have h₂ : b ≠ 0 := by
    rcases hb with rfl|rfl
    · exact one_ne_zero
    · exact d.ne_zero
  have hn : r ≠ 0 := (w).ne_zero_iff.mp (he.trans_ne ((w).ne_zero_iff.mpr h₂))
  have hu : w (-6*(r/b)) = 1 := by
    rw [map_mul,(w).map_neg,h₆,map_div₀,he,div_self ((w).ne_zero_iff.mpr h₂),mul_one]
  obtain ⟨hg,t,ht₀,ht₁,hW⟩ := kramer_potential_ratio v ht p.1 p.2 r hd.2.2.2.2.2.1 hn hd.1
    (by rw [he]; exact ha)
  obtain ⟨hV,hg',hr⟩ := kramer_potential_twist v p.1 p.2 d hd.1 hg
  have hW' : w (-W.c₆/W.c₄) = w b := by
    change w (-(localShort (p.1:F) (p.2:F)).c₆/(localShort (p.1:F) (p.2:F)).c₄) = _
    rw [hW,map_mul,map_pow,ht₁,one_pow,mul_one,map_mul,(w).map_neg,h₆,one_mul,he]
  have hV' : w (-V.c₆/V.c₄) = w d.val * w b := by
    change w (-(localShortTwist (p.1:F) (p.2:F) d).c₆/(localShortTwist (p.1:F) (p.2:F) d).c₄) = _
    rw [hr,map_mul]
    exact congrArg (_ * ·) hW'
  have hsign : R.bit v V + R.bit v W = if ∃ z : F, z^2 = -(-6*(r/b)) then 1 else 0 := by
    rcases hb with rfl|rfl
    · exact kramer_reference_unit v R hS hI H hv W V hd.1 hV hg hg' _ hu t ht₀
        (by rw [div_one]; exact hW) (by rw [hV',map_one,mul_one,h₁])
    rw [add_comm]
    exact kramer_reference_unit v R hS hI H hv V W hV hd.1 hg' hg _ hu (d.val*t)
      (mul_ne_zero d.ne_zero ht₀)
      (by change -(localShortTwist (p.1:F) (p.2:F) d).c₆/(localShortTwist (p.1:F) (p.2:F) d).c₄ = _
          rw [hr,hW]; field_simp; rfl) (hW'.trans h₁)
  have hs : (∃ z : F, z^2 = -(-6*(r/b))) ↔ ∃ z : F, z^2 = 3*(r/b)/2 := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z/2,by rw [div_pow,hz]; ring⟩
    · rintro ⟨z,hz⟩
      exact ⟨2*z,by rw [mul_pow,hz]; ring⟩
  rw [hs] at hsign
  exact hsign

end SelmerRank.HigherRecord

