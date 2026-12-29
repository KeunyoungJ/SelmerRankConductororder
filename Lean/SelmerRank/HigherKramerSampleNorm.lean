import SelmerRank.HigherKramerSampleLift
import SelmerRank.HigherKramerUniqueRoot

/-! When the close pair of roots splits the lifted trace is not
a double, detected by a nonsquare difference to the close root. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v
local instance kramerSampleNormChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_sample_norm (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (r : F) (hr : shortRhs W r = 0)
    (hc : w (3*r^2+W.a₄) = 1) (hd : w (-3*r^2-4*W.a₄) < 1)
    (t : F) (ht : t^2 = -3*r^2-4*W.a₄) :
    ∃ P : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Point,
      ∀ Q, 2 • Q ≠ ellipticNorm W P := by
  let a := finiteUnitsMap v d
  let D := -3*r^2-4*W.a₄
  let b := -(3*r/2)
  have ha : w a.val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  let e : A := ⟨a.val,ha.le⟩
  have he' : ¬IsSquare (φ e) := by
    intro hs
    obtain ⟨z,hz⟩ := local_residue_square_lift v hv e
      ((localResidue_nonzero_iff_valuation_one v e).mpr ha) hs
    exact h z hz
  have h₂ := (localTame_constants v hv).1
  have h₄ := (localTame_constants v hv).2.1
  have h₃ : w (3:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v (by norm_num),
      (coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero]
  have hr₀ : w r = 1 := by
    have hh : w ((3*r)^2) = 1 := by
      rw [show (3*r)^2 = D+4*(3*r^2+W.a₄) by unfold D; ring,
        (w).map_add_eq_of_lt_right (by rw [map_mul,h₄,hc,one_mul]; exact hd),
        map_mul,h₄,hc,one_mul]
    rw [map_pow,map_mul,h₃,one_mul] at hh
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hh
  have hb : w b = 1 := by
    rw [show b = -(3*r/2) from rfl,(w).map_neg,map_div₀,map_mul,h₂,h₃,hr₀,one_mul,div_one]
  have hp : w W.a₄ ≤ 1 := by
    rw [show W.a₄ = (3*r^2+W.a₄)-3*r^2 by ring]
    apply ((w).map_sub _ _).trans
    rw [hc,map_mul,map_pow,h₃,hr₀,one_pow,one_mul,max_self]
  have hq : w W.a₆ ≤ 1 := by
    rw [show W.a₆ = -(r^3+W.a₄*r) by unfold shortRhs at hr; linear_combination hr,(w).map_neg]
    apply ((w).map_add _ _).trans
    rw [map_pow,map_mul,hr₀,one_pow,mul_one]
    exact max_le le_rfl hp
  let p : A := ⟨W.a₄,hp⟩
  let q : A := ⟨W.a₆,hq⟩
  let R : A := ⟨r,hr₀.le⟩
  let c : A := ⟨b,hb.le⟩
  have hr' : φ R ^ 3 + φ p * φ R + φ q = 0 := by
    rw [←map_pow,←map_mul,←map_add,←map_add,←map_zero φ]
    exact congrArg φ (Subtype.ext (show r^3+W.a₄*r+W.a₆=0 from hr))
  have hb' : 3 * φ R + 2 * φ c = 0 := by
    rw [←map_ofNat φ 3,←map_ofNat φ 2,←map_mul,←map_mul,←map_add,←map_zero φ]
    exact congrArg φ (Subtype.ext (show 3*r+2*(-(3*r/2))=0 by ring))
  have hd' : 3 * φ R ^ 2 + 4 * φ p = 0 := by
    rw [←map_ofNat φ 3,←map_ofNat φ 4,←map_pow,←map_mul,←map_mul,←map_add,
      IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff (v:=w)).mpr
    change w (3*r^2+4*W.a₄) < 1
    rw [show 3*r^2+4*W.a₄ = -D by unfold D; ring,(w).map_neg]
    exact hd
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=QuadraticField a h) A
  obtain ⟨x,y,hxy,⟨P,hP⟩,hn⟩ := kramer_sample_lift v a h B hB hv e rfl he'
    W p q R c rfl rfl hr' hb' ((localResidue_nonzero_iff_valuation_one v c).mpr hb) hd'
  let u := (-r+t)/2
  have hu : shortRhs W u = 0 := by
    unfold shortRhs at hr ⊢
    unfold u
    linear_combination hr + (t-3*r)/8*ht
  have ht' : w t < 1 := by
    by_contra! hz
    rw [←ht,map_pow] at hd
    exact hd.not_ge (one_le_pow₀ hz)
  let z : A := ⟨t/2,by change w (t/2) ≤ 1; rw [map_div₀,h₂,div_one]; exact ht'.le⟩
  have hz : φ z = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff (v:=w)).mpr
    change w (t/2) < 1
    rw [map_div₀,h₂,div_one]
    exact ht'
  refine ⟨P,?_⟩
  intro Q hQ
  rw [hP] at hQ
  obtain ⟨s,hs⟩ := kramer_double_square W u hu _ _ hxy Q hQ
  have hs' : s^2 = (x-R-c-z : A).val := by
    rw [hs]
    change x.val-u = x.val-r-b-t/2
    unfold u b
    ring
  have hs₀ : w s ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
    rw [←map_pow,hs',one_pow]
    exact (x-R-c-z).property
  let S : A := ⟨s,hs₀⟩
  have hh : S^2 = x-R-c-z := Subtype.ext hs'
  apply hn
  refine ⟨φ S,?_⟩
  rw [←map_mul,←pow_two,hh,map_sub,map_sub,map_sub,hz,sub_zero]

end SelmerRank.HigherRecord

