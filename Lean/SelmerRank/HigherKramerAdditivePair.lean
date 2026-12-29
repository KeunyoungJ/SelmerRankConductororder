import SelmerRank.HigherKramerPairIndex
import SelmerRank.HigherKramerRootDistance
import SelmerRank.TameResidueField
import SelmerRank.QuarticSmoothAffineChart

/-! Additive reduction with an isolated rational root and
the other two roots split by the unramified quadratic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerAdditivePairChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_additive_pair (hC : LocalConductorInput K)
    (p : A × A) (d : Kˣ) (he : ordPrime K v d = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hd : (localEquation v p).Δ ≠ 0) (hp : localPrimitive v p)
    (hc : localConductorExponent v hC (localEquation v p) ≠ 0) (ha : w (p.1:F) < 1)
    (r : F) (hr : r^3+(p.1:F)*r+(p.2:F) = 0)
    (hu : completionOrder v (3*r^2+(p.1:F)) = 2)
    (t : F) (ht : t ≠ 0) (hD : -3*r^2-4*(p.1:F) = (finiteUnitsMap v d).val*t^2) :
    (quadraticNormDimension (finiteUnitsMap v d) h (localEquation v p) : ZMod 2) =
      (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2) := by
  have hF : localForm v p ≠ 0 := by
    intro hz
    rw [localEquation_disc,localDiscriminant,hz,mul_zero] at hd
    exact hd rfl
  have hf : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hz
    rw [localConductor_tame_primitive hC v p hv hp hF,ite_eq_right hz] at hc
    exact hc rfl
  have hA : p.1 ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    exact (Valuation.mem_maximalIdeal_iff (v:=w)).mpr ha
  have hB : w (p.2:F) < 1 := by
    have hz : (localForm v p) - 4*p.1^3 ∈ localResidueIdeal v 1 :=
      (localResidueIdeal v 1).sub_mem hf ((localResidueIdeal v 1).mul_mem_left _
        ((localResidueIdeal v 1).pow_mem_of_mem hA 3 (by decide)))
    rw [localForm,add_sub_cancel_left,localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,
      map_mul,map_pow,map_ofNat] at hz
    have h₂₇ : (27:LocalResidue v) ≠ 0 := by
      rw [show (27:LocalResidue v) = 3^3 by ring]
      exact pow_ne_zero _ (tameResidue_three_ne_zero v hv)
    have h₂ := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left h₂₇)
    exact lt_of_le_of_ne p.2.property (fun hz' => (localResidue_nonzero_iff_valuation_one v _).mpr hz' h₂)
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hr' : W.toAffine.Nonsingular r 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [Affine.equation_iff]
    simp [localEquation,hr]
  have h₁ : w (finiteUnitsMap v d).val = 1 := by
    change w (algebraMap K F d.val) = 1
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  have h₂ : (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F)) := by
    rw [completionOrder,hD,map_mul,map_pow,WithZero.log_mul ((w).ne_zero_iff.mpr (finiteUnitsMap v d).ne_zero)
       (pow_ne_zero _ ((w).ne_zero_iff.mpr ht)),h₁,WithZero.log_one,WithZero.log_pow,nsmul_eq_mul]
    omega
  have h₃ := kramer_half_obstruction v hv W r hr hr' (kramer_root_small v _ _ r ha hB hr)
    hu h₂ (hD.trans_ne (mul_ne_zero (finiteUnitsMap v d).ne_zero (pow_ne_zero _ ht)))
  have h₄ := kramer_pair_index v hv _ h W r hr hr' t ht hD h₃
  have h₅ : (localEquation v p).Δ = (4*(3*r^2+(p.1:F))*t)^2*(finiteUnitsMap v d).val := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    linear_combination 16*(3*r^2+(p.1:F))^2*hD
  have h₆ : (completionOrder v (localEquation v p).Δ : ZMod 2) = 0 := by
    rw [completionOrder,h₅,map_mul,h₁,mul_one,map_pow,WithZero.log_pow,nsmul_eq_mul,
      Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,show (2:ZMod 2) = 0 by decide,zero_mul,neg_zero]
  change quadraticNormDimension (finiteUnitsMap v d) h (localEquation v p) = 0 at h₄
  rw [h₄,localConductor_tame_primitive hC v p hv hp hF,ite_eq_left hf,ite_eq_left hA,h₆,add_zero]
  decide

end SelmerRank.HigherRecord

