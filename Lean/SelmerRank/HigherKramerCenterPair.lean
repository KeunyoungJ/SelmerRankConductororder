import SelmerRank.HigherKramerOddPair
import SelmerRank.HigherKramerOddCenter
import SelmerRank.HigherKramerCenterDimension

/-! The only remaining tame unramified norm parity case with a root is multiplicative. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def TameMultiplicativeResidual (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      ordPrime K v a = 0 → 5 ≤ residueCharacteristic v →
      localConductorExponent v hC (localEquation v p) ≠ 0 →
      ∀ r : LocalField v, r^3+(p.1:LocalField v)*r+(p.2:LocalField v) = 0 →
      localValuation v (p.1:LocalField v) = 1 →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
          (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_center_pair (hC : LocalConductorInput K) (H : TameMultiplicativeResidual hC) :
    TamePairResidual hC := by
  intro v p a
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv hc r hr hs
  by_cases hA : localValuation v (p.1:F) = 1
  · exact H v p a h hd hp he hv hc r hr hA
  obtain ⟨hD,h₁⟩ := hs.resolve_left hA
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  have hv' := kramer_tame_six v hv
  have hf : localForm v p ≠ 0 := by
    intro he'
    rw [localEquation_disc,localDiscriminant,he',mul_zero] at hd
    exact hd rfl
  have hF : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hz
    rw [localConductor_tame_primitive hC v p hv' hp hf,ite_eq_right hz] at hc
    exact hc rfl
  have ha₀ := lt_of_le_of_ne p.1.property hA
  have hb := kramer_additive_small v p hv' hF ha₀
  have hr₀ := kramer_root_small v _ _ r ha₀ hb hr
  have hur := kramer_odd_center v hv' p hp r hr hr₀ hD h₁
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have h₂ := kramer_center_dimension v hv' a he h W r hr hur hD
  change quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) = 1 at h₂
  have ha : p.1 ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    exact (Valuation.mem_maximalIdeal_iff (v:=localValuation v)).mpr (lt_of_le_of_ne p.1.property hA)
  let c := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have h₃ : (localEquation v p).Δ = (4*c)^2*D := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold c D
    ring
  have hz := mul_ne_zero_iff.mp (h₃.symm ▸ hd)
  have h₄ : (completionOrder v (localEquation v p).Δ : ZMod 2) = 1 := by
    have hD' : (completionOrder v D : ZMod 2) = 1 := by
      have hz' : (completionOrder v D : ZMod 2) ≠ 0 :=
        fun he' => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he')
      exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hz'
    rw [completionOrder,h₃,map_mul,WithZero.log_mul ((localValuation v).ne_zero_iff.mpr hz.1)
      ((localValuation v).ne_zero_iff.mpr hz.2),map_pow,WithZero.log_pow,nsmul_eq_mul,
      neg_add,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,
      show (2:ZMod 2) = 0 by decide,zero_mul,neg_zero,zero_add]
    exact hD'
  rw [h₂,localConductor_tame_primitive hC v p hv' hp hf,ite_eq_left hF,ite_eq_left ha,h₄]
  decide

end SelmerRank.HigherRecord


