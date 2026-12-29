import SelmerRank.HigherGoodNorm
import SelmerRank.HigherKramerCard
import SelmerRank.HigherKramerGeneralHalving
import SelmerRank.HigherKramerGeneralLift

/-! The ramified norm index at an odd good place equals the
size of the two-torsion on the residue curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local instance kramerGeneralRamifiedChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_general_ramified_card (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (U : WeierstrassCurve A) [U.IsElliptic] (h₁ : U.a₁=0) (h₃ : U.a₃=0) (h₂ : (2:LocalResidue v) ≠ 0) :
    Nat.card (quadraticNormQuotient (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd)
      (U.map (A).subtype)) =
      Nat.card {P : (U.map (IsLocalRing.residue A)).toAffine.Point // P+P = 0} := by
  let r : (U.map (A).subtype).toAffine.Point →+ (U.map (IsLocalRing.residue A)).toAffine.Point :=
    { toFun := pointReduction (LocalIntegers v) U, map_zero' := rfl, map_add' := reduction_add _ _ }
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=OddQuadraticField v d hodd) (LocalIntegers v)
  let f := oddIntegralMap v d hodd B hB
  let g := oddResidueMap v d hodd B hB
  let s := extendedReduction (LocalIntegers v) B f g U (fun _ => rfl) (fun _ => rfl)
    (odd_residue_surjective v d hodd B hB)
  have he (Q : (U.map (A).subtype).toAffine.Point) : s (finiteExtensionPointMap _ Q) = r Q :=
    extended_reduction_base _ _ f g U _ _ _ hB Q
  have ha (σ : OddQuadraticField v d hodd ≃ₐ[LocalField v] OddQuadraticField v d hodd) Q :
      s (finiteExtensionGaloisMap _ σ Q) = s Q :=
    extended_reduction_aut _ _ f g U _ _ _ σ (odd_conjugate_integral v d hodd B hB σ)
      (odd_conjugate_residue v d hodd B hB σ) Q
  let W := U.map (A).subtype
  let V := U.map (IsLocalRing.residue A)
  let N := ellipticNorm (L := OddQuadraticField v d hodd) W
  let i := finiteExtensionPointMap (L := OddQuadraticField v d hodd) W
  have hi (P : W.toAffine.Point) : N (i P) = 2 • P := by
    rw [show N (i P) = ellipticNorm W (finiteExtensionPointMap W P) from rfl,ellipticNorm_of_base,oddQuadraticField_finrank]
  let := finitePoints_of_finite V
  have hs : Function.Surjective s := by
    intro z
    obtain ⟨Q,hQ⟩ := kramer_general_reduction_surjective v U h₁ h₃ z
    exact ⟨finiteExtensionPointMap _ Q,(he Q).trans hQ⟩
  have hdiv (P : W.toAffine.Point) (hp : P ∈ r.ker) : ∃ Q ∈ r.ker, 2 • Q = P :=
    kramer_general_halving v U h₁ h₃ h₂ P hp
  exact (Nat.card_congr (normReductionEquiv N r (kramer_general_reduction_surjective v U h₁ h₃)
    (normReduction_image_eq N r s hs (good_norm_compatible _ r s
      (oddQuadraticField_finrank v d hodd) he ha))
    (normReduction_kernel_le N i r hi hdiv)).toEquiv).trans divisionQuotient_two_card

end SelmerRank.HigherRecord
