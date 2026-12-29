import SelmerRank.HigherGoodNorm
import SelmerRank.HigherKramerOddHalving

/-! At an odd good place the ramified norm image lies in the doubling
subgroup by reducing and lifting a half in the formal kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

theorem kramer_odd_good_double (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : A × A) (h₂ : (2:LocalResidue v) ≠ 0) (hgood : localValuation v (localEquation v p).Δ = 1)
    (P : ((localEquation v p)⁄(OddQuadraticField v d hodd)).toAffine.Point) :
    ∃ C, ellipticNorm (localEquation v p) P = 2 • C := by
  let U : WeierstrassCurve (LocalIntegers v) := ⟨0,0,0,p.1,p.2⟩
  let : U.IsElliptic := good_short_model v p hgood
  let : U.IsShortNF := ⟨rfl,rfl,rfl⟩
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
  obtain ⟨A₀,ha'⟩ := good_reduction_surjective v U (s P)
  obtain ⟨C,_,hc⟩ := kramer_odd_halving v U h₂ (ellipticNorm (localEquation v p) P - 2 • A₀) (by
    have hz : r (ellipticNorm (U.map (A).subtype) P - 2 • A₀) = 0 := by
      rw [map_sub,map_nsmul,sub_eq_zero]
      exact (good_norm_compatible _ r s (oddQuadraticField_finrank v d hodd) he ha P).trans
        (congrArg (fun z => 2 • z) ha'.symm)
    exact hz)
  refine ⟨C+A₀,?_⟩
  have hsum := congrArg (fun x : (U.map (A).subtype).toAffine.Point => x + 2 • A₀) hc
  exact ((smul_add (2:ℕ) C A₀).trans (hsum.trans (sub_add_cancel _ _))).symm

end SelmerRank.HigherRecord

