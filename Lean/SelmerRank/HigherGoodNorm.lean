import SelmerRank.HigherRamifiedPointMap
import SelmerRank.HigherGoodReduction

/-! Specialization of the norm over the odd quadratic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem good_norm_compatible {F L T : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] [AddCommGroup T]
    (W : WeierstrassCurve F) (r : W.toAffine.Point →+ T) (s : (W⁄L).toAffine.Point →+ T)
    (h : Module.finrank F L = 2)
    (he : ∀ Q, s (finiteExtensionPointMap W Q) = r Q)
    (ha : ∀ σ Q, s (finiteExtensionGaloisMap W σ Q) = s Q) (Q : (W⁄L).toAffine.Point) :
    r (ellipticNorm W Q) = 2 • s Q := by
  rw [←he,ellipticNorm_map,finiteExtensionTrace,AddMonoidHom.finsetSum_apply,map_sum]
  simp_rw [ha]
  rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,h]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

theorem good_short_model (p : A × A) (h : localValuation v (localEquation v p).Δ = 1) :
    (⟨0,0,0,p.1,p.2⟩ : WeierstrassCurve A).IsElliptic := by
  let W : WeierstrassCurve A := ⟨0,0,0,p.1,p.2⟩
  apply (isElliptic_iff W).mpr
  apply (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).mpr
  rw [show (W.Δ:LocalField v) = (localEquation v p).Δ by rw [localEquation,map_Δ]; rfl]
  exact h

theorem good_ramified_direct (K : Type) [Field K] [NumberField K] :
    GoodRamifiedReductionInput K := by
  intro v d hodd p hv hgood
  let U : WeierstrassCurve (LocalIntegers v) := ⟨0,0,0,p.1,p.2⟩
  let : U.IsElliptic := good_short_model v p hgood
  let : U.IsShortNF := ⟨rfl,rfl,rfl⟩
  let r : (localEquation v p).toAffine.Point →+ (residueShortCurve v p).toAffine.Point :=
    { toFun := pointReduction (LocalIntegers v) U, map_zero' := rfl, map_add' := reduction_add _ _ }
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=OddQuadraticField v d hodd) (LocalIntegers v)
  let f := oddIntegralMap v d hodd B hB
  let g := oddResidueMap v d hodd B hB
  let s := extendedReduction (LocalIntegers v) B f g U (fun _ => rfl) (fun _ => rfl)
    (odd_residue_surjective v d hodd B hB)
  have he (Q : (localEquation v p).toAffine.Point) : s (finiteExtensionPointMap _ Q) = r Q :=
    extended_reduction_base _ _ f g U _ _ _ hB Q
  have ha (σ : OddQuadraticField v d hodd ≃ₐ[LocalField v] OddQuadraticField v d hodd) Q :
      s (finiteExtensionGaloisMap _ σ Q) = s Q :=
    extended_reduction_aut _ _ f g U _ _ _ σ (odd_conjugate_integral v d hodd B hB σ)
      (odd_conjugate_residue v d hodd B hB σ) Q
  refine ⟨r,s,good_reduction_surjective v U,?_,good_norm_compatible _ r s
    (oddQuadraticField_finrank v d hodd) he ha,fun Q hQ => good_reduction_halving v U hv Q hQ⟩
  intro z
  obtain ⟨Q,hQ⟩ := good_reduction_surjective v U z
  exact ⟨finiteExtensionPointMap _ Q,(he Q).trans hQ⟩

end SelmerRank.HigherRecord
