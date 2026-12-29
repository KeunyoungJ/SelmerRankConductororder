import SelmerRank.CubicNormalizedTwistedLattice
import SelmerRank.CubicWeightContent
import SelmerRank.CubicNormalizedAdelicMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open HomogeneousDiscriminant

abbrev CubicBodyPoint (q : CubicAdelicClass K) :=
  {f : TernaryCubic K // cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f)}

variable (q : CubicAdelicClass K) (x : CubicBodyPoint q)

def cubicBodyVector : AdelicVectors K 10 :=
  (twistedVectorEquiv (cubicNormalizedVectorChange q)).symm
    (twistedDiagonal (cubicNormalizedVectorChange q) (cubicNormalizedTwistedEquiv q x))

theorem cubicBodyVector_model (v : FinitePrime K) :
    cubicLocalVectorModel v (cubicBodyVector q x v) =
      cubicAdelicNormalizedBeta q v • cubicAdelicModel x.val v := by
  apply_fun TernaryCubic.coordinates using fun f g h => by
    rw [←TernaryCubic.ofCoordinates_coordinates f,←TernaryCubic.ofCoordinates_coordinates g,h]
  change _ = ((cubicAdelicNormalizedBeta q • cubicAdelicModel x.val) v).coordinates
  rw [cubicLocalVectorModel,TernaryCubic.coordinates_ofCoordinates,cubicNormalizedBeta_coordinates]
  rfl

theorem cubicBodyVector_delta (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v) :
    ((ternaryCubicDeltaStarData.eval (cubicBodyVector q x v) : LocalIntegers v) : LocalField v) =
      algebraMap K (LocalField v) (ternaryCubicDeltaStarData.eval x.val.coordinates) := by
  let y := cubicBodyVector q x v
  let f := cubicLocalVectorModel v y
  have hf := cubicLocalVectorModel_integral v y
  have he := f.localIntegralDiscriminant_map v hf
  dsimp only [f,y] at he
  rw [cubicLocalVectorModel_integralCoeffs v y hf,cubicBodyVector_model,
    cubicProjective_discriminant v hInv,cubicAdelicModel_disc] at he
  rw [ternaryCubicDeltaStar_eval,ternaryCubicDeltaStar_eval,Subring.coe_mul,he,map_mul]
  change (LocalIntegers v).subtype (-157464) * _ = _
  simp only [map_neg,map_ofNat]

theorem cubicBodyVector_record (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0) :
    (∀ v, ternaryCubicDeltaStarData.eval (cubicBodyVector q x v) ≠ 0) ∧
      {v : FinitePrime K | cubicBodyVector q x v ∈ ternaryCubicDeltaStarData.deepRegion v 2}.Finite := by
  have hn : ternaryCubicDeltaStarData.eval x.val.coordinates ≠ 0 := by
    rw [ternaryCubicDeltaStar_eval]
    exact mul_ne_zero (by norm_num) hd
  have h (v : FinitePrime K) : ternaryCubicDeltaStarData.eval (cubicBodyVector q x v) ≠ 0 := by
    intro hz
    have he := cubicBodyVector_delta q x v (hInv v)
    rw [hz,ZeroMemClass.coe_zero] at he
    exact (map_ne_zero _).mpr hn he.symm
  refine ⟨h,(eventually_cofinite.mp (coeffOrder_cofinite (ternaryCubicDeltaStarData.eval x.val.coordinates))).subset ?_⟩
  intro v hv he
  have hle := ((localResidueIdeal_iff v 2 _).mp hv).resolve_left (h v)
  have hu := localNatOrder_val v _ (h v)
  rw [cubicBodyVector_delta q x v (hInv v),localValuation_algebraMap_exp v hn,he,residueThreshold,
    WithZero.exp_injective.eq_iff] at hu
  omega

theorem cubicBodyVector_point (v : FinitePrime K) :
    (cubicLocalVectorModel v (cubicBodyVector q x v)).HasPoint ↔ (cubicAdelicModel x.val v).HasPoint := by
  rw [cubicBodyVector_model]
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (cubicAdelicNormalizedBeta q v).unop
  rw [← show op (ProjGenLinGroup.mk G) = cubicAdelicNormalizedBeta q v from unop_injective hG,
    cubicProjective_smul_mk]
  exact TernaryCubic.hasPoint_transform_iff _ _ G.det_ne_zero

theorem cubicBodyVector_card (v : FinitePrime K) :
    Nat.card (admissibleCubicCosets v (cubicLocalVectorModel v (cubicBodyVector q x v))) =
      Nat.card (LocalCubicAdmissible v (cubicAdelicModel x.val v)) := by
  rw [cubicBodyVector_model,←localCubicAdmissible_card]
  exact Nat.card_congr (AdmissibleCoset.translateEquiv (localCubicU v) (cubicAdelicNormalizedBeta q v)
    (cubicAdelicModel x.val v) (fun f => f.IsLocalIntegral v))

theorem cubicBodyVector_invariants (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v) :
    let f := cubicLocalVectorModel v (cubicBodyVector q x v)
    ternaryCubicExplicitInvariantPair.evalA f.coordinates =
      algebraMap K (LocalField v) (ternaryCubicExplicitInvariantPair.evalA x.val.coordinates) ∧
    ternaryCubicExplicitInvariantPair.evalB f.coordinates =
      algebraMap K (LocalField v) (ternaryCubicExplicitInvariantPair.evalB x.val.coordinates) := by
  dsimp only
  rw [cubicBodyVector_model]
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (cubicAdelicNormalizedBeta q v).unop
  rw [← show op (ProjGenLinGroup.mk G) = cubicAdelicNormalizedBeta q v from unop_injective hG,
    cubicProjective_smul_mk]
  obtain ⟨ha,hb⟩ := ternaryCubicTransform_invariants v hInv (cubicAdelicModel x.val v) _ G.det_ne_zero
  rw [ha,hb]
  rw [cubicAdelicModel,TernaryCubic.coordinates_ofCoordinates,
    ternaryCubicExplicitInvariantPair.evalA_map,ternaryCubicExplicitInvariantPair.evalB_map]
  exact ⟨rfl,rfl⟩

end SelmerRank
