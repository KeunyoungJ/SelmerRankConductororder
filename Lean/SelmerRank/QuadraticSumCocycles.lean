import SelmerRank.QuadraticTraceCocycles
import SelmerRank.FieldRestrictionH1

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (p : Pair K) (m : ℕ)

local notation "LQ" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d
local notation "a" => quadraticClosureEquiv d h
local notation "eP" => extensionGeometricEquiv W a
local notation "eT" => geometricTwistEquiv d p

def quadraticNegativePointMap : GeometricPoints V →+ GeometricPoints (W⁄LQ) :=
  ((eP).toAddMonoidHom).comp (eT).toAddMonoidHom

theorem quadraticNegativePointMap_galois (σ : GaloisAut LQ) (P : GeometricPoints V) :
    quadraticNegativePointMap d h p (galoisPointMap V (restriction (a).toAlgHom σ) P) =
      galoisPointMap (W⁄LQ) σ (quadraticNegativePointMap d h p P) := by
  unfold quadraticNegativePointMap
  change eP (eT (galoisPointMap V (restriction (a).toAlgHom σ) P)) =
    galoisPointMap (W⁄LQ) σ (eP (eT P))
  have ht := geometricTwistEquiv_galois d p (restriction (a).toAlgHom σ) P
  have hker := quadraticRestriction_mem_ker d h σ
  change eT (galoisPointMap V (restriction (a).toAlgHom σ) P) =
    signTwist χ (galoisEndAction W) (⟨restriction (a).toAlgHom σ,hker⟩:(χ).ker) (eT P) at ht
  rw [signTwist_on_ker] at ht
  rw [ht,galoisEndAction_apply,extensionGeometricEquiv_galois]

def quadraticNegativeRestrictionCocycle (c : TorsionCocycle V m) :
    TorsionCocycle (W⁄LQ) m where
  val σ := quadraticNegativePointMap d h p (c.val (restriction (a).toAlgHom σ))
  locallyConstant :=
    (c.locallyConstant.comp_continuous (restriction_continuous (a).toAlgHom)).comp _
  torsion σ := by rw [← map_nsmul,c.torsion,map_zero]
  cocycle σ τ := by rw [map_mul,c.cocycle,map_add,quadraticNegativePointMap_galois]

theorem actualQuadraticH1Sum_class (c₁ : TorsionCocycle W m) (c₂ : TorsionCocycle V m) :
    actualQuadraticH1Sum d h p m (cocycleClass c₁,cocycleClass c₂) =
      cocycleClass (fieldRestrictCocycle W (a).toAlgHom m c₁ +
        quadraticNegativeRestrictionCocycle d h p m c₂) := by
  rw [cocycleClass_add]
  have he : (cocycleClass c₁,cocycleClass c₂) = (cocycleClass c₁,0)+(0,cocycleClass c₂) := by simp
  rw [he,map_add]
  congr 1
  unfold actualQuadraticH1Sum quadraticH1Sum
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddMonoidHom.coprod_apply]
  have hfst : ((galoisContinuousH1Equiv W m).prodCongr
      (actualTwistH1Equiv d p m) (cocycleClass c₁,0)).1 = galoisContinuousH1Equiv W m (cocycleClass c₁) := rfl
  have hsnd : ((galoisContinuousH1Equiv W m).prodCongr
      (actualTwistH1Equiv d p m) (cocycleClass c₁,0)).2 = actualTwistH1Equiv d p m 0 := rfl
  rw [hfst,hsnd,map_zero,map_zero,add_zero]
  rfl

end SelmerRank
