import SelmerRank.QuadraticSumCocycles
import SelmerRank.LocalTwistEquiv
import SelmerRank.FieldRestrictionKummer

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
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
local notation "a" => quadraticClosureEquiv d h
local notation "χ" => quadraticGaloisCharacter d

/-- The negative restriction sends Kummer witnesses to Kummer witnesses:
the quadratic character is trivial on the extension, so the twist
comparison is Galois-equivariant at every completion of that field. -/
theorem quadraticNegativeRestriction_localGood {F : Type} [Field F] [CharZero F]
    [Algebra K F] [Algebra LQ F] [IsScalarTower K LQ F]
    (j : AlgebraicClosure LQ →ₐ[LQ] AlgebraicClosure F) (c : TorsionCocycle V m)
    (hc : LocalKummerCondition V ((j.restrictScalars K).comp (a).toAlgHom) c) :
    LocalKummerCondition (W⁄LQ) j (quadraticNegativeRestrictionCocycle d h p m c) := by
  let i := (j.restrictScalars K).comp (a).toAlgHom
  let N := nestedGeometricEquiv (L:=LQ) (M:=F) W
  let T := localTwistEquiv d p i
  obtain ⟨Q,hQ⟩ := (localKummerCondition_iff_coboundary V i c).mp hc
  apply (localKummerCondition_iff_coboundary (W⁄LQ) j _).mpr
  refine ⟨N (T Q),fun g => ?_⟩
  have hbit : bit χ (restriction i g)=0 := by
    change bit χ (restriction ((j.restrictScalars K).comp (a).toAlgHom) g)=0
    rw [restriction_comp_eq]
    exact quadraticRestriction_mem_ker d h (restriction j g)
  change extensionPointMap (W⁄LQ) j
    (restrictionPointMap W (a).toAlgHom (geometricTwistEquiv d p
      (c.val (restriction (a).toAlgHom (restriction j g))))) =
      extensionGaloisMap (W⁄LQ) g (N (T Q))-N (T Q)
  rw [nestedGeometricEquiv_restriction,← restriction_comp_eq,← localTwistEquiv_extension]
  change N (T (extensionPointMap V i (c.val (restriction i g)))) =
      extensionGaloisMap (W⁄LQ) g (N (T Q))-N (T Q)
  rw [hQ,map_sub,localTwistEquiv_galois]
  change N (bitSign (bit χ (restriction i g)) • extensionGaloisMap W g (T Q)-T Q) = _
  rw [hbit,bitSign_zero,one_smul,map_sub,nestedGeometricEquiv_galois]

end SelmerRank
