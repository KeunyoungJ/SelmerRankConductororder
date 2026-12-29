import SelmerRank.CoordinateChange
import SelmerRank.EllipticNorm
import SelmerRank.HigherKramerLocal

/-! The norm quotient is unchanged by a change of the original
Weierstrass equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord

variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F)

theorem kramer_norm_change (Q : ((C • W)⁄L).toAffine.Point) :
    Affine.Point.equivVariableChange W C (ellipticNorm (C • W) Q) =
      ellipticNorm W (pointChangeOver W C L Q) := by
  apply finiteExtensionPointMap_injective (L:=L) W
  rw [ellipticNorm_map]
  have he := pointChangeOver_baseChange W C (L:=L) (ellipticNorm (C • W) Q)
  change pointChangeOver W C L (finiteExtensionPointMap _ _) = finiteExtensionPointMap _ _ at he
  rw [←he,ellipticNorm_map,finiteExtensionTrace,finiteExtensionTrace,
    AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply,map_sum]
  exact Finset.sum_congr rfl fun σ _ => pointChangeOver_map W C σ.toAlgHom Q

theorem kramer_norm_surjective_change (h : Function.Surjective (ellipticNorm (L:=L) (C • W))) :
    Function.Surjective (ellipticNorm (L:=L) W) := by
  intro P
  let e := Affine.Point.equivVariableChange W C
  obtain ⟨Q,hQ⟩ := h (e.symm P)
  refine ⟨pointChangeOver W C L Q,?_⟩
  rw [←kramer_norm_change W C Q,hQ]
  exact e.apply_symm_apply _

end SelmerRank.HigherRecord

