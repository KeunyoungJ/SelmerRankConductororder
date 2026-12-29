import SelmerRank.HigherKramerGeneralResidue
import SelmerRank.HigherKramerTrace
import SelmerRank.EllipticNorm

/-! Trace surjectivity over a quadratic extension of a finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k l : Type} [Field k] [Fintype k] [Field l] [Fintype l] [Algebra k l]
local notation "M" => AlgebraicClosure k
local notation "σ" => FiniteField.frobeniusAlgHom k M
variable (W : WeierstrassCurve k)
theorem general_residue_trace_surjective [FiniteDimensional k l] [IsGalois k l]
    [W.IsElliptic] (ha : W.a₁=0) (hb : W.a₃=0) (h : Module.finrank k l = 2) (h₂ : (2:k) ≠ 0) :
    Function.Surjective (ellipticNorm (L:=l) W) := by
  let j : l →ₐ[k] M := IsAlgClosed.lift
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  have hg : j.comp g.toAlgHom = (σ).comp j := by
    ext x
    change j (x ^ Fintype.card k) = j x ^ Fintype.card k
    rw [map_pow]
  intro P
  obtain ⟨Q,hQ,hQ'⟩ := general_residue_trace_geometric W ha hb h₂ P
  obtain ⟨U,hU⟩ := residue_trace_lift j W h Q hQ'
  refine ⟨U,?_⟩
  apply finiteExtensionPointMap_injective (L:=l) W
  apply Affine.Point.map_injective (W':=W.toAffine) j
  rw [ellipticNorm_map,residue_trace_sum W h,map_add,hU]
  unfold finiteExtensionGaloisMap finiteExtensionPointMap
  rw [Affine.Point.map_map,hg,←Affine.Point.map_map,hU,hQ]
  exact (Affine.Point.map_baseChange (W':=W.toAffine) j P).symm

end SelmerRank.HigherRecord


