import SelmerRank.QuadricRepeatedFactor
import SelmerRank.QuarticRootPermutations
import SelmerRank.CocycleFixedPoint
import SelmerRank.SelmerLevels

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- The actual torsion-level map induced by [2] from E[4] to E[2]. -/
def cocycleTwoOfFour (c : TorsionCocycle W 4) : TorsionCocycle W 2 :=
  ⟨fun σ=>2 • c.val σ,c.locallyConstant.comp (fun P=>2 • P),fun σ=>by
    rw [← mul_nsmul]
    exact c.torsion σ,
    fun σ τ=>by rw [c.cocycle,nsmul_add,map_nsmul]⟩

theorem cocycleTwoOfFour_raise (c : TorsionCocycle W 4) :
    levelRaise (show 2∣4 by decide) (cocycleClass (cocycleTwoOfFour c))=2 • cocycleClass c := by
  rw [← cocycleClass_nsmul]
  apply congrArg cocycleClass
  apply TorsionCocycle.ext
  intro σ
  rw [cocycle_val_nsmul]
  rfl

/-- A rational projective root of the resolvent gives a fixed point
of the doubled covering torsor. The equivariant identification is
exactly the geometric degree-four covering-to-resolvent input. -/
theorem quadricResolvent_root_double_class_zero (c : TorsionCocycle W 4)
    (f : BinaryQuartic K) (h0 : f.a₀=0)
    (e : GeometricTorsion W 2≃(f.map (algebraMap K (AlgebraicClosure K))).projectiveRoots)
    (he : ∀ σ P,(e (cocycleAction (cocycleTwoOfFour c) σ P)).val=
      projectiveLineGaloisMap σ (e P).val) :
    2 • cocycleClass c=0 := by
  let p := projectiveInfinity (AlgebraicClosure K)
  have hp : p∈(f.map (algebraMap K (AlgebraicClosure K))).projectiveRoots := by
    rw [BinaryQuartic.mem_projectiveRoots_infinity]
    simp [BinaryQuartic.map,h0]
  let P := e.symm ⟨p,hp⟩
  have hz : cocycleClass (cocycleTwoOfFour c)=0 := by
    apply cocycleClass_zero_of_fixed _ P
    intro σ
    apply e.injective
    apply Subtype.ext
    rw [he,show e P=⟨p,hp⟩ from e.apply_symm_apply _]
    exact projectiveLineGaloisMap_infinity σ
  rw [← cocycleTwoOfFour_raise c,hz,map_zero]

end SelmerRank
