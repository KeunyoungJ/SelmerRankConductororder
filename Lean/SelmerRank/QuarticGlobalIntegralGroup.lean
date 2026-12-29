import SelmerRank.QuarticCosetProductBound
import SelmerRank.ProjectiveLinearDescent
import SelmerRank.IntegralOrbitFibers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MulOpposite
open scoped Classical NumberField MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localProjectiveRightRel_one_iff (g : Matrix (Fin 2) (Fin 2) (LocalField v)) :
    localProjectiveRightRel v 1 g ↔
      ∃ z : LocalField v, z≠0 ∧ ∃ w, localGL2 v w ∧ g=z•w := by
  simp only [localProjectiveRightRel,Matrix.one_mul]

theorem localProjectiveRightRel_mul {g h : Matrix (Fin 2) (Fin 2) (LocalField v)}
    (hg : localProjectiveRightRel v 1 g) (hh : localProjectiveRightRel v 1 h) :
    localProjectiveRightRel v 1 (g*h) := by
  obtain ⟨z,hz,w,hw,rfl⟩ := (localProjectiveRightRel_one_iff v g).mp hg
  obtain ⟨t,ht,u,hu,rfl⟩ := (localProjectiveRightRel_one_iff v h).mp hh
  apply (localProjectiveRightRel_one_iff v _).mpr
  refine ⟨z*t,mul_ne_zero hz ht,w*u,localGL2_mul v hw hu,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem localProjectiveRightRel_inv (g : GL (Fin 2) (LocalField v))
    (hg : localProjectiveRightRel v 1 g.val) :
    localProjectiveRightRel v 1 (g⁻¹).val := by
  obtain ⟨z,hz,w,hw,he⟩ := localProjectiveRightRel_symm v hg
  apply (localProjectiveRightRel_one_iff v _).mpr
  refine ⟨z,hz,w,hw,?_⟩
  have h := congrArg (fun A=>g.inv*A) he
  rw [Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,g.inv_val,Matrix.one_mul] at h
  exact h

def localProjectiveIntegralSubgroup : Subgroup (GL (Fin 2) (LocalField v)) where
  carrier := {g | localProjectiveRightRel v 1 g.val}
  one_mem' := localProjectiveRightRel_refl v 1
  mul_mem' := fun hg hh=>localProjectiveRightRel_mul v hg hh
  inv_mem' := fun hg=>localProjectiveRightRel_inv v _ hg

theorem localProjectiveRightRel_quotient (g h : GL (Fin 2) (LocalField v))
    (he : localProjectiveRightRel v g.val h.val) :
    g⁻¹*h ∈ localProjectiveIntegralSubgroup v := by
  obtain ⟨z,hz,w,hw,he⟩ := he
  change localProjectiveRightRel v 1 (g.inv*h.val)
  apply (localProjectiveRightRel_one_iff v _).mpr
  refine ⟨z,hz,w,hw,?_⟩
  rw [he,Matrix.mul_smul,← Matrix.mul_assoc,g.inv_val,Matrix.one_mul]

/-- Rational matrices which are projectively integral at every finite
completion, acting on quartics on the right. -/
def globalQuarticIntegralSubgroup (K : Type) [Field K] [NumberField K] :
    Subgroup (GL (Fin 2) K)ᵐᵒᵖ where
  carrier := {g | ∀ v : FinitePrime K,
    GeneralLinearGroup.map (algebraMap K (LocalField v)) g.unop ∈ localProjectiveIntegralSubgroup v}
  one_mem' := fun v=>by rw [unop_one,map_one]; exact (localProjectiveIntegralSubgroup v).one_mem
  mul_mem' := fun hg hh v=>by
    rw [unop_mul,map_mul]
    exact (localProjectiveIntegralSubgroup v).mul_mem (hh v) (hg v)
  inv_mem' := fun hg v=>by
    rw [unop_inv,map_inv]
    exact (localProjectiveIntegralSubgroup v).inv_mem (hg v)

instance quarticRightMulAction : MulAction (GL (Fin 2) K)ᵐᵒᵖ (BinaryQuartic K) where
  smul g f := f.transform g.unop.val
  one_smul f := f.transform_one
  mul_smul g h f := by
    change f.transform (h.unop.val*g.unop.val)=(f.transform h.unop.val).transform g.unop.val
    exact (f.transform_mul _ _).symm

theorem quarticRightMulAction_eq (g : (GL (Fin 2) K)ᵐᵒᵖ) (f : BinaryQuartic K) :
    g • f=f.transform g.unop.val := rfl

theorem BinaryQuartic.map_transform {F L : Type} [Field F] [Field L]
    (f : BinaryQuartic F) (φ : F →+* L) (g : Matrix (Fin 2) (Fin 2) F) :
    (f.transform g).map φ=(f.map φ).transform (g.map φ) := by
  rw [BinaryQuartic.transform,BinaryQuartic.map_scaleCoeffs,BinaryQuartic.map_substitute,map_pow,map_inv₀]
  congr 1
  exact congrArg (fun t : L=>t⁻¹^2) (φ.map_det g)

end SelmerRank
