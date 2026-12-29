import SelmerRank.CubicGrid
import SelmerRank.QuarticArchParabolic
import SelmerRank.QuarticMixedSection
import SelmerRank.ArchCoordinates

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {F : Type} [Field F]

def unipGL (x y z : F) : GL (Fin 3) F where
  val := !![1,x,z;0,1,y;0,0,1]
  inv := !![1,-x,x*y-z;0,1,-y;0,0,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three]
    ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three]
    ring

def splitGL (r s : Fˣ) : GL (Fin 3) F where
  val := diagonal ![1,r.val,r.val*s.val]
  inv := diagonal ![1,(r⁻¹:Fˣ).val,(r⁻¹:Fˣ).val*(s⁻¹:Fˣ).val]
  val_inv := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
    field_simp
  inv_val := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
    field_simp

def unip (x y z : F) : (PGL(Fin 3,F))ᵐᵒᵖ := op (ProjGenLinGroup.mk (unipGL x y z))

def splitPGL (r s : Fˣ) : (PGL(Fin 3,F))ᵐᵒᵖ := op (ProjGenLinGroup.mk (splitGL r s))

theorem unip_sub (x y z x' y' z' : F) :
    (unip x y z)⁻¹ * unip x' y' z' = unip (x'-x) (y'-y) (z'-z-(x'-x)*y) := by
  apply unop_injective
  simp only [unip,unop_mul,unop_inv,unop_op,←map_inv,←map_mul]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipGL,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem unip_contract (r s : Fˣ) (x y z : F) :
    (splitPGL r s)⁻¹ * unip x y z * splitPGL r s =
      unip ((r⁻¹:Fˣ).val*x) ((s⁻¹:Fˣ).val*y) (((r*s)⁻¹:Fˣ).val*z) := by
  apply unop_injective
  simp only [unip,splitPGL,unop_mul,unop_inv,unop_op,←map_inv,←map_mul]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  ext i j
  simp only [Units.val_mul,splitGL,unipGL,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem unip_continuous [TopologicalSpace F] [IsTopologicalRing F]
    {X : Type} [TopologicalSpace X] (x y z : X → F)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun p => unip (x p) (y p) (z p)) := by
  have hu : Continuous (fun p => unipGL (x p) (y p) (z p)) := by
    apply Units.continuous_iff.mpr
    constructor <;> apply continuous_pi <;> intro i <;> apply continuous_pi <;> intro j <;>
      fin_cases i <;> fin_cases j <;> simp [unipGL] <;> fun_prop
  exact opHomeomorph.continuous.comp (QuotientGroup.continuous_mk.comp hu)

def entry (g : PGL(Fin 3,F)) (i j : Fin 3) : F :=
  let A := (ProjGenLinGroup.mk_surjective g).choose
  A.val i j * (A⁻¹).val 2 2

theorem entry_mk (A : GL (Fin 3) F) (i j : Fin 3) :
    entry (ProjGenLinGroup.mk A) i j = A.val i j * (A⁻¹).val 2 2 := by
  let B := (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk A)).choose
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp
    (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk A)).choose_spec
  change B.val i j * (B⁻¹).val 2 2 = _
  rw [←hu,_root_.mul_inv_rev,←map_inv]
  simp only [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [mul_mul_mul_comm,←mul_assoc,mul_assoc _ ((u⁻¹:Fˣ):F) (u:F),Units.inv_mul,mul_one]

theorem entry_continuous [TopologicalSpace F] [IsTopologicalRing F] (i j : Fin 3) :
    Continuous (fun g : PGL(Fin 3,F) => entry g i j) := by
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  change Continuous (fun A : GL (Fin 3) F => entry (ProjGenLinGroup.mk A) i j)
  simp_rw [entry_mk]
  have h (k l : Fin 3) : Continuous (fun g : GL (Fin 3) F => g.val k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp
      (show Continuous (fun A : GL (Fin 3) F => (A.val : Fin 3 → Fin 3 → F)) from Units.continuous_val))
  exact (h i j).mul ((h 2 2).comp continuous_inv)

theorem entry_unip (x y z : F) :
    entry (unip x y z).unop 0 1 = x ∧ entry (unip x y z).unop 1 2 = y ∧
    entry (unip x y z).unop 0 2 = z := by
  simp [unip,entry_mk,unipGL]

end SelmerRank.CubicSiegel


