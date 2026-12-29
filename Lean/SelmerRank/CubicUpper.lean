import SelmerRank.CubicSiegelArch

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {F : Type} [Field F]

def upperGL (r s : Fˣ) (x y z : F) : GL (Fin 3) F where
  val := !![r.val,x,z;0,s.val,y;0,0,1]
  inv := !![(r⁻¹:Fˣ).val,-x*(r⁻¹:Fˣ).val*(s⁻¹:Fˣ).val,
    (x*y*(s⁻¹:Fˣ).val-z)*(r⁻¹:Fˣ).val;0,(s⁻¹:Fˣ).val,-y*(s⁻¹:Fˣ).val;0,0,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
      field_simp <;> ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
      field_simp <;> ring

def upper (r s : Fˣ) (x y z : F) : (PGL(Fin 3,F))ᵐᵒᵖ := op (ProjGenLinGroup.mk (upperGL r s x y z))

theorem upper_inv (r s : Fˣ) (x y z : F) :
    (upper r s x y z)⁻¹ = upper r⁻¹ s⁻¹ (-x*(r⁻¹:Fˣ).val*(s⁻¹:Fˣ).val)
      (-y*(s⁻¹:Fˣ).val) ((x*y*(s⁻¹:Fˣ).val-z)*(r⁻¹:Fˣ).val) := by
  apply unop_injective
  rw [unop_inv,upper,upper,unop_op,unop_op,←map_inv]
  exact congrArg ProjGenLinGroup.mk (Units.ext rfl)

theorem upper_mul (r s : Fˣ) (x y z : F) (a b : Fˣ) (u v w : F) :
    upper r s x y z * upper a b u v w =
      upper (a*r) (b*s) (a.val*x+u*s.val) (b.val*y+v) (a.val*z+u*y+w) := by
  apply unop_injective
  simp only [upper,unop_mul,unop_op,←map_mul]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperGL,Matrix.mul_apply,Fin.sum_univ_three]

theorem upper_unip (x y z : F) : unip x y z = upper 1 1 x y z :=
  congrArg (fun g : GL (Fin 3) F => op (ProjGenLinGroup.mk g)) (Units.ext rfl)

theorem upper_one : (1:(PGL(Fin 3,F))ᵐᵒᵖ) = upper 1 1 0 0 0 := by
  have h : upperGL (1:Fˣ) 1 0 0 0 = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperGL]
  rw [upper,h,map_one,op_one]

theorem upper_split (r s : Fˣ) : splitPGL r s = upper (r*s)⁻¹ s⁻¹ 0 0 0 := by
  apply unop_injective
  rw [splitPGL,upper,unop_op,unop_op]
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨(r*s)⁻¹,?_⟩
  apply Units.ext
  ext i j
  simp only [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    Matrix.mul_diagonal,upperGL,splitGL]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem upper_contract (r s a b : Fˣ) (x y z : F) :
    (splitPGL r s)⁻¹ * upper a b x y z * splitPGL r s =
      upper a b ((r⁻¹:Fˣ).val*x) ((s⁻¹:Fˣ).val*y) (((r*s)⁻¹:Fˣ).val*z) := by
  apply unop_injective
  simp only [upper,splitPGL,unop_mul,unop_inv,unop_op,←map_inv,←map_mul]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  ext i j
  simp only [Units.val_mul,splitGL,upperGL,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem upper_entries (r s : Fˣ) (x y z : F) :
    entry (upper r s x y z).unop 0 0 = r.val ∧ entry (upper r s x y z).unop 1 1 = s.val ∧
    entry (upper r s x y z).unop 0 1 = x ∧ entry (upper r s x y z).unop 1 2 = y ∧
    entry (upper r s x y z).unop 0 2 = z := by
  simp [upper,entry_mk,upperGL]

theorem upper_continuous [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]
    {X : Type} [TopologicalSpace X] (r s : X → Fˣ) (x y z : X → F)
    (hr : Continuous (fun p => (r p).val)) (hs : Continuous (fun p => (s p).val))
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun p => upper (r p) (s p) (x p) (y p) (z p)) := by
  have hu : Continuous (fun p => upperGL (r p) (s p) (x p) (y p) (z p)) := by
    apply Units.continuous_iff.mpr
    constructor <;> apply continuous_pi <;> intro i <;> apply continuous_pi <;> intro j <;>
      fin_cases i <;> fin_cases j <;> simp [upperGL] <;> fun_prop (disch := intro p; exact Units.ne_zero _)
  exact opHomeomorph.continuous.comp (QuotientGroup.continuous_mk.comp hu)

end SelmerRank.CubicSiegel

