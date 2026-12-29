import SelmerRank.HigherWeilNormalized
import SelmerRank.PfaffianPairWeights

/-! Passing from the geometric full linear group orbit to the
determinant-one orbit by rescaling the short section. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherWeilNormalized WeilPairAction PfaffianWeilGroup

def BhargavaHoPfaffianOrbit : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (x : Fin 50 → F),
    pfaffianDiscriminant x ≠ 0 →
      ∃ (A B : F) (g h : Mat 5 F), g.det*h.det^2 ≠ 0 ∧
        pfaffianVectorTransform x g h = SectionKernel.pfaffianSection A B

variable {F : Type} [Field F] [CharZero F]

def sectionSpanFive (t : F) : Mat 5 F :=
  diagonal ![t⁻¹,(t^3)⁻¹,(t^4)⁻¹,(t^5)⁻¹,(t^6)⁻¹]

def sectionQuadFive (t : F) : Mat 5 F :=
  diagonal ![t^4,t^3,t^2,t,1]

omit [CharZero F] in
theorem section_character_five (t : F) (ht : t ≠ 0) :
    (sectionSpanFive t).det * (sectionQuadFive t).det ^ 2 = t := by
  simp only [sectionSpanFive,sectionQuadFive,det_diagonal,Fin.prod_univ_succ]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
  field_simp
  ring

omit [CharZero F] in
theorem section_transform_five (t : F) (ht : t ≠ 0) (A B : F) :
    pfaffianVectorTransform (SectionKernel.pfaffianSection A B) (sectionSpanFive t)
      (sectionQuadFive t) = SectionKernel.pfaffianSection (t^4*A) (t^6*B) := by
  funext i
  unfold sectionSpanFive sectionQuadFive
  rw [pfaffianVectorTransform_diagonal]
  fin_cases i <;> norm_num [pfaffianTorusIndex,pfaffianIndexPair,SectionKernel.pfaffianSection] <;>
    field_simp <;> simp

theorem pfaffian_geometric [IsAlgClosed F] (hB : BhargavaHoPfaffianOrbit)
    (x : Fin 50 → F) (hx : pfaffianDiscriminant x ≠ 0) :
    ∃ (g : GroupFive F) (z : Fin 2 → F), (five F).act g (sectionFive z) = x := by
  obtain ⟨A,B,g,h,hg,he⟩ := hB F x hx
  let t := (g.det*h.det^2)⁻¹
  have ht : t ≠ 0 := inv_ne_zero hg
  have hd : (g*sectionSpanFive t).det * (h*sectionQuadFive t).det ^ 2 = 1 := by
    rw [det_mul,det_mul,mul_pow,mul_mul_mul_comm,section_character_five t ht]
    exact mul_inv_cancel₀ hg
  obtain ⟨a,ha,hb⟩ := (five F).lift _ _ hd
  refine ⟨(five F).project a,![t^4*A,t^6*B],?_⟩
  have hu := (five F).act_project a x
  rw [ha,hb] at hu
  change _ = pfaffianVectorTransform x _ _ at hu
  rw [←pfaffianVectorTransform_mul,he,section_transform_five t ht] at hu
  have he₀ : (five F).act ((five F).project a)⁻¹ x = sectionFive ![t^4*A,t^6*B] := hu
  rw [←he₀,←Chart.act_mul,mul_inv_cancel,Chart.act_one]

end SelmerRank.HigherSiegel
