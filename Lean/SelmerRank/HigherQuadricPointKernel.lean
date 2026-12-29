import SelmerRank.HigherPencilKernel
import SelmerRank.HigherQuadricMove
import SelmerRank.HigherQuadricPoints

/-! A stabilizer in the kernel of the pencil map sends infinity to a
two-torsion point. The subgroup fixing infinity is trivial. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F] [CharZero F]

theorem kernel_radical (A B : F) (H : GL (Fin 4) F) (c : F)
    (h : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).1 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).1) :
    ∃ y : F, y ≠ 0 ∧ H.val *ᵥ ![0,0,1,0] = y • ![0,0,1,0] := by
  let Q := (quadricCoordinates (SectionKernel.quadricSection A B)).1
  let x := ![(0:F),0,1,0]
  have hx : Q *ᵥ x = 0 := by
    funext i
    fin_cases i <;> simp [Q,x,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have hq : Q *ᵥ (H.val *ᵥ x) = 0 := by
    have he := congrArg (fun m => m *ᵥ x) h
    change (H.val.transpose * Q * H.val) *ᵥ x = (c • Q) *ᵥ x at he
    rw [smul_mulVec,hx,smul_zero,←mulVec_mulVec,←mulVec_mulVec] at he
    have he' := congrArg (fun z => (H⁻¹).val.transpose *ᵥ z) he
    rw [mulVec_mulVec,←transpose_mul,show H.val * (H⁻¹).val = 1 from H.val_inv,
      transpose_one,one_mulVec,mulVec_zero] at he'
    exact he'
  let u := H.val *ᵥ x
  have hq' : Q *ᵥ u = 0 := hq
  have a := congrFun hq' 0
  have b := congrFun hq' 1
  have d := congrFun hq' 3
  simp [Q,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,Fin.sum_univ_four] at a b d
  have hu : u = u 2 • x := by
    funext i
    fin_cases i <;> simp [x,a,b,d]
  refine ⟨u 2,fun e => ?_,hu⟩
  rw [e,zero_smul] at hu
  have he' := congrArg (fun z => (H⁻¹).val *ᵥ z) hu
  rw [show u = _ from rfl,mulVec_mulVec,show (H⁻¹).val * H.val = 1 from H.inv_val,
    one_mulVec,mulVec_zero] at he'
  exact one_ne_zero (congrFun he' 2)

theorem kernel_infinity_y (A B : F) (H : GL (Fin 4) F) (c : F)
    (h₁ : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).1 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).1)
    (h₂ : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).2 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).2) :
    H.val 2 3 = 0 := by
  obtain ⟨y,hy,he⟩ := kernel_radical A B H c h₁
  let Q := (quadricCoordinates (SectionKernel.quadricSection A B)).2
  have h := congrArg (fun M => M *ᵥ ![0,0,1,0]) h₂
  change (H.val.transpose * Q * H.val) *ᵥ _ = (c • Q) *ᵥ _ at h
  rw [←mulVec_mulVec,←mulVec_mulVec,he,mulVec_smul,mulVec_smul,smul_mulVec] at h
  have h' := congrFun h 3
  simp [Q,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hy] at h'
  exact h'


theorem kernel_infinity_rows (A B : F) (H : GL (Fin 4) F) (c y : F) (hy : y ≠ 0)
    (h₁ : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).1 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).1)
    (h₂ : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).2 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).2)
    (h : H.val *ᵥ ![0,0,0,1] = y • ![0,0,0,1]) :
    (∀ i, H.val 0 i = y • (1 : Matrix (Fin 4) (Fin 4) F) 0 i) ∧
    (∀ i, H.val 1 i = y • (1 : Matrix (Fin 4) (Fin 4) F) 1 i) ∧ c = y^2 := by
  let Q := (quadricCoordinates (SectionKernel.quadricSection A B)).1
  let P := (quadricCoordinates (SectionKernel.quadricSection A B)).2
  have he (X : Matrix (Fin 4) (Fin 4) F) (hx : H.val.transpose * X * H.val = c • X) :
      y • (H.val.transpose *ᵥ (X *ᵥ ![0,0,0,1])) = c • (X *ᵥ ![0,0,0,1]) := by
    have hh := congrArg (fun M => M *ᵥ ![0,0,0,1]) hx
    rw [←mulVec_mulVec,←mulVec_mulVec,h,mulVec_smul,mulVec_smul,smul_mulVec] at hh
    exact hh
  have hr (i) : y * H.val 0 i = c * (1 : Matrix (Fin 4) (Fin 4) F) 0 i := by
    have hi := congrFun (he Q h₁) i
    fin_cases i <;> simpa [Q,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,one_apply] using hi
  have hs (i) : y * H.val 1 i = c * (1 : Matrix (Fin 4) (Fin 4) F) 1 i := by
    have hi := congrFun (he P h₂) i
    fin_cases i <;> simpa [P,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,one_apply] using hi
  have hh := congrFun (congrFun h₁ 1) 1
  have h0 : H.val 0 1 = 0 := by
    apply mul_left_cancel₀ hy
    simpa using hr 1
  simp [Matrix.mul_apply,Fin.sum_univ_four,quadricCoordinates,SectionKernel.quadricSection,h0] at hh
  have h11 : y * H.val 1 1 = c := by simpa using hs 1
  have hc : c = y^2 := by
    have hc' : c ≠ 0 := by
      intro e
      have hr' : ∀ i, H.val 0 i = 0 := fun i => mul_left_cancel₀ hy (by rw [hr,e,zero_mul,mul_zero])
      exact H.det_ne_zero (det_eq_zero_of_row_eq_zero 0 hr')
    have he : (H.val 1 1)^2 = c := by linear_combination hh/2
    apply mul_right_cancel₀ hc'
    rw [←he] at h11
    have h' := mul_right_cancel₀ (show H.val 1 1 ≠ 0 from fun h => hc' (by rw [←he,h]; simp))
      (show y * H.val 1 1 = H.val 1 1 * H.val 1 1 by rw [h11,sq])
    rw [h',he]
  refine ⟨fun i => ?_,fun i => ?_,hc⟩
  · apply mul_left_cancel₀ hy
    rw [hr,hc,sq,smul_eq_mul,mul_assoc]
  · apply mul_left_cancel₀ hy
    rw [hs,hc,sq,smul_eq_mul,mul_assoc]


theorem kernel_infinity_scalar (A B : F) (H : GL (Fin 4) F) (c y : F) (hy : y ≠ 0)
    (hd : H.val.det = c^2)
    (h₁ : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).1 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).1)
    (h₂ : H.val.transpose * (quadricCoordinates (SectionKernel.quadricSection A B)).2 * H.val =
      c • (quadricCoordinates (SectionKernel.quadricSection A B)).2)
    (h : H.val *ᵥ ![0,0,0,1] = y • ![0,0,0,1]) :
    H.val = y • (1 : Matrix (Fin 4) (Fin 4) F) := by
  obtain ⟨h0,h1,hc⟩ := kernel_infinity_rows A B H c y hy h₁ h₂ h
  obtain ⟨z,hz,he⟩ := kernel_radical A B H c h₁
  have h2 (i : Fin 4) : H.val 2 i = z • (1 : Matrix (Fin 4) (Fin 4) F) 2 i := by
    let P := (quadricCoordinates (SectionKernel.quadricSection A B)).2
    have hh := congrArg (fun M => M *ᵥ ![0,0,1,0]) h₂
    change (H.val.transpose * P * H.val) *ᵥ _ = (c • P) *ᵥ _ at hh
    rw [←mulVec_mulVec,←mulVec_mulVec,he,mulVec_smul,mulVec_smul,smul_mulVec] at hh
    have h' := congrFun hh i
    have h'' := congrFun hh 2
    have h22 : H.val 2 2 = z := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four] using congrFun he 2
    simp [P,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,h22] at h''
    have hc' : c = z^2 := by linear_combination -h''/2
    apply mul_left_cancel₀ hz
    fin_cases i <;> simp [P,quadricCoordinates,SectionKernel.quadricSection,Matrix.mulVec,dotProduct,
      Fin.sum_univ_four,h22,one_apply,hc'] at h' ⊢ <;> exact h'
  have h3 (i : Fin 4) : H.val 3 i = y • (1 : Matrix (Fin 4) (Fin 4) F) 3 i := by
    have he' := congrFun (congrFun h₁ 0) i
    fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_four,quadricCoordinates,SectionKernel.quadricSection,
      h0,h1,hc,one_apply] at he' ⊢
    · rw [mul_comm (H.val 3 0)] at he'
      have h : y * H.val 3 0 = 0 := by linear_combination he'/2
      exact (mul_eq_zero.mp h).resolve_left hy
    · exact he'.resolve_left hy
    · exact he'.resolve_left hy
    · exact mul_left_cancel₀ hy (he'.trans (sq y))
  have he' : H.val = diagonal ![y,y,z,y] := by
    ext i j
    fin_cases i <;> simp [h0,h1,h2,h3,one_apply,diagonal_apply]
  have hz' : z = y := by
    rw [he',det_diagonal,Fin.prod_univ_four,hc] at hd
    change y * y * z * y = (y^2)^2 at hd
    apply mul_left_cancel₀ (pow_ne_zero 3 hy)
    linear_combination hd
  rw [he',hz']
  ext i j
  fin_cases i <;> simp [diagonal_apply,one_apply]

end SelmerRank.HigherSiegel
