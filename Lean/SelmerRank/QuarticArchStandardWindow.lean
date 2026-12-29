import SelmerRank.QuarticArchSmallWindow
import SelmerRank.QuarticArchChartJacobian

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Set
open scoped Classical MatrixGroups Topology

namespace SelmerRank
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def quarticArchWindowStandardCoordinates (x : Fin 3→F) : Fin 3→F :=
  ![(1+x 0)/(1-x 0),x 1/(1-x 0),x 2/(1-x 0)]

def quarticArchStandardWindow (F : Type) [NontriviallyNormedField F] : Set (Fin 3→F) :=
  quarticArchWindowStandardCoordinates '' quarticArchWindowBox F

omit [CharZero F] in
theorem quarticArchWindow_bottomRight_ne_zero (x : Fin 3→F) (hx : x∈quarticArchWindowBox F) :
    1-x 0≠0 := by
  intro h
  have h' := (quarticArchWindowBox_iff x).mp hx 0
  rw [←sub_eq_zero.mp h,norm_one] at h'
  norm_num at h'

omit [CharZero F] in
theorem quarticArchWindowStandard_matrix (x : Fin 3→F) (hx : x∈quarticArchWindowBox F) :
    let y := quarticArchWindowStandardCoordinates x
    quarticProjectiveChartMatrix (y 0) (y 1) (y 2)=
      (1-x 0)⁻¹ • quarticArchWindowMatrix x := by
  have h₀ := quarticArchWindow_bottomRight_ne_zero x hx
  dsimp only
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quarticProjectiveChartMatrix,quarticArchWindowStandardCoordinates,quarticArchWindowMatrix,
      div_eq_mul_inv,mul_comm,mul_inv_cancel₀ h₀]

omit [CharZero F] in
theorem quarticArchStandardWindow_den (x : Fin 3→F) (hx : x∈quarticArchStandardWindow F) :
    x 0-x 1*x 2≠0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have h := congrArg Matrix.det (quarticArchWindowStandard_matrix y hy)
  rw [Matrix.det_smul] at h
  change (quarticProjectiveChartMatrix _ _ _).det=_ at h
  rw [quarticProjectiveChartMatrix,Matrix.det_fin_two_of,mul_one] at h
  exact h.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero
    (quarticArchWindow_bottomRight_ne_zero y hy))) (quarticArchWindowMatrix_det ⟨y,hy⟩))

omit [CharZero F] in
theorem quarticArchStandardWindow_compact [ProperSpace F] : IsCompact (quarticArchStandardWindow F) := by
  apply (isCompact_closedBall (0 : Fin 3→F) (1/4)).image_of_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have hd : ContinuousOn (fun x : Fin 3→F=>1-x 0) (quarticArchWindowBox F) :=
    (continuous_const.sub (continuous_apply 0)).continuousOn
  have hn : ∀ x∈quarticArchWindowBox F,1-x 0≠0 := quarticArchWindow_bottomRight_ne_zero
  fin_cases i
  · exact ((continuous_const.add (continuous_apply 0)).continuousOn.div hd hn)
  · exact ((continuous_apply 1).continuousOn.div hd hn)
  · exact ((continuous_apply 2).continuousOn.div hd hn)

theorem quarticArchWindowStandard_transform (x : Fin 3→F) (hx : x∈quarticArchWindowBox F)
    (f : BinaryQuartic F) :
    let y := quarticArchWindowStandardCoordinates x
    f.transform (quarticProjectiveChartMatrix (y 0) (y 1) (y 2))=
      quarticArchWindowPoint ⟨x,hx⟩ • f := by
  dsimp only
  rw [quarticArchWindowStandard_matrix x hx]
  change f.transform ((1-x 0)⁻¹ • quarticArchWindowMatrix x)=
    f.projectiveTransform (ProjGenLinGroup.mk (quarticArchWindowGL ⟨x,hx⟩))
  rw [BinaryQuartic.projectiveTransform_mk]
  have he : (1-x 0)⁻¹ • quarticArchWindowMatrix x=
      ((1-x 0)⁻¹ • (1:Matrix (Fin 2) (Fin 2) F))*quarticArchWindowMatrix x := by
    rw [Matrix.smul_mul,Matrix.one_mul]
  rw [he,←BinaryQuartic.transform_mul,BinaryQuartic.transform_scalar _
    _ (inv_ne_zero (quarticArchWindow_bottomRight_ne_zero x hx))]
  rfl

theorem quarticArchStandardWindow_action_injOn (h2 : ‖(2:F)‖=2)
    (f : BinaryQuartic F) (hf : f.nonsingular) :
    InjOn (fun x=>f.transform (quarticProjectiveChartMatrix (x 0) (x 1) (x 2)))
      (quarticArchStandardWindow F) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  let a : quarticArchWindowBox F := ⟨x,hx⟩
  let b : quarticArchWindowBox F := ⟨y,hy⟩
  let g := quarticArchWindowPoint a
  let h := quarticArchWindowPoint b
  have hg : g∈quarticArchWindowPlace F := ⟨a,rfl⟩
  have hh : h∈quarticArchWindowPlace F := ⟨b,rfl⟩
  have hxy : g • f=h • f :=
    ((quarticArchWindowStandard_transform x hx f).symm.trans he).trans
      (quarticArchWindowStandard_transform y hy f)
  have hp : g=h := quarticArchWindowPlace_injOn h2 f hf hg hh hxy
  have hab : a=b := quarticArchWindowPoint_injective hp
  exact congrArg (fun z : quarticArchWindowBox F=>quarticArchWindowStandardCoordinates z.val) hab

end SelmerRank
