import SelmerRank.HigherQuadricMarked
import SelmerRank.CubicPointPole

/-! An explicit integral change at a pole of the marked point.
The formulas use doubled Gram entries, including at dyadic places. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup WeilPairAction
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F]

def poleQuadric (B D L s t : F) : Fin 20 → F :=
  ![0,0,0,1,-2,t,-s,0,0,0,-2*B,-D,0,0,-2*s*D,0,-L,2,-t*L,0]

def poleQuadricPencil (s t : F) : Matrix (Fin 2) (Fin 2) F :=
  !![-t/s,-(t*s)⁻¹;0,-s⁻¹]

def poleQuadricChange (s t : F) : Matrix (Fin 4) (Fin 4) F :=
  !![1,0,0,0;0,1,0,0;0,0,1,0;1/t,s/t,-s,s^2/t]

theorem pole_quadric_det (s t : F) (hs : s ≠ 0) (ht : t ≠ 0) :
    (poleQuadricPencil s t).det * (poleQuadricChange s t).det = 1 := by
  rw [det_succ_row _ (0:Fin 4),Fin.sum_univ_four]
  simp [poleQuadricPencil,poleQuadricChange,det_fin_two,det_fin_three,submatrix_apply,Fin.succAbove]
  field_simp

theorem pole_quadric_transform [CharZero F] (A B p q s t : F)
    (hs : s ≠ 0) (ht : t ≠ 0) (hp : p*s=1) (hq : q*t=-p)
    (he : q^2=p^3+A*p+B) :
    let D := A+B*s
    let L := 1+s^2*D
    quadricVectorTransform (markedQuadric A p q) (poleQuadricPencil s t) (poleQuadricChange s t) =
      poleQuadric B D L s t := by
  dsimp only
  have hp' : p = s⁻¹ := by rw [←eq_inv_of_mul_eq_one_left hp]
  have hq' : q = -s⁻¹/t := by rw [←hp',eq_div_iff ht,hq]
  have hA : A = (s-t^2)/(t^2*s^2)-B*s := by
    rw [hp',hq'] at he
    field_simp at he ⊢
    linear_combination -he
  rw [hp',hq',hA]
  apply quadric_form_injective
  funext u i
  rw [quadric_form_transform]
  fin_cases i <;> simp [quadricForm,quadricTensor,quadricCoordinates,markedQuadric,poleQuadric,
    poleQuadricPencil,poleQuadricChange,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_two] <;>
    field_simp <;> ring

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance markedChar : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem marked_quadric_integral (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1)
    (hp : localValuation v p ≤ 1) (he : q^2=p^3+A*p+B) :
    localVectorIntegral v (markedQuadric A p q) := by
  let w := localValuation v
  have hq : w q ≤ 1 := by
    have hh : w q^2 ≤ 1 := by
      rw [←map_pow,he]
      exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
        (by rw [map_pow];exact pow_le_one₀ zero_le hp)
        (by rw [map_mul];exact (mul_le_of_le_one_left zero_le hA).trans hp))) hB)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le (by simpa only [one_pow] using hh)
  have h₂ : localValuation v 2 ≤ 1 := localValuation_nat_le v 2
  have hn : localValuation v (p^2+A) ≤ 1 := (w.map_add _ _).trans
    (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hp) hA)
  intro i
  fin_cases i <;> simp [markedQuadric,Valuation.map_neg,hp,show localValuation v q ≤ 1 from hq,h₂]
  · exact (mul_le_of_le_one_left zero_le h₂).trans hq
  · exact (mul_le_of_le_one_left zero_le h₂).trans hn

theorem pole_quadric_integral (A B s t : LocalField v) (hA : localValuation v A ≤ 1)
    (hB : localValuation v B ≤ 1) (hs : localValuation v s ≤ 1)
    (ht : localValuation v t ≤ 1) :
    localVectorIntegral v (poleQuadric B (A+B*s) (1+s^2*(A+B*s)) s t) := by
  let w := localValuation v
  have hD : w (A+B*s) ≤ 1 := (w.map_add _ _).trans
    (max_le hA (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hB).trans hs))
  have hL : w (1+s^2*(A+B*s)) ≤ 1 := (w.map_add _ _).trans
    (max_le (map_one w).le (by rw [map_mul,map_pow]; exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hs)).trans hD))
  have h₂ : w 2 ≤ 1 := localValuation_nat_le v 2
  intro i
  fin_cases i <;> simp [poleQuadric,Valuation.map_neg,hs,ht,show localValuation v 2 ≤ 1 from h₂]
  · exact (mul_le_of_le_one_left zero_le h₂).trans hB
  · rw [←neg_add,Valuation.map_neg,add_comm]
    exact hD
  · exact (mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le h₂).trans hs)).trans hD
  · rw [←neg_add,Valuation.map_neg,add_comm]
    exact hL
  · exact (mul_le_of_le_one_left zero_le ht).trans hL

theorem marked_quadric_arrival (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (he : q^2=p^3+A*p+B) :
    ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • markedQuadric A p q) := by
  rcases le_or_gt (localValuation v p) 1 with hp|hp
  · exact ⟨1,by rw [one_smul]; exact marked_quadric_integral v A B p q hA hB hp he⟩
  let s := p⁻¹
  let t := -(q/p)⁻¹
  obtain ⟨h₁,h₂,_,h₃⟩ := TernaryCubic.slope_pole_values v A B p q hA hB hp he
  have hp₀ : p ≠ 0 := fun h => by rw [h,map_zero] at hp; exact (not_lt_of_ge zero_le) hp
  have hs : s ≠ 0 := inv_ne_zero hp₀
  have ht : t ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h₁)
  have hq : q*t = -p := by
    dsimp only [t]
    field_simp [show q ≠ 0 from fun h => h₁ (by rw [h,zero_div]),hp₀]
  obtain ⟨u,hu,hv⟩ := (four (LocalField v)).lift (poleQuadricPencil s t) (poleQuadricChange s t)
    (by rw [pow_one]; exact pole_quadric_det s t hs ht)
  refine ⟨(project u)⁻¹,?_⟩
  rw [QuadricAdelicAction.smul_project,show u.val.1.val = _ from hu,show u.val.2.val = _ from hv,
    pole_quadric_transform A B p q s t hs ht (mul_inv_cancel₀ (hp₀)) hq he]
  exact pole_quadric_integral v A B s t hA hB h₃ (by rw [show t = _ from rfl,Valuation.map_neg]; exact h₂)

end SelmerRank.HigherSiegel
