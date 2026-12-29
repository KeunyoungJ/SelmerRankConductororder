import SelmerRank.HigherPfaffianMarked
import SelmerRank.CubicPointPole

/-! An integral quintic model at a pole of the marked point.
The two determinants give a proper transformation in all residue characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup WeilPairAction
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F]

def polePfaffian (B D L s t : F) : Fin 50 → F :=
  ![0,0,0,0,B,0,0,0,0,-1,
    0,0,1,-t,D,s*D,0,0,1,0,
    0,0,0,0,0,0,-1,-1,0,0,
    -1,0,0,0,0,0,0,0,0,0,
    0,-1,0,0,0,L,-t*L,0,0,0]

def poleFiveSpan (s u : F) : Matrix (Fin 5) (Fin 5) F :=
  !![1,0,0,0,0;0,1,0,0,0;0,0,1,0,s*u;0,0,0,-s*u,s*u^2;u,s*u,-s,0,0]

def poleFiveQuad (p s t u : F) : Matrix (Fin 5) (Fin 5) F :=
  !![t,u,0,0,0;0,1,0,0,0;0,u,1,0,0;t*p,0,0,1,0;0,u^2,u,s*u,-s]

theorem pole_five_det (p s t u : F) (hs : s ≠ 0) (ht : t*u=1) :
    ((-s)⁻¹ • poleFiveSpan s u).det * (poleFiveQuad p s t u).det^2 = 1 := by
  rw [det_smul,Fintype.card_fin]
  simp [poleFiveSpan,poleFiveQuad,det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove]
  field_simp
  linear_combination (t*u+1)*ht

theorem pole_five_form (B D L s t : F) (x : Fin 5 → F) :
    pfaffianForm (polePfaffian B D L s t) x =
      -markedSkew (x 3) (x 4) (-x 1) (t*x 1) (-D*x 1-B*x 0)
        (-s*D*x 1-L*x 4) (x 2+t*L*x 4) (x 2) (-x 1) (x 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,polePfaffian,markedSkew,Matrix.sum_apply,Fin.sum_univ_five] <;> ring

theorem pole_five_transform [CharZero F] (A B p q s t u : F)
    (hs : s ≠ 0) (ht : t*u=1) (hp : p*s=1) (hq : q= -p*u)
    (he : q^2=p^3+A*p+B) :
    pfaffianVectorTransform (markedPfaffian A p q) ((-s)⁻¹ • poleFiveSpan s u) (poleFiveQuad p s t u) =
      polePfaffian B (A+B*s) (s*u^2) s t := by
  have hp' : p = s⁻¹ := eq_inv_of_mul_eq_one_left hp
  have hu : u ≠ 0 := right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  have ht' : t = u⁻¹ := eq_inv_of_mul_eq_one_left ht
  have hA : A = s⁻¹*(u^2-s⁻¹)-B*s := by
    rw [hq,hp'] at he
    field_simp at he ⊢
    linear_combination -he
  rw [hq,hp',ht',hA]
  apply pfaffian_form_injective
  funext x
  rw [pfaffian_form_transform,Matrix.smul_mulVec,pfaffian_form_smul,marked_pfaffian_form,pole_five_form]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [poleFiveSpan,poleFiveQuad,markedSkew,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;>
    field_simp <;> ring

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance markedCharFive : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem marked_five_integral (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1)
    (hp : localValuation v p ≤ 1) (he : q^2=p^3+A*p+B) :
    localVectorIntegral v (markedPfaffian A p q) := by
  let w := localValuation v
  have hq : w q ≤ 1 := by
    have hh : w q^2 ≤ 1 := by
      rw [←map_pow,he]
      exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
        (by rw [map_pow];exact pow_le_one₀ zero_le hp)
        (by rw [map_mul];exact (mul_le_of_le_one_left zero_le hA).trans hp))) hB)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le (by simpa only [one_pow] using hh)
  have hn : localValuation v (p^2+A) ≤ 1 := (w.map_add _ _).trans
    (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hp) hA)
  intro i
  fin_cases i <;> simp [markedPfaffian,Valuation.map_neg,hp,show localValuation v q ≤ 1 from hq,hn]

theorem pole_five_integral (A B s t L : LocalField v) (hA : localValuation v A ≤ 1)
    (hB : localValuation v B ≤ 1) (hs : localValuation v s ≤ 1)
    (ht : localValuation v t ≤ 1) (hL : localValuation v L ≤ 1) :
    localVectorIntegral v (polePfaffian B (A+B*s) L s t) := by
  let w := localValuation v
  have hD : w (A+B*s) ≤ 1 := (w.map_add _ _).trans
    (max_le hA (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hB).trans hs))
  intro i
  fin_cases i <;> simp [polePfaffian,Valuation.map_neg,hB,ht,hL,show localValuation v (A+B*s) ≤ 1 from hD]
  · exact (mul_le_of_le_one_left zero_le hs).trans hD
  · exact (mul_le_of_le_one_left zero_le ht).trans hL

theorem marked_five_arrival (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (he : q^2=p^3+A*p+B) :
    ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • markedPfaffian A p q) := by
  rcases le_or_gt (localValuation v p) 1 with hp|hp
  · exact ⟨1,by rw [one_smul]; exact marked_five_integral v A B p q hA hB hp he⟩
  let s := p⁻¹
  let u := -(q/p)
  let t := u⁻¹
  obtain ⟨h₁,h₂,h₃,h₄⟩ := TernaryCubic.slope_pole_values v A B p q hA hB hp he
  have hp₀ : p ≠ 0 := fun h => by rw [h,map_zero] at hp; exact (not_lt_of_ge zero_le) hp
  have hs : s ≠ 0 := inv_ne_zero hp₀
  have ht : t*u=1 := inv_mul_cancel₀ (neg_ne_zero.mpr h₁)
  have hq : q= -p*u := by dsimp only [u]; field_simp
  obtain ⟨a,ha,hb⟩ := (five (LocalField v)).lift _ _ (pole_five_det p s t u hs ht)
  refine ⟨(project a)⁻¹,?_⟩
  rw [PfaffianAdelicAction.smul_project,show a.val.2.val = _ from ha,show a.val.1.val = _ from hb,
    pole_five_transform A B p q s t u hs ht (mul_inv_cancel₀ hp₀) hq he]
  exact pole_five_integral v A B s t _ hA hB h₄ (by rw [show t = -(q/p)⁻¹ by simp only [t,u,inv_neg],Valuation.map_neg]; exact h₂)
    (by rw [mul_comm,show u = _ from rfl,neg_sq]; exact h₃.le)

end SelmerRank.HigherSiegel
