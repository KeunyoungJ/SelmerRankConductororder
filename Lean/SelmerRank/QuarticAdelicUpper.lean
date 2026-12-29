import SelmerRank.QuarticFiniteAdeles

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {F : Type} [Field F]

def quarticUpperGL (t : Fˣ) (b : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(t:F),b;0,1] (by
    rw [Matrix.det_fin_two_of]
    simp)

def quarticUpperPGL (t : Fˣ) (b : F) : (PGL(Fin 2,F))ᵐᵒᵖ :=
  op (ProjGenLinGroup.mk (quarticUpperGL t b))

theorem quarticUpperGL_one : quarticUpperGL (1:Fˣ) 0=1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem quarticUpperPGL_one : quarticUpperPGL (1:Fˣ) 0=1 := by
  rw [quarticUpperPGL,quarticUpperGL_one,map_one,op_one]

theorem quarticUpperGL_mul (t u : Fˣ) (b c : F) :
    quarticUpperGL t b*quarticUpperGL u c=quarticUpperGL (t*u) ((t:F)*c+b) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarticUpperGL,Matrix.mul_apply,Fin.sum_univ_two]

theorem quarticUpperPGL_mul (t u : Fˣ) (b c : F) :
    quarticUpperPGL t b*quarticUpperPGL u c=quarticUpperPGL (u*t) ((u:F)*b+c) := by
  simp only [quarticUpperPGL,←op_mul,←map_mul,quarticUpperGL_mul]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localQuarticUpper_mem (t : (LocalField v)ˣ) (b : LocalField v)
    (ht : localValuation v (t:LocalField v)=1) (hb : localValuation v b≤1) :
    quarticUpperPGL t b∈localQuarticU v := by
  unfold quarticUpperPGL
  rw [localQuarticU_mem_mk,localProjectiveRightRel_one_iff]
  refine ⟨1,one_ne_zero,(quarticUpperGL t b).val,?_,by rw [one_smul]⟩
  refine ⟨?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticUpperGL,ht,hb]
  · change localValuation v (!![(t:LocalField v),b;0,1] : Matrix (Fin 2) (Fin 2) _).det=1
    rw [Matrix.det_fin_two_of,mul_one,mul_zero,sub_zero,ht]

theorem localQuarticUpper_reduce (g : GL (Fin 2) (LocalField v))
    (hd : g.val 1 1≠0) (hc : localValuation v (g.val 1 0)≤localValuation v (g.val 1 1)) :
    ∃ t : (LocalField v)ˣ,∃ b : LocalField v,
      localProjectiveRightRel v g.val (quarticUpperGL t b).val := by
  let d := g.val 1 1
  have hd0 : d≠0 := hd
  let c := g.val 1 0
  let a := g.val 0 0
  let b := g.val 0 1
  let w : Matrix (Fin 2) (Fin 2) (LocalField v) := !![1,0;-c/d,1]
  have hw : localGL2 v w := by
    apply localGL2_lower
    rw [map_div₀,(localValuation v).map_neg]
    exact (div_le_one₀ ((localValuation v).pos_iff.mpr hd)).mpr hc
  let t := (a-b*c/d)/d
  have ht : t≠0 := by
    intro hz
    have he : a-b*c/d=0 := (div_eq_zero_iff.mp hz).resolve_right hd
    have hd' : g.val.det=0 := by
      rw [Matrix.det_fin_two]
      change a*d-b*c=0
      exact sub_eq_zero.mpr ((eq_div_iff hd0).mp (sub_eq_zero.mp he))
    exact g.det_ne_zero hd'
  have hcancel (x : LocalField v) : d*(x/d)=x := by
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hd0]
  have he : g.val*w=d • (quarticUpperGL (Units.mk0 t ht) (b/d)).val := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change a*1+b*(-c/d)=d*((a-b*c/d)/d)
      rw [hcancel]
      ring
    · change a*0+b*1=d*(b/d)
      rw [mul_zero,mul_one,zero_add,hcancel]
    · change c*1+d*(-c/d)=d*0
      rw [mul_one,mul_zero,neg_div,mul_neg,hcancel,add_neg_cancel]
    · change c*0+d*1=d*1
      rw [mul_zero,zero_add]
  refine ⟨Units.mk0 t ht,b/d,d⁻¹,inv_ne_zero hd,w,hw,?_⟩
  rw [he,smul_smul,inv_mul_cancel₀ hd,one_smul]

theorem localQuarticUpper_matrix (g : GL (Fin 2) (LocalField v)) :
    ∃ t : (LocalField v)ˣ,∃ b : LocalField v,
      localProjectiveRightRel v g.val (quarticUpperGL t b).val := by
  by_cases hc : localValuation v (g.val 1 0)≤localValuation v (g.val 1 1)
  · have hd : g.val 1 1≠0 := by
      intro hz
      rw [hz,map_zero] at hc
      have hz' := (localValuation v).map_eq_zero_iff.mp (le_antisymm hc zero_le)
      exact g.det_ne_zero (by simp [Matrix.det_fin_two,hz,hz'])
    exact localQuarticUpper_reduce v g hd hc
  · let W : GL (Fin 2) (LocalField v) :=
      GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [Matrix.det_fin_two_of])
    have hw : localGL2 v W.val := localGL2_swap v
    have hgW : localProjectiveRightRel v g.val (g*W).val := ⟨1,one_ne_zero,W.val,hw,(one_smul _ _).symm⟩
    have h₀ : (g*W).val 1 1=g.val 1 0 := by
      simp [W,Matrix.mul_apply,Fin.sum_univ_two]
    have h₁ : (g*W).val 1 0=g.val 1 1 := by
      simp [W,Matrix.mul_apply,Fin.sum_univ_two]
    have hd : (g*W).val 1 1≠0 := by
      rw [h₀]
      intro hz
      exact hc (by rw [hz,map_zero]; exact zero_le)
    have hc' : localValuation v ((g*W).val 1 0)≤localValuation v ((g*W).val 1 1) := by
      rw [h₀,h₁]
      exact (lt_of_not_ge hc).le
    obtain ⟨t,b,he⟩ := localQuarticUpper_reduce v (g*W) hd hc'
    exact ⟨t,b,localProjectiveRightRel_trans v hgW he⟩

/-- Every local projectivity is an integral factor times an upper
triangular projectivity in the opposite-group convention. -/
theorem localQuarticUpper_decomp (l : LocalQuarticPGL v) :
    ∃ t : (LocalField v)ˣ,∃ b : LocalField v,∃ u∈localQuarticU v,
      l=u*quarticUpperPGL t b ∧ (l∈localQuarticU v→t=1∧b=0) := by
  by_cases hl : l∈localQuarticU v
  · exact ⟨1,0,l,hl,by rw [quarticUpperPGL_one,mul_one],fun _=>⟨rfl,rfl⟩⟩
  · obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective l.unop
    have he : op (ProjGenLinGroup.mk g)=l := unop_injective hg
    obtain ⟨t,b,h⟩ := localQuarticUpper_matrix v g
    have hr := (localQuarticU_rightRel v (quarticUpperGL t b) g).mpr (localProjectiveRightRel_symm v h)
    rw [QuotientGroup.rightRel_apply,he] at hr
    refine ⟨t,b,l*(quarticUpperPGL t b)⁻¹,hr,by group,fun h=>False.elim (hl h)⟩

end SelmerRank
