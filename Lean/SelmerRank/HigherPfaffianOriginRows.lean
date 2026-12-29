import SelmerRank.HigherPfaffianTate

/-! Congruence equations for the five coefficient matrices at
the point at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
open WeilPairAction
variable {F : Type} [Field F]

def wedgeEntryFive (P : Mat 5 F) (a b i j : Fin 5) : F :=
  P a i*P b j-P a j*P b i

theorem pfaffian_wedge_entry (A B : F) (P : Mat 5 F) (x : Fin 5 → F) (i j : Fin 5) :
    (P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P) i j =
      (-A*x 1-B*x 0)*wedgeEntryFive P 0 1 i j + x 4*wedgeEntryFive P 0 2 i j +
      x 3*(wedgeEntryFive P 0 3 i j+wedgeEntryFive P 1 2 i j) +
      x 2*(wedgeEntryFive P 0 4 i j+wedgeEntryFive P 1 3 i j) +
      x 1*(wedgeEntryFive P 1 4 i j-wedgeEntryFive P 2 3 i j) +
      x 0*wedgeEntryFive P 3 4 i j := by
  rw [tate_section]
  simp [tateForm,wedgeEntryFive,Matrix.mul_apply,Fin.sum_univ_five]
  ring

theorem pfaffian_wedge_equations (A B : F) (P G : Mat 5 F)
    (h : ∀ x, P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P =
      pfaffianForm (SectionKernel.pfaffianSection A B) (G *ᵥ x))
    (i : Fin 5) :
    let N := P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) (Pi.single i 1) * P
    N 2 4 = 0 ∧ N 2 3 = -N 1 4 ∧ N 0 3 = N 1 2 ∧ N 0 4 = N 1 3 ∧
      N 0 1 = -A*N 1 4-B*N 3 4 ∧
      G 0 i = N 3 4 ∧ G 1 i = N 1 4 ∧ G 2 i = N 0 4 ∧ G 3 i = N 0 3 ∧ G 4 i = N 0 2 := by
  dsimp only
  rw [h,tate_section,mulVec_single_one]
  simp [tateForm]
  ring


theorem pfaffian_wedge_support (A B : F) (P G : Mat 5 F)
    (h : ∀ x, P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P =
      pfaffianForm (SectionKernel.pfaffianSection A B) (G *ᵥ x))
    (δ : F) (hδ : δ ≠ 0) (he : G *ᵥ ![0,0,0,0,1] = δ • ![0,0,0,0,1]) :
    P 0 0 * P 2 2 - P 0 2 * P 2 0 = δ ∧
      P 0 1 = 0 ∧ P 2 1 = 0 ∧ P 0 3 = 0 ∧ P 2 3 = 0 ∧ P 0 4 = 0 ∧ P 2 4 = 0 := by
  have hh (i j : Fin 5) : wedgeEntryFive P 0 2 i j =
      pfaffianForm (SectionKernel.pfaffianSection A B) (δ • ![0,0,0,0,1]) i j := by
    rw [←he,←h,pfaffian_wedge_entry]
    simp
  have hd := hh 0 2
  rw [tate_section] at hd
  simp [wedgeEntryFive,tateForm] at hd
  refine ⟨hd,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply mul_left_cancel₀ hδ
    rw [mul_zero,←hd]
  all_goals
    first
    | have h₁ := hh 0 1
      have h₂ := hh 2 1
      simp [tate_section,tateForm,wedgeEntryFive] at h₁ h₂
      first | linear_combination P 0 2*h₁-P 0 0*h₂ | linear_combination P 2 2*h₁-P 2 0*h₂
    | have h₁ := hh 0 3
      have h₂ := hh 2 3
      simp [tate_section,tateForm,wedgeEntryFive] at h₁ h₂
      first | linear_combination P 0 2*h₁-P 0 0*h₂ | linear_combination P 2 2*h₁-P 2 0*h₂
    | have h₁ := hh 0 4
      have h₂ := hh 2 4
      simp [tate_section,tateForm,wedgeEntryFive] at h₁ h₂
      first | linear_combination P 0 2*h₁-P 0 0*h₂ | linear_combination P 2 2*h₁-P 2 0*h₂


theorem pfaffian_wedge_triangular (A B : F) (P G : Mat 5 F)
    (h : ∀ x, P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P =
      pfaffianForm (SectionKernel.pfaffianSection A B) (G *ᵥ x))
    (hP : P.det ≠ 0) (δ : F) (hδ : δ ≠ 0) (he : G *ᵥ ![0,0,0,0,1] = δ • ![0,0,0,0,1]) :
    P 0 1 = 0 ∧ P 0 2 = 0 ∧ P 0 3 = 0 ∧ P 0 4 = 0 ∧
      P 1 2 = 0 ∧ P 1 3 = 0 ∧ P 1 4 = 0 ∧ P 2 1 = 0 ∧
      P 2 3 = 0 ∧ P 2 4 = 0 ∧ P 3 2 = 0 ∧ P 3 4 = 0 := by
  obtain ⟨hd,h₀₁,h₂₁,h₀₃,h₂₃,h₀₄,h₂₄⟩ := pfaffian_wedge_support A B P G h δ hδ he
  have n₃ := pfaffian_wedge_equations A B P G h 3
  simp only [pfaffian_wedge_entry,wedgeEntryFive,Pi.single_apply] at n₃
  norm_num [h₀₁,h₂₁,h₀₃,h₂₃,h₀₄,h₂₄] at n₃
  have h₁₄ : P 1 4 = 0 := by
    apply mul_left_cancel₀ hδ
    rw [mul_zero,←hd]
    linear_combination P 0 2*n₃.2.2.2.1-P 0 0*n₃.1
  have h₃₄ : P 3 4 = 0 := by
    apply mul_left_cancel₀ hδ
    rw [mul_zero,←hd]
    linear_combination P 2 2*n₃.2.2.2.1-P 2 0*n₃.1
  have hl : P 4 4 ≠ 0 := by
    intro hl
    apply hP
    apply det_eq_zero_of_column_eq_zero (4:Fin 5)
    intro i
    fin_cases i <;> assumption
  have n₂ := (pfaffian_wedge_equations A B P G h 2).1
  have n₁ := (pfaffian_wedge_equations A B P G h 1).1
  have n₀ := (pfaffian_wedge_equations A B P G h 0).1
  simp only [pfaffian_wedge_entry,wedgeEntryFive,Pi.single_apply] at n₂ n₁ n₀
  norm_num [h₀₁,h₂₁,h₀₃,h₂₃,h₀₄,h₂₄,h₁₄,h₃₄] at n₂ n₁ n₀
  have h₀₂ : P 0 2 = 0 := n₂.resolve_right hl
  have h₁₂ : P 1 2 = 0 := n₁.resolve_right hl
  have h₃₂ : P 3 2 = 0 := n₀.resolve_right hl
  have hd' : P 2 2 ≠ 0 := by
    rw [h₀₂,zero_mul,sub_zero] at hd
    exact (mul_ne_zero_iff.mp (hd.trans_ne hδ)).2
  have h₁₃ : P 1 3 = 0 := by
    apply mul_right_cancel₀ hd'
    rw [zero_mul]
    linear_combination -n₃.2.1+P 3 3*h₀₂
  exact ⟨h₀₁,h₀₂,h₀₃,h₀₄,h₁₂,h₁₃,h₁₄,h₂₁,h₂₃,h₂₄,h₃₂,h₃₄⟩


theorem pfaffian_wedge_values (A B : F) (P G : Mat 5 F)
    (h : ∀ x, P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P =
      pfaffianForm (SectionKernel.pfaffianSection A B) (G *ᵥ x))
    (hP : P.det ≠ 0) (δ : F) (hδ : δ ≠ 0) (he : G *ᵥ ![0,0,0,0,1] = δ • ![0,0,0,0,1]) :
    let a := P 0 0
    let p := P 1 1
    let d := P 2 2
    let t := P 3 3
    let l := P 4 4
    let u := P 1 0
    let c := P 2 0
    let z := P 3 0
    let s := P 3 1
    let v := P 4 0
    let w := P 4 1
    let j := P 4 2
    let r := P 4 3
    P.IsLowerTriangular ∧ (∀ i, P i i ≠ 0) ∧
    a*s=c*p ∧ a*t=d*p ∧ a*l=p*t ∧ a*r+u*t=0 ∧ a*w+u*s=p*z ∧
    p*l=d*t ∧ u*l=p*r ∧ u*r-c*t=p*j+d*s ∧
    t*j=s*l ∧ z*l=s*r-t*w ∧ z*r-t*v=s*j := by
  obtain ⟨h₀₁,h₀₂,h₀₃,h₀₄,h₁₂,h₁₃,h₁₄,h₂₁,h₂₃,h₂₄,h₃₂,h₃₄⟩ :=
    pfaffian_wedge_triangular A B P G h hP δ hδ he
  have ht : P.IsLowerTriangular := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | assumption | contradiction
  have hd : ∀ i, P i i ≠ 0 := by
    rw [det_of_isLowerTriangular _ ht,Finset.prod_ne_zero_iff] at hP
    exact fun i => hP i (Finset.mem_univ _)
  have n₃ := pfaffian_wedge_equations A B P G h 3
  have n₂ := pfaffian_wedge_equations A B P G h 2
  have n₁ := pfaffian_wedge_equations A B P G h 1
  have n₀ := pfaffian_wedge_equations A B P G h 0
  simp only [pfaffian_wedge_entry,wedgeEntryFive,Pi.single_apply] at n₃ n₂ n₁ n₀
  norm_num [h₀₁,h₀₂,h₀₃,h₀₄,h₁₂,h₁₃,h₁₄,h₂₁,h₂₃,h₂₄,h₃₂,h₃₄] at n₃ n₂ n₁ n₀
  dsimp only
  refine ⟨ht,hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination n₃.2.1
  · exact n₃.1.trans (mul_comm _ _)
  · exact n₂.2.1
  · exact n₂.1
  · linear_combination n₂.2.2.1
  · exact n₁.1.symm
  · exact n₁.2.2.1
  · exact n₁.2.1
  · exact n₀.1
  · exact n₀.2.2.1
  · exact n₀.2.1


theorem pfaffian_wedge_vanishing (a p d t l u c z s v w j r : F) (ha : a ≠ 0) (hp : p ≠ 0)
    (ht : t ≠ 0) (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (h₁ : a*s=c*p) (h₂' : a*t=d*p) (h₃' : a*l=p*t) (h₄ : a*r+u*t=0) (h₅ : a*w+u*s=p*z)
    (h₆ : p*l=d*t) (h₇ : u*l=p*r) (h₈ : u*r-c*t=p*j+d*s)
    (h₉ : t*j=s*l) (h₁₀ : z*l=s*r-t*w) (h₁₁ : z*r-t*v=s*j) :
    u=0 ∧ c=0 ∧ z=0 ∧ s=0 ∧ v=0 ∧ w=0 ∧ j=0 ∧ r=0 := by
  have hu : u=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₂ (mul_ne_zero hp ht))
    linear_combination p*h₄+a*h₇-u*h₃'
  have hr : r=0 := by rw [hu,zero_mul] at h₇; exact (mul_eq_zero.mp h₇.symm).resolve_left hp
  have hds : d*s=c*t := by
    apply mul_left_cancel₀ ha
    linear_combination d*h₁-c*h₂'
  have hpj : p*j=d*s := by
    apply mul_left_cancel₀ ht
    linear_combination p*h₉+s*h₆
  have hc : c=0 := by
    apply mul_right_cancel₀ (mul_ne_zero h₃ ht)
    linear_combination -h₈+r*hu-hpj-2*hds
  have hs : s=0 := by rw [hc,zero_mul] at h₁; exact (mul_eq_zero.mp h₁).resolve_left ha
  have hj : j=0 := by rw [hs,mul_zero] at hpj; exact (mul_eq_zero.mp hpj).resolve_left hp
  have hz : z=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₂ (mul_ne_zero hp ht))
    linear_combination a*h₁₀-t*h₅-z*h₃'+a*r*hs+t*s*hu
  have hw : w=0 := by rw [hz,hu,zero_mul,mul_zero,add_zero] at h₅; exact (mul_eq_zero.mp h₅).resolve_left ha
  have hv : v=0 := by rw [hz,hs,zero_mul,zero_mul,zero_sub,neg_eq_zero] at h₁₁; exact (mul_eq_zero.mp h₁₁).resolve_left ht
  exact ⟨hu,hc,hz,hs,hv,hw,hj,hr⟩


theorem pfaffian_wedge_diagonal [CharZero F] (A B : F) (P G : Mat 5 F)
    (h : ∀ x, P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P =
      pfaffianForm (SectionKernel.pfaffianSection A B) (G *ᵥ x))
    (hP : P.det ≠ 0) (δ : F) (hδ : δ ≠ 0) (he : G *ᵥ ![0,0,0,0,1] = δ • ![0,0,0,0,1]) :
    P = diagonal (fun i => P i i) ∧ G =
      diagonal ![P 3 3*P 4 4,P 1 1*P 4 4,P 0 0*P 4 4,P 0 0*P 3 3,P 0 0*P 2 2] := by
  obtain ⟨ht,hd,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := pfaffian_wedge_values A B P G h hP δ hδ he
  obtain ⟨h₁₀',h₂₀,h₃₀,h₃₁,h₄₀,h₄₁,h₄₂,h₄₃⟩ :=
    pfaffian_wedge_vanishing _ _ _ _ _ _ _ _ _ _ _ _ _ (hd 0) (hd 1) (hd 3)
      (by norm_num) (by norm_num) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  obtain ⟨h₀₁,h₀₂,h₀₃,h₀₄,h₁₂,h₁₃,h₁₄,h₂₁,h₂₃,h₂₄,h₃₂,h₃₄⟩ :=
    pfaffian_wedge_triangular A B P G h hP δ hδ he
  have hdiag : P = diagonal (fun i => P i i) := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | assumption | simp
  refine ⟨hdiag,?_⟩
  ext i j
  have n := pfaffian_wedge_equations A B P G h j
  simp only [pfaffian_wedge_entry,wedgeEntryFive,Pi.single_apply] at n
  fin_cases j <;> norm_num [h₀₁,h₀₂,h₀₃,h₀₄,h₁₂,h₁₃,h₁₄,h₂₁,h₂₃,h₂₄,h₃₂,h₃₄,
    h₁₀',h₂₀,h₃₀,h₃₁,h₄₀,h₄₁,h₄₂,h₄₃] at n <;>
    fin_cases i <;> norm_num [diagonal_apply] <;> tauto


theorem pfaffian_wedge_scalar [CharZero F] (A B : F) (P G : Mat 5 F)
    (h : ∀ x, P.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) x * P =
      pfaffianForm (SectionKernel.pfaffianSection A B) (G *ᵥ x))
    (hP : P.det ≠ 0) (hG : G.det = P.det^2)
    (δ : F) (hδ : δ ≠ 0) (he : G *ᵥ ![0,0,0,0,1] = δ • ![0,0,0,0,1]) :
    ∃ c : F, c ≠ 0 ∧ P = c • 1 ∧ G = c^2 • 1 := by
  obtain ⟨hpd,hgd⟩ := pfaffian_wedge_diagonal A B P G h hP δ hδ he
  obtain ⟨_,hd,_,hat,hal,_,_,hpl,_⟩ := pfaffian_wedge_values A B P G h hP δ hδ he
  let a := P 0 0
  let p := P 1 1
  let d := P 2 2
  let t := P 3 3
  let l := P 4 4
  have hh : (t*l)*(p*l)*(a*l)*(a*t)*(a*d) = (a*p*d*t*l)^2 := by
    rw [hgd,hpd,det_diagonal,det_diagonal] at hG
    simpa [a,p,d,t,l,Fin.prod_univ_succ,mul_assoc] using hG
  have h₁ : a*l=p*d := by
    apply mul_left_cancel₀ (show a^2*p*d*t^2*l^2 ≠ 0 from by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (hd 0)) (hd 1)) (hd 2)) (pow_ne_zero _ (hd 3))) (pow_ne_zero _ (hd 4)))
    linear_combination hh
  have h₂ : d=t := by
    apply mul_left_cancel₀ (hd 1)
    linear_combination -h₁+hal
  have h₃ : a=p := by
    apply mul_right_cancel₀ (hd 3)
    linear_combination hat+p*h₂
  have h₄ : l=t := by
    apply mul_left_cancel₀ (hd 0)
    linear_combination hal-t*h₃
  have h₅ : p=t := by
    apply mul_right_cancel₀ (hd 3)
    linear_combination hpl-p*h₄+t*h₂
  refine ⟨a,hd 0,?_,?_⟩
  · rw [hpd,smul_one_eq_diagonal]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact h₃.symm
    · exact h₂.trans (h₅.symm.trans h₃.symm)
    · exact h₅.symm.trans h₃.symm
    · exact h₄.trans (h₅.symm.trans h₃.symm)
  · rw [hgd,smul_one_eq_diagonal]
    congr 1
    funext i
    change ![t*l,p*l,a*l,a*t,a*d] i = a^2
    rw [h₂,h₄,←h₅,←h₃]
    fin_cases i <;> simp [sq]

end SelmerRank.HigherSiegel
