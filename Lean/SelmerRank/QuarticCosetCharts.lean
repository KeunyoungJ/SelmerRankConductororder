import SelmerRank.QuarticLocalCoset

set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticChartSwap (b : Bool) : Matrix (Fin 2) (Fin 2) (LocalField v) :=
  if b then !![0,1;1,0] else 1

theorem quarticChartSwap_integral (b : Bool) : localGL2 v (quarticChartSwap v b) := by
  cases b <;> simp [quarticChartSwap,localGL2_one,localGL2_swap]

def quarticChartMatrix (b : Bool) (a : LocalIntegers v) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) (LocalField v) :=
  quarticChartSwap v b * !![localUniformizerPow v k,(a:LocalField v);0,1]

theorem quarticChartMatrix_det_ne_zero (b : Bool) (a : LocalIntegers v) (k : ℕ) :
    (quarticChartMatrix v b a k).det≠0 := by
  rw [quarticChartMatrix,Matrix.det_mul,Matrix.det_fin_two_of]
  simp only [mul_one,mul_zero,sub_zero]
  exact mul_ne_zero (localGL2_det_ne_zero v (quarticChartSwap_integral v b)) (localUniformizerPow_nonzero v k)

theorem localGL2_second_column_has_unit (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    localValuation v (g 1 1)=1 ∨ localValuation v (g 0 1)=1 := by
  by_contra! h
  have h₁ : localValuation v (g 1 1)<1 := lt_of_le_of_ne (hg.1 1 1) h.1
  have h₂ : localValuation v (g 0 1)<1 := lt_of_le_of_ne (hg.1 0 1) h.2
  have hd := (localValuation v).map_sub (g 0 0*g 1 1) (g 0 1*g 1 0)
  rw [← Matrix.det_fin_two,hg.2,map_mul,map_mul] at hd
  have h₃ := (mul_le_of_le_one_left zero_le (hg.1 0 0)).trans_lt h₁
  have h₄ := (mul_le_of_le_one_right zero_le (hg.1 1 0)).trans_lt h₂
  exact (lt_irrefl 1) (hd.trans_lt (max_lt h₃ h₄))

/-- A Cartan representative whose second column has unit lower entry
is reduced to its affine root coordinate by a right integral matrix. -/
theorem localGL2_affine_chart (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g)
    (hs : localValuation v (g 1 1)=1) (k : ℕ) :
    ∃ a : LocalIntegers v, ∃ w, localGL2 v w ∧
      g*!![localUniformizerPow v k,0;0,1]=quarticChartMatrix v false a k*w := by
  have hs₀ : g 1 1≠0 := by intro he; rw [he,map_zero] at hs; exact zero_ne_one hs
  let a : LocalIntegers v := ⟨g 0 1/g 1 1,by change localValuation v (g 0 1/g 1 1)≤1; rw [map_div₀,hs,div_one]; exact hg.1 0 1⟩
  let t := localUniformizerPow v k
  let w : Matrix (Fin 2) (Fin 2) (LocalField v) :=
    !![g 0 0-(a:LocalField v)*g 1 0,0;t*g 1 0,g 1 1]
  have ha : (a:LocalField v)*g 1 1=g 0 1 := by dsimp [a]; field_simp
  have hw : localGL2 v w := by
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact ((localValuation v).map_sub _ _).trans (max_le (hg.1 0 0)
          (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le a.property).trans (hg.1 1 0)))
      · change localValuation v 0≤1; rw [map_zero]; exact zero_le
      · change localValuation v (t*g 1 0)≤1
        rw [map_mul]
        apply (mul_le_of_le_one_right zero_le (hg.1 1 0)).trans
        rw [localUniformizerPow_value]
        exact residueThreshold_antitone (Nat.zero_le k)
      · exact hg.1 1 1
    · have he : w.det=g.det := by
        rw [Matrix.det_fin_two,Matrix.det_fin_two]
        change (g 0 0-(a:LocalField v)*g 1 0)*g 1 1-0*(t*g 1 0)=_
        linear_combination -g 1 0*ha
      rw [he,hg.2]
  refine ⟨a,w,hw,?_⟩
  unfold quarticChartMatrix quarticChartSwap
  simp only [Bool.false_eq_true,ite_false,Matrix.one_mul]
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [w,t,ha]
  · exact congrArg (fun z : LocalField v => z.toCompletion) (show
      g 0 0*t=t*(g 0 0-(a:LocalField v)*g 1 0)+(a:LocalField v)*(t*g 1 0) by ring)
  · exact congrArg (fun z : LocalField v => z.toCompletion) (mul_comm (g 1 0) t)

/-- Two affine charts suffice for the projective root direction of
every local Cartan representative. -/
theorem localGL2_quartic_chart (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g)
    (k : ℕ) :
    ∃ b : Bool, ∃ a : LocalIntegers v, ∃ w, localGL2 v w ∧
      g*!![localUniformizerPow v k,0;0,1]=quarticChartMatrix v b a k*w := by
  rcases localGL2_second_column_has_unit v g hg with hs|hs
  · obtain ⟨a,w,hw,he⟩ := localGL2_affine_chart v g hg hs k
    exact ⟨false,a,w,hw,he⟩
  · let P := quarticChartSwap v true
    have hP := quarticChartSwap_integral v true
    have hunit : localValuation v ((P*g) 1 1)=1 := by
      simpa [P,quarticChartSwap,Matrix.mul_apply,Fin.sum_univ_two] using hs
    obtain ⟨a,w,hw,he⟩ := localGL2_affine_chart v (P*g) (localGL2_mul v hP hg) hunit k
    have hPP : P*P=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,quarticChartSwap,Matrix.mul_apply,Fin.sum_univ_two]
    refine ⟨true,a,w,hw,?_⟩
    have he' := congrArg (fun A => P*A) he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hPP,Matrix.one_mul] at he'
    simpa [quarticChartMatrix,quarticChartSwap,P,Matrix.mul_assoc] using he'

/-- Affine root coordinates congruent at the Cartan precision
describe the same local projective coset. -/
theorem quarticChart_same_coset (b : Bool) (a a' : LocalIntegers v) (k : ℕ)
    (he : localValuation v ((a':LocalField v)-a)≤residueThreshold k) :
    localProjectiveRightRel v (quarticChartMatrix v b a k) (quarticChartMatrix v b a' k) := by
  let t := localUniformizerPow v k
  let u := ((a':LocalField v)-a)/t
  have hu : localValuation v u≤1 := by
    dsimp [u]
    rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr (localUniformizerPow_nonzero v k)),localUniformizerPow_value]
    exact he
  refine ⟨1,one_ne_zero,!![1,u;0,1],localGL2_upper v u hu,?_⟩
  rw [one_smul,quarticChartMatrix,quarticChartMatrix,Matrix.mul_assoc]
  congr 1
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [u,t]
  exact congrArg (fun z : LocalField v => z.toCompletion) (show
    (a':LocalField v)=t*(((a':LocalField v)-a)/t)+(a:LocalField v) by
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (show t≠0 from localUniformizerPow_nonzero v k)]
      ring)

end SelmerRank
