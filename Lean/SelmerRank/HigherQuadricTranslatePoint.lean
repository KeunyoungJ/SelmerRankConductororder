import SelmerRank.HigherQuadricPoints
import SelmerRank.HigherQuadricMove
import SelmerRank.HigherQuadricAddition
import SelmerRank.QuarticPointStabilizer

/-! Explicit addition by a point in the geometric four-torsion.
The exceptional inputs are evaluated separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [W.IsShortNF] [W.IsElliptic] in
theorem shifted_motion (u : F) (H : Matrix (Fin 4) (Fin 4) F) (a : Kernel F)
    (ha : a.val.2.val = shiftQuadric (-u) * H * shiftQuadric u)
    (P Q : W.toAffine.Point) (c : F)
    (h : H *ᵥ (shiftQuadric u *ᵥ quadricPoint W P) = c • (shiftQuadric u *ᵥ quadricPoint W Q)) :
    MovesFour (project a) (quadricPoint W P) (quadricPoint W Q) := by
  have he : a.val.2.val *ᵥ quadricPoint W P = c • quadricPoint W Q := by
    rw [ha,←mulVec_mulVec,←mulVec_mulVec,h,mulVec_smul,mulVec_mulVec,
      (shift_inverse u).2.1,one_mulVec]
  refine ⟨a,rfl,c,fun hc => ?_,he⟩
  rw [hc,zero_smul] at he
  have e := congrArg (fun v => (a.val.2⁻¹).val *ᵥ v) he
  rw [mulVec_mulVec,show (a.val.2⁻¹).val * a.val.2.val = 1 from a.val.2.inv_val,one_mulVec,mulVec_zero] at e
  exact quadric_point_nonzero W P e

omit [W.IsElliptic] in
theorem shifted_two_motion (u : F) (h₀ : W.toAffine.Nonsingular u 0)
    (a : Kernel F)
    (ha : a.val.2.val = shiftQuadric (-u) * twoMatrix (3*u^2+W.a₄) * shiftQuadric u)
    (Q : W.toAffine.Point) :
    MovesFour (project a) (quadricPoint W Q) (quadricPoint W (.some u 0 h₀ + Q)) := by
  have hu : u^3+W.a₄*u+W.a₆=0 := by
    simpa [shortRhs] using (shortPoint_equation W u 0 h₀).symm
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl,add_zero]
    apply shifted_motion W u _ a ha _ _ 1
    simp only [quadricPoint,shifted_point,shifted_infinity,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),one_smul]
    funext i
    fin_cases i <;> simp [twoMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  | some x y h =>
    have hy := shortPoint_equation W x y h
    by_cases hx : x = u
    · subst x
      have e : y = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (by rw [hy,shortRhs,hu])
      subst y
      have e' : (Affine.Point.some u 0 h₀ : W.toAffine.Point) + .some u 0 h = 0 := by
        rw [←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
        simp [Affine.negY]
      rw [e']
      apply shifted_motion W u _ a ha _ _ ((3*u^2+W.a₄)^2)
      simp only [quadricPoint,shifted_point,shifted_infinity,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
      funext i
      fin_cases i <;> simp [twoMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    · obtain ⟨h',e⟩ := shortPoint_add_formula W u 0 x y h₀ h (Ne.symm hx)
      rw [e]
      apply shifted_motion W u _ a ha _ _ ((x-u)^2)
      simp only [quadricPoint,shifted_point]
      have ht := shifted_two_add (x-u) y (3*u^2+W.a₄) (3*u) (sub_ne_zero.mpr hx)
        (shifted_equation W.a₄ W.a₆ u x y hy hu)
      have hs : (0-y)/(u-x) = y/(x-u) := by rw [zero_sub,← neg_sub x u,neg_div_neg_eq]
      rw [hs]
      refine ht.trans (congrArg _ ?_)
      funext i
      fin_cases i <;> simp <;> ring


omit [W.IsElliptic] in
theorem shifted_four_motion (p q : F) (h₀ : W.toAffine.Nonsingular p q)
    (u m : F) (hu : u^3+W.a₄*u+W.a₆=0)
    (hd : (p-u)^2 = 3*u^2+W.a₄) (he : m^2-2*(p-u)=3*u)
    (hq : m*(p-u)=q) (h₁ : W.toAffine.Nonsingular u 0)
    (ht : 2 • (Affine.Point.some p q h₀ : W.toAffine.Point) = .some u 0 h₁)
    (a : Kernel F)
    (ha : a.val.2.val = shiftQuadric (-u) * fourMatrix (p-u) m * shiftQuadric u)
    (Q : W.toAffine.Point) :
    MovesFour (project a) (quadricPoint W Q) (quadricPoint W (.some p q h₀ + Q)) := by
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl,add_zero]
    apply shifted_motion W u _ a ha _ _ 1
    simp only [quadricPoint,shifted_point,shifted_infinity,one_smul]
    funext i
    fin_cases i <;> simp [fourMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four,hq]
  | some x y h =>
    have hy := shortPoint_equation W x y h
    by_cases hx : x = p
    · subst x
      have hp := shortPoint_equation W p q h₀
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hp.symm) with h' | h'
      · subst y
        rw [show (Affine.Point.some p q h₀ : W.toAffine.Point) + .some p q h = .some u 0 h₁ from
          (two_nsmul _).symm.trans ht]
        apply shifted_motion W u _ a ha _ _ (4*m^2*(p-u))
        simp only [quadricPoint,shifted_point,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),←hq]
        funext i
        fin_cases i <;> simp [fourMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
      · subst y
        have e' : (Affine.Point.some p q h₀ : W.toAffine.Point) + .some p (-q) h = 0 := by
          rw [←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
          simp [Affine.negY]
        rw [e']
        apply shifted_motion W u _ a ha _ _ (4*m^2*(p-u)^3)
        simp only [quadricPoint,shifted_point,shifted_infinity,←hq]
        funext i
        fin_cases i <;> simp [fourMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
    · obtain ⟨h',e⟩ := shortPoint_add_formula W p q x y h₀ h (Ne.symm hx)
      rw [e]
      apply shifted_motion W u _ a ha _ _ ((x-p)^2+2*m*(y+m*(x-u)))
      simp only [quadricPoint,shifted_point]
      have ey := shifted_equation W.a₄ W.a₆ u x y hy hu
      rw [←hd,←he] at ey
      have hh : y^2 = (x-u)*((x-u)-(p-u))^2 + m^2*(x-u)^2 := by
        linear_combination ey
      have hq' := shifted_four_add (p-u) m (x-u) y (by intro h; exact hx (sub_left_inj.mp h)) hh
      rw [show (x-u)-(p-u) = x-p by ring, hq] at hq'
      have hs : (q-y)/(p-x) = (y-q)/(x-p) := by rw [← neg_sub y q,← neg_sub x p,neg_div_neg_eq]
      rw [hs]
      refine hq'.trans (congrArg _ ?_)
      funext i
      fin_cases i <;> simp [he] <;> ring_nf; simp

end SelmerRank.HigherSiegel
