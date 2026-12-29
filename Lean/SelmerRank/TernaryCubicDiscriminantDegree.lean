import SelmerRank.TernaryCubicDiscriminant

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

variable {R ι τ : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem mvPolynomial_det_homogeneous_rows (M : Matrix ι ι (MvPolynomial τ R))
    (d : ι→ℕ) (h : ∀ i j,(M i j).IsHomogeneous (d i)) :
    M.det.IsHomogeneous (∑ i,d i) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hh := IsHomogeneous.prod Finset.univ (fun i=>M (σ i) i) (fun i=>d (σ i)) (fun i _=>h _ _)
  rw [Equiv.sum_comp σ d] at hh
  change (((Equiv.Perm.sign σ:ℤ):MvPolynomial τ R)*∏ i,M (σ i) i).IsHomogeneous _
  rw [← map_intCast (MvPolynomial.C : R→+*MvPolynomial τ R)]
  exact hh.C_mul _

theorem ternaryCubicHessianCoeffs_homogeneous (i : Fin 10) :
    (ternaryCubicHessianCoeffs (MvPolynomial.X (R:=R)) i).IsHomogeneous 3 := by
  have ht (c : ℤ) (i j k : Fin 10) :
      ((c:MvPolynomial (Fin 10) R)*(MvPolynomial.X i*MvPolynomial.X j*MvPolynomial.X k)).IsHomogeneous 3 := by
    rw [← map_intCast (MvPolynomial.C : R→+*MvPolynomial (Fin 10) R)]
    exact (((isHomogeneous_X R i).mul (isHomogeneous_X R j)).mul (isHomogeneous_X R k)).C_mul _
  fin_cases i <;> simp only [ternaryCubicHessianCoeffs,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · simpa only [Int.cast_ofNat] using ((((ht 24 0 3 5).sub (ht 6 0 4 4)).sub (ht 8 1 1 5)).add (ht 8 1 2 4)).sub (ht 8 2 2 3)
  · simpa only [Int.cast_ofNat] using (((((((ht 24 0 3 8).sub (ht 24 0 4 7)).add (ht 72 0 5 6)).sub (ht 8 1 1 8)).add (ht 16 1 2 7)).sub (ht 8 1 3 5)).add (ht 2 1 4 4)).sub (ht 24 2 2 6)
  · simpa only [Int.cast_ofNat] using (((((((ht 72 0 3 9).sub (ht 24 0 4 8)).add (ht 24 0 5 7)).sub (ht 24 1 1 9)).add (ht 16 1 2 8)).sub (ht 8 2 2 7)).sub (ht 8 2 3 5)).add (ht 2 2 4 4)
  · simpa only [Int.cast_ofNat] using (((((((ht 72 0 6 8).sub (ht 24 0 7 7)).sub (ht 8 1 3 8)).add (ht 24 1 5 6)).add (ht 16 2 3 7)).sub (ht 24 2 4 6)).sub (ht 8 3 3 5)).add (ht 2 3 4 4)
  · simpa only [Int.cast_ofNat] using (((((((((ht 216 0 6 9).sub (ht 24 0 7 8)).sub (ht 24 1 3 9)).sub (ht 8 1 4 8)).add (ht 24 1 5 7)).add (ht 24 2 3 8)).sub (ht 8 2 4 7)).sub (ht 24 2 5 6)).sub (ht 8 3 4 5)).add (ht 2 4 4 4)
  · simpa only [Int.cast_ofNat] using (((((((ht 72 0 7 9).sub (ht 24 0 8 8)).sub (ht 24 1 4 9)).add (ht 16 1 5 8)).add (ht 24 2 3 9)).sub (ht 8 2 5 7)).sub (ht 8 3 5 5)).add (ht 2 4 4 5)
  · simpa only [Int.cast_ofNat] using ((((ht 24 1 6 8).sub (ht 8 1 7 7)).sub (ht 8 3 3 8)).add (ht 8 3 4 7)).sub (ht 6 4 4 6)
  · simpa only [Int.cast_ofNat] using (((((((ht 72 1 6 9).sub (ht 8 1 7 8)).add (ht 24 2 6 8)).sub (ht 8 2 7 7)).sub (ht 24 3 3 9)).add (ht 16 3 5 7)).add (ht 2 4 4 7)).sub (ht 24 4 5 6)
  · simpa only [Int.cast_ofNat] using (((((((ht 24 1 7 9).sub (ht 8 1 8 8)).add (ht 72 2 6 9)).sub (ht 8 2 7 8)).sub (ht 24 3 4 9)).add (ht 16 3 5 8)).add (ht 2 4 4 8)).sub (ht 24 5 5 6)
  · simpa only [Int.cast_ofNat] using ((((ht 24 2 7 9).sub (ht 8 2 8 8)).sub (ht 6 4 4 9)).add (ht 8 4 5 8)).sub (ht 8 5 5 7)

theorem ternaryCubicDerivatives_homogeneous (a : Fin 10→MvPolynomial (Fin 10) R) (d : ℕ)
    (h : ∀ i,(a i).IsHomogeneous d) (i : Fin 3) (j : Fin 6) :
    (ternaryCubicDerivatives a i j).IsHomogeneous d := by
  have hm (k : ℕ) (i : Fin 10) : ((k:MvPolynomial (Fin 10) R)*a i).IsHomogeneous d := by
    rw [← map_natCast (MvPolynomial.C : R→+*MvPolynomial (Fin 10) R)]
    exact (h i).C_mul _
  fin_cases i <;> fin_cases j <;> simp only [ternaryCubicDerivatives,Matrix.of_apply,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · simpa only [Nat.cast_ofNat] using hm 3 0
  · simpa only [Nat.cast_ofNat] using hm 2 1
  · simpa only [Nat.cast_ofNat] using hm 2 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 1
  · simpa only [Nat.cast_ofNat] using hm 2 3
  · exact h 4
  · simpa only [Nat.cast_ofNat] using hm 3 6
  · simpa only [Nat.cast_ofNat] using hm 2 7
  · exact h 8
  · exact h 2
  · exact h 4
  · simpa only [Nat.cast_ofNat] using hm 2 5
  · exact h 7
  · simpa only [Nat.cast_ofNat] using hm 2 8
  · simpa only [Nat.cast_ofNat] using hm 3 9

theorem ternaryCubicDiscriminantPolynomial_homogeneous :
    ternaryCubicDiscriminantPolynomial.IsHomogeneous 12 := by
  let d : Fin 6→ℕ := ![1,1,1,3,3,3]
  have hd : ∑ i,d i=12 := by norm_num [d,Fin.sum_univ_succ]
  rw [← hd]
  unfold ternaryCubicDiscriminantPolynomial ternaryCubicDiscriminant
  apply mvPolynomial_det_homogeneous_rows
  intro i j
  fin_cases i <;> simp only [d,ternaryCubicDiscriminantMatrix,Matrix.of_apply,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · exact ternaryCubicDerivatives_homogeneous MvPolynomial.X 1 (isHomogeneous_X ℤ) 0 j
  · exact ternaryCubicDerivatives_homogeneous MvPolynomial.X 1 (isHomogeneous_X ℤ) 1 j
  · exact ternaryCubicDerivatives_homogeneous MvPolynomial.X 1 (isHomogeneous_X ℤ) 2 j
  · exact ternaryCubicDerivatives_homogeneous _ 3 (ternaryCubicHessianCoeffs_homogeneous (R:=ℤ)) 0 j
  · exact ternaryCubicDerivatives_homogeneous _ 3 (ternaryCubicHessianCoeffs_homogeneous (R:=ℤ)) 1 j
  · exact ternaryCubicDerivatives_homogeneous _ 3 (ternaryCubicHessianCoeffs_homogeneous (R:=ℤ)) 2 j

end SelmerRank
