import SelmerRank.QuadricResolvent
import SelmerRank.QuarticLocalDenominator

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank

variable {R : Type} [CommRing R]

theorem resolvent_a0 (Q P : Matrix (Fin 4) (Fin 4) R) :
    (quadricResolventQuartic Q P).a₀ = 16*Q.det := by
  simpa [BinaryQuartic.eval,quadricResolvent] using quadricResolventQuartic_eval Q P 1 0

/-- First forbidden quadric pattern: a zero row of Q. -/
theorem quadricForbidden_row (Q P : Matrix (Fin 4) (Fin 4) R) (h : ∀ j, Q 0 j=0) :
    (quadricResolventQuartic Q P).a₀=0 := by
  rw [resolvent_a0,Matrix.det_eq_zero_of_row_eq_zero 0 h,mul_zero]

/-- Second pattern: the first two rows have support in the last column. -/
theorem quadricForbidden_twoRows (Q P : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ i j : Fin 4, i.val<2 → j.val<3 → Q i j=0) :
    (quadricResolventQuartic Q P).a₀=0 := by
  rw [resolvent_a0,Matrix.det_apply']
  have hz : ∀ σ : Equiv.Perm (Fin 4), ∏ j : Fin 4, Q (σ j) j = 0 := by
    intro σ
    let a := σ.symm 0
    let b := σ.symm 1
    have hne : a≠b := σ.symm.injective.ne (by decide)
    by_cases ha : a.val < 3
    · apply Finset.prod_eq_zero (Finset.mem_univ a)
      rw [show σ a=0 from σ.apply_symm_apply 0]
      exact h _ _ (by decide) ha
    · have hb : b.val < 3 := by
        by_contra! hh
        exact hne (Fin.ext (by omega))
      apply Finset.prod_eq_zero (Finset.mem_univ b)
      rw [show σ b=1 from σ.apply_symm_apply 1]
      exact h _ _ (by decide) hb
  simp [hz]

/-- A matrix with zero first row and column, perturbed by a matrix
whose top-left entry is zero, gives a double root in the resolvent. -/
theorem resolvent_double_root (Q P : Matrix (Fin 4) (Fin 4) R)
    (hr : ∀ j, Q 0 j=0) (hc : ∀ i, Q i 0=0) (hp : P 0 0=0) :
    (quadricResolventQuartic Q P).a₀=0 ∧ (quadricResolventQuartic Q P).a₁=0 := by
  refine ⟨quadricForbidden_row Q P hr,?_⟩
  change 16*(∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ:ℤ):R) *
    ((fourLinearQuartic (fun i => Q (σ i) i) (fun i => P (σ i) i)).a₁)) = 0
  suffices h : ∀ σ : Equiv.Perm (Fin 4),
      (fourLinearQuartic (fun i => Q (σ i) i) (fun i => P (σ i) i)).a₁=0 by simp [h]
  intro σ
  unfold fourLinearQuartic
  simp only [hc,zero_mul,add_zero]
  have h0 : P (σ 0) 0 * Q (σ 1) 1 * Q (σ 2) 2 * Q (σ 3) 3 = 0 := by
    by_cases he : σ 0 = 0
    · simp [he,hp]
    · have hi : σ.symm 0 ≠ 0 := by
        intro h
        apply he
        exact (congrArg σ h).symm.trans (σ.apply_symm_apply 0)
      have hall : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
      have ha := (hall (σ.symm 0)).resolve_left hi
      rcases ha with ha|ha|ha
      · have h1 : σ 1 = 0 := by rw [← ha,σ.apply_symm_apply]
        simp [h1,hr]
      · have h1 : σ 2 = 0 := by rw [← ha,σ.apply_symm_apply]
        simp [h1,hr]
      · have h1 : σ 3 = 0 := by rw [← ha,σ.apply_symm_apply]
        simp [h1,hr]
  exact h0

theorem determinant_firstRow_pair (M : Matrix (Fin 4) (Fin 4) R)
    (hr : ∀ j : Fin 4, j.val<3 → M 0 j=0)
    (hc : ∀ i : Fin 4, i.val<3 → M i 0=0) :
    M.det = -(M 0 3*M 3 0)*(M 1 1*M 2 2-M 1 2*M 2 1) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,hr,hc,Matrix.submatrix_apply]
  rw [show (3:Fin 4).succAbove (2:Fin 3)=2 by decide]
  ring

theorem determinant_zero_corner (M : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ i j : Fin 4, i.val<2 → j.val<2 → M i j=0)
    (hs : M.transpose=M) :
    M.det = (M 0 2*M 1 3-M 0 3*M 1 2)^2 := by
  have he (i j : Fin 4) : M j i = M i j := congrFun (congrFun hs i) j
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,h,Matrix.submatrix_apply]
  rw [show (2:Fin 4).succAbove (2:Fin 3)=3 by decide,show (3:Fin 4).succAbove (2:Fin 3)=2 by decide]
  rw [he 2 0,he 3 0,he 2 1,he 3 1]
  ring

def squareQuadraticQuartic (a b c : R) : BinaryQuartic R :=
  ⟨a^2,2*a*b,b^2+2*a*c,2*b*c,c^2⟩

theorem squareQuadraticQuartic_eval (a b c x y : R) :
    (squareQuadraticQuartic a b c).eval x y=(a*x^2+b*x*y+c*y^2)^2 := by
  unfold squareQuadraticQuartic BinaryQuartic.eval
  ring

theorem squareQuadraticQuartic_discriminant (a b c : R) :
    (squareQuadraticQuartic a b c).discInvariant = 0 := by
  unfold squareQuadraticQuartic BinaryQuartic.discInvariant BinaryQuartic.I BinaryQuartic.J
  ring

variable {F : Type} [Field F] [CharZero F]

/-- Fourth forbidden pattern: the symmetric upper-left 2×2 block is zero
in both quadrics. The resolvent is the square of a binary quadratic. -/
theorem quadricForbidden_corner (Q P : Matrix (Fin 4) (Fin 4) F)
    (hQ : ∀ i j : Fin 4, i.val<2 → j.val<2 → Q i j=0) (hP : ∀ i j : Fin 4, i.val<2 → j.val<2 → P i j=0)
    (hQs : Q.transpose=Q) (hPs : P.transpose=P) :
    (quadricResolventQuartic Q P).discInvariant=0 := by
  let a := 4*(Q 0 2*Q 1 3-Q 0 3*Q 1 2)
  let b := 4*(Q 0 2*P 1 3+P 0 2*Q 1 3-Q 0 3*P 1 2-P 0 3*Q 1 2)
  let c := 4*(P 0 2*P 1 3-P 0 3*P 1 2)
  have he : quadricResolventQuartic Q P = squareQuadraticQuartic a b c := by
    apply BinaryQuartic.eq_of_eval_eq
    intro x y
    rw [quadricResolventQuartic_eval,quadricResolvent,squareQuadraticQuartic_eval]
    rw [determinant_zero_corner (x • Q+y • P) (fun i j hi hj => by
      simp [hQ i j hi hj,hP i j hi hj]) (by rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,hQs,hPs])]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,a,b,c]
    ring
  rw [he,squareQuadraticQuartic_discriminant]

end SelmerRank
