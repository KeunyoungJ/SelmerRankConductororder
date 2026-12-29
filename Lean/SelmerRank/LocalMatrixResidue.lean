import SelmerRank.LocalMatrixCartan

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {n : ℕ}

def localMatrixResidue (k : ℕ) (g : Matrix (Fin n) (Fin n) (LocalField v)) (hg : localGL v g) :
    Matrix (Fin n) (Fin n) (LocalIntegers v ⧸ localResidueIdeal v k) :=
  (localGL_lift v g hg).map (Ideal.Quotient.mk _)

theorem localMatrixResidue_eq (k : ℕ) (g h : Matrix (Fin n) (Fin n) (LocalField v))
    (hg : localGL v g) (hh : localGL v h) (he : localMatrixResidue v k g hg=localMatrixResidue v k h hh) :
    ∀ i j,localValuation v (h i j-g i j)≤residueThreshold k := by
  intro i j
  have h' := congrFun (congrFun he i) j
  change Ideal.Quotient.mk (localResidueIdeal v k) (⟨g i j,hg.1 i j⟩ : LocalIntegers v)=
      Ideal.Quotient.mk _ (⟨h i j,hh.1 i j⟩ : LocalIntegers v) at h'
  exact Ideal.Quotient.eq.mp h'.symm

theorem localMatrix_mul_near (k : ℕ) (g E : Matrix (Fin n) (Fin n) (LocalField v))
    (hg : localGL v g) (hE : ∀ i j,localValuation v (E i j)≤residueThreshold k) :
    ∀ i j,localValuation v ((g*E) i j)≤residueThreshold k := by
  intro i j
  rw [Matrix.mul_apply]
  apply (localValuation v).map_sum_le
  intro l _
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hg.1 i l)).trans (hE l j)

theorem localMatrixResidue_conjugate (ν : ℕ) (k : Fin n→ℕ) (hk : ∀ i,k i≤ν)
    (g h : Matrix (Fin n) (Fin n) (LocalField v)) (hg : localGL v g) (hh : localGL v h)
    (he : localMatrixResidue v ν g hg=localMatrixResidue v ν h hh) :
    ∃ w : Matrix (Fin n) (Fin n) (LocalField v),localGL v w ∧
      h*localCartanDiagonal v k=g*localCartanDiagonal v k*w := by
  let B := g⁻¹*h
  have hB : localGL v B := localGL_mul v (localGL_inv v hg) hh
  have hnear := localMatrix_mul_near v ν g⁻¹ (h-g) (localGL_inv v hg)
    (localMatrixResidue_eq v ν g h hg hh he)
  have hnear' : g⁻¹*(h-g)=B-1 := by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hg))]
  rw [hnear'] at hnear
  let D := localCartanDiagonal v k
  let D' := Matrix.diagonal fun i=>(localUniformizerPow v (k i))⁻¹
  have hDD : D*D'=1 := by
    unfold D D' localCartanDiagonal
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i=>localUniformizerPow v (k i)*(localUniformizerPow v (k i))⁻¹)=fun _=>1 := by
      funext i
      exact mul_inv_cancel₀ (localUniformizerPow_nonzero v (k i))
    rw [h,Matrix.diagonal_one]
  let w := D'*B*D
  have hw : localGL v w := by
    refine ⟨?_,?_⟩
    · intro i j
      change localValuation v ((D'*B*D) i j)≤1
      dsimp only [D,D',localCartanDiagonal]
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
      change localValuation v ((localUniformizerPow v (k i))⁻¹*B i j*localUniformizerPow v (k j))≤1
      by_cases hij : i=j
      · subst j
        rw [show (localUniformizerPow v (k i))⁻¹*B i i*localUniformizerPow v (k i)=B i i by
          field_simp [localUniformizerPow_nonzero]]
        exact hB.1 i i
      · have hh : localValuation v (B i j)≤residueThreshold ν := by
          simpa [Matrix.one_apply,hij] using hnear i j
        rw [map_mul,map_mul,map_inv₀,localUniformizerPow_value,localUniformizerPow_value]
        have h' : (residueThreshold (k i))⁻¹*residueThreshold ν≤1 := by
          rw [inv_mul_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
          exact residueThreshold_antitone (hk i)
        exact (mul_le_mul' (mul_le_mul' le_rfl hh) (residueThreshold_antitone (Nat.zero_le (k j)))).trans
          (by simpa [residueThreshold] using h')
    · have hdets := congrArg Matrix.det hDD
      rw [Matrix.det_mul,Matrix.det_one] at hdets
      have hdet : w.det=B.det := by
        unfold w
        rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm, mul_comm D'.det D.det,hdets,one_mul]
      rw [hdet,hB.2]
  refine ⟨w,hw,?_⟩
  have hGB : g*B=h := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hg)),Matrix.one_mul]
  change h*D=g*D*w
  rw [← hGB]
  unfold w
  calc
    (g*B)*D=g*(D*D')*B*D := by rw [hDD,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end SelmerRank
