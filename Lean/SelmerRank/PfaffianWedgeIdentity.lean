import SelmerRank.PfaffianWedgePolynomial
import SelmerRank.QuadricWedgeIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

theorem pfaffianSectionDirections_basis :
    pfaffianSectionDirections (R:=k)=pfaffianBasisColumns (R:=k) 10 0 * diagonal (![-1,-1] : Fin 2 → k) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,pfaffianSectionDirections_apply]
  fin_cases j <;> by_cases hi : i=10 <;> by_cases hj : i=0 <;>
    simp [pfaffianBasisColumns,hi,hj]

theorem pfaffianAugmentedPolynomial_ne (hu : (30:k)≠0) :
    pfaffianAugmentedPolynomial (R:=k) 10 0≠0 := by
  let T := pfaffianTangentMatrix (SectionKernel.pfaffianSection (0:k) 0)
  let U : Matrix (Fin 50) (Fin 2) k := pfaffianSectionDirections
  let V : Matrix (Fin 50) (Fin 2) k := pfaffianBasisColumns 10 0
  let C₀ : Matrix (Fin 2) (Fin 2) k := diagonal ![-1,-1]
  have hU : U=V*C₀ := pfaffianSectionDirections_basis
  have he : pfaffianAugment T U=pfaffianAugment T V*fromBlocks 1 0 0 C₀ := by
    unfold pfaffianAugment
    rw [fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add,hU,
      Matrix.submatrix_mul V C₀ pfaffianAugmentIndex id id Function.bijective_id,Matrix.submatrix_id_id]
  intro hzero
  have h := congrArg (eval (SectionKernel.pfaffianSection (0:k) 0)) hzero
  rw [pfaffianAugmentedPolynomial_eval,map_zero] at h
  have hdet : (pfaffianAugment T V).det=0 := h
  have hn := pfaffianAugment_section_det_ne (0:k) 0 hu
  rw [he,det_mul,hdet,zero_mul] at hn
  exact hn rfl

/-- The complementary tangent minors and the invariant-gradient minors
are proportional by a single nonzero scalar for all points of a
sufficiently large finite residue field. -/
theorem pfaffian_wedge_identity (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ N : ℕ, ∀ {k : Type} [Field k] [Fintype k],
      (30:k)≠0 → (1296:k)≠0 → (46656:k)≠0 →
      N<Fintype.card k →
      ∃ c : k,c≠0 ∧ ∀ i j : Fin 50,
        pfaffianAugmentedPolynomial (R:=k) i j=C c*pfaffianInvariantMinorPolynomial hD N₀ i j := by
  obtain ⟨dR,hdR⟩ := pfaffianRatioPolynomial_uniform_degree hD N₀
  obtain ⟨N,hidentity⟩ := pfaffianSection_identity hInv hD N₀ (max 48 (dR+48))
  refine ⟨N,?_⟩
  intro k _ _ hu hA hB hq
  let u : k := (1296:k)⁻¹
  let v : k := (46656:k)⁻¹
  let P := fun i j=>pfaffianAugmentedPolynomial (R:=k) i j
  let Q := fun i j=>pfaffianInvariantMinorPolynomial (R:=k) hD N₀ i j
  let R₀ := pfaffianRatioPolynomial hD N₀ u v
  have he (i j : Fin 50) : P i j=R₀*Q i j := by
    apply sub_eq_zero.mp
    apply hidentity hu hA hB hq
    · apply (totalDegree_sub _ _).trans
      apply max_le_max (pfaffianAugmentedPolynomial_degree i j)
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (hdR u v) (homogeneous_degree_le (pfaffianInvariantMinorPolynomial_homogeneous hD N₀ i j)))
    · intro A B t
      let a := SectionKernel.pfaffianSection A B
      let b := fun i=>eval t (pfaffianSLChart a i)
      change eval b (P i j-R₀*Q i j)=0
      rw [map_sub,map_mul,sub_eq_zero]
      change eval b (pfaffianAugmentedPolynomial i j)=
        eval b (pfaffianRatioPolynomial hD N₀ u v)*eval b (pfaffianInvariantMinorPolynomial hD N₀ i j)
      rw [pfaffianAugmentedPolynomial_eval,pfaffianRatioPolynomial_eval,pfaffianInvariantMinorPolynomial_eval]
      have hi := pfaffianSLChart_invariant hInv hD N₀ a t
      have hij := pfaffianActualInvariantPair_section hD N₀ A B
      change (pfaffianActualInvariantPair hD N₀).evalA b=(pfaffianActualInvariantPair hD N₀).evalA a ∧
        (pfaffianActualInvariantPair hD N₀).evalB b=(pfaffianActualInvariantPair hD N₀).evalB a at hi
      rw [hi.1,hi.2,hij.1,hij.2]
      have huA : u*(1296*A)=A := by
        dsimp [u]
        rw [←mul_assoc,inv_mul_cancel₀ hA,one_mul]
      have hvB : v*(46656*B)=B := by
        dsimp [v]
        rw [←mul_assoc,inv_mul_cancel₀ hB,one_mul]
      rw [huA,hvB]
      have hw := pfaffianSection_chart_wedge hInv hD N₀ A B t (pfaffianBasisColumns i j) hu
      change (pfaffianAugment (pfaffianTangentMatrix b) (pfaffianBasisColumns i j)).det*((1296:k)*46656)=
        (pfaffianAugment (pfaffianTangentMatrix a) pfaffianSectionDirections).det*
        (invariantJacobian (pfaffianActualInvariantPair hD N₀) b*pfaffianBasisColumns i j).det at hw
      apply mul_right_cancel₀ (mul_ne_zero hA hB)
      rw [hw]
      dsimp [u,v,a]
      field_simp
  have hp : P 10 0≠0 := pfaffianAugmentedPolynomial_ne hu
  have hr : R₀≠0 := fun h=>hp (by rw [he,h,zero_mul])
  have hQ : Q 10 0≠0 := fun h=>hp (by rw [he,h,mul_zero])
  have hd : (P 10 0).totalDegree≤48 := pfaffianAugmentedPolynomial_degree 10 0
  rw [he,totalDegree_mul_of_isDomain hr hQ,
    (pfaffianInvariantMinorPolynomial_homogeneous hD N₀ 10 0).totalDegree hQ] at hd
  have hR := totalDegree_eq_zero_iff_eq_C.mp (show R₀.totalDegree=0 by omega)
  refine ⟨R₀.coeff 0,fun h=>hr (hR.trans (by rw [h,map_zero])),?_⟩
  intro i j
  exact (he i j).trans (congrArg (· * Q i j) hR)

end SelmerRank
