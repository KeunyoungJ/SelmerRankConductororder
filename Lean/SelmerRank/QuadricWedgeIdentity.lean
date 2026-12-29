import SelmerRank.QuadricWedgePolynomial

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

theorem quadricSectionDirections_basis :
    quadricSectionDirections (R:=k)=quadricBasisColumns (R:=k) 11 10 * diagonal (![-1,-2] : Fin 2 → k) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,quadricSectionDirections_apply]
  fin_cases j <;> by_cases hi : i=11 <;> by_cases hj : i=10 <;>
    simp [quadricBasisColumns,hi,hj]

theorem quadricAugmentedPolynomial_ne (hu : (24:k)≠0) :
    quadricAugmentedPolynomial (R:=k) 11 10≠0 := by
  let T := quadricTangentMatrix (SectionKernel.quadricSection (0:k) 0)
  let U : Matrix (Fin 20) (Fin 2) k := quadricSectionDirections
  let V : Matrix (Fin 20) (Fin 2) k := quadricBasisColumns 11 10
  let C₀ : Matrix (Fin 2) (Fin 2) k := diagonal ![-1,-2]
  have hU : U=V*C₀ := quadricSectionDirections_basis
  have he : quadricAugment T U=quadricAugment T V*fromBlocks 1 0 0 C₀ := by
    unfold quadricAugment
    rw [fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add,hU,
      Matrix.submatrix_mul V C₀ quadricAugmentIndex id id Function.bijective_id,Matrix.submatrix_id_id]
  intro hzero
  have h := congrArg (eval (SectionKernel.quadricSection (0:k) 0)) hzero
  rw [quadricAugmentedPolynomial_eval,map_zero] at h
  have hdet : (quadricAugment T V).det=0 := h
  have hn := quadricAugment_section_det_ne (0:k) 0 hu
  rw [he,det_mul,hdet,zero_mul] at hn
  exact hn rfl

theorem homogeneous_degree_le {σ : Type} {P : MvPolynomial σ k} {n : ℕ}
    (h : P.IsHomogeneous n) : P.totalDegree≤n := by
  by_cases hz : P=0
  · simp [hz]
  · rw [h.totalDegree hz]

/-- The complementary tangent minors and the invariant-gradient minors
are proportional by a single nonzero scalar for all points of a
sufficiently large finite residue field. -/
theorem quadric_wedge_identity :
    ∃ N : ℕ, ∀ {k : Type} [Field k] [Fintype k],
      (24:k)≠0 → (331776:k)≠0 → (191102976:k)≠0 →
      N<Fintype.card k →
      ∃ c : k,c≠0 ∧ ∀ i j : Fin 20,
        quadricAugmentedPolynomial (R:=k) i j=C c*quadricInvariantMinorPolynomial i j := by
  obtain ⟨dR,hdR⟩ := quadricRatioPolynomial_uniform_degree
  obtain ⟨N,hidentity⟩ := quadricSection_identity (max 18 (dR+18))
  refine ⟨N,?_⟩
  intro k _ _ hu hA hB hq
  let u : k := (331776:k)⁻¹
  let v : k := (191102976:k)⁻¹
  let P := fun i j=>quadricAugmentedPolynomial (R:=k) i j
  let Q := fun i j=>quadricInvariantMinorPolynomial (R:=k) i j
  let R₀ := quadricRatioPolynomial u v
  have he (i j : Fin 20) : P i j=R₀*Q i j := by
    apply sub_eq_zero.mp
    apply hidentity hu hA hB hq
    · apply (totalDegree_sub _ _).trans
      apply max_le_max (quadricAugmentedPolynomial_degree i j)
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (hdR u v) (homogeneous_degree_le (quadricInvariantMinorPolynomial_homogeneous i j)))
    · intro A B t
      let a := SectionKernel.quadricSection A B
      let b := fun i=>eval t (quadricSLChart a i)
      change eval b (P i j-R₀*Q i j)=0
      rw [map_sub,map_mul,sub_eq_zero]
      change eval b (quadricAugmentedPolynomial i j)=
        eval b (quadricRatioPolynomial u v)*eval b (quadricInvariantMinorPolynomial i j)
      rw [quadricAugmentedPolynomial_eval,quadricRatioPolynomial_eval,quadricInvariantMinorPolynomial_eval]
      have hi := quadricSLChart_invariant a t
      have hij := quadricSection_invariant_values A B
      change quadricDeltaStarInvariantPair.evalA b=quadricDeltaStarInvariantPair.evalA a ∧
        quadricDeltaStarInvariantPair.evalB b=quadricDeltaStarInvariantPair.evalB a at hi
      rw [hi.1,hi.2,hij.1,hij.2]
      have huA : u*(331776*A)=A := by
        dsimp [u]
        rw [←mul_assoc,inv_mul_cancel₀ hA,one_mul]
      have hvB : v*(191102976*B)=B := by
        dsimp [v]
        rw [←mul_assoc,inv_mul_cancel₀ hB,one_mul]
      rw [huA,hvB]
      have hw := quadricSection_chart_wedge A B t (quadricBasisColumns i j) hu
      change (quadricAugment (quadricTangentMatrix b) (quadricBasisColumns i j)).det*((331776:k)*191102976)=
        (quadricAugment (quadricTangentMatrix a) quadricSectionDirections).det*
        (invariantJacobian quadricDeltaStarInvariantPair b*quadricBasisColumns i j).det at hw
      apply mul_right_cancel₀ (mul_ne_zero hA hB)
      rw [hw]
      dsimp [u,v,a]
      field_simp
  have hp : P 11 10≠0 := quadricAugmentedPolynomial_ne hu
  have hr : R₀≠0 := fun h=>hp (by rw [he,h,zero_mul])
  have hQ : Q 11 10≠0 := fun h=>hp (by rw [he,h,mul_zero])
  have hd : (P 11 10).totalDegree≤18 := quadricAugmentedPolynomial_degree 11 10
  rw [he,totalDegree_mul_of_isDomain hr hQ,
    (quadricInvariantMinorPolynomial_homogeneous 11 10).totalDegree hQ] at hd
  have hR := totalDegree_eq_zero_iff_eq_C.mp (show R₀.totalDegree=0 by omega)
  refine ⟨R₀.coeff 0,fun h=>hr (hR.trans (by rw [h,map_zero])),?_⟩
  intro i j
  exact (he i j).trans (congrArg (· * Q i j) hR)

end SelmerRank
