import SelmerRank.CubicWedgePolynomial
import SelmerRank.QuadricWedgeIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical BigOperators NumberField

namespace SelmerRank
variable {k : Type} [Field k]

theorem cubicSectionDirections_basis :
    cubicSectionDirections (R:=k)=cubicBasisColumns 5 9 := rfl

theorem cubicAugmentedPolynomial_ne (h₂ : (2:k)≠0) (h₃ : (3:k)≠0) :
    cubicAugmentedPolynomial (R:=k) 5 9≠0 := by
  intro hz
  have h := congrArg (eval (cubicWeierstrassCoordinates (0:k) 0)) hz
  rw [cubicAugmentedPolynomial_eval,map_zero,←cubicSectionDirections_basis] at h
  exact cubicAugment_section_det_ne (0:k) 0 h₂ h₃ h

variable {K : Type} [Field K] [NumberField K]

/-- The complementary tangent minors and the invariant-gradient minors
are proportional by a single nonzero scalar for all points of a
sufficiently large finite residue field. -/
theorem cubic_wedge_identity (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) :
    ∃ N : ℕ, ∀ {k : Type} [Field k] [Fintype k],
      (2:k)≠0 → (3:k)≠0 → (1296:k)≠0 → (46656:k)≠0 →
      N<Fintype.card k →
      ∃ c : k,c≠0 ∧ ∀ i j : Fin 10,
        cubicAugmentedPolynomial (R:=k) i j=C c*cubicInvariantMinorPolynomial i j := by
  obtain ⟨dR,hdR⟩ := cubicRatioPolynomial_uniform_degree
  obtain ⟨N,hidentity⟩ := cubicSection_identity v₀ hInv (max 8 (dR+8))
  refine ⟨N,?_⟩
  intro k _ _ h₂ h₃ hA hB hq
  let u : k := (1296:k)⁻¹
  let v : k := (46656:k)⁻¹
  let P := fun i j=>cubicAugmentedPolynomial (R:=k) i j
  let Q := fun i j=>cubicInvariantMinorPolynomial (R:=k) i j
  let R₀ := cubicRatioPolynomial u v
  have he (i j : Fin 10) : P i j=R₀*Q i j := by
    apply sub_eq_zero.mp
    apply hidentity h₂ h₃ hA hB hq
    · apply (totalDegree_sub _ _).trans
      apply max_le_max (cubicAugmentedPolynomial_degree i j)
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (hdR u v) (homogeneous_degree_le (cubicInvariantMinorPolynomial_homogeneous i j)))
    · intro A B t
      let a := cubicWeierstrassCoordinates A B
      let b := fun i=>eval t (cubicSLChart a i)
      change eval b (P i j-R₀*Q i j)=0
      rw [map_sub,map_mul,sub_eq_zero]
      change eval b (cubicAugmentedPolynomial i j)=
        eval b (cubicRatioPolynomial u v)*eval b (cubicInvariantMinorPolynomial i j)
      rw [cubicAugmentedPolynomial_eval,cubicRatioPolynomial_eval,cubicInvariantMinorPolynomial_eval]
      have hi := cubicSLChart_invariant v₀ hInv a t
      have hij := cubicSection_invariant_values A B
      change ternaryCubicExplicitInvariantPair.evalA b=ternaryCubicExplicitInvariantPair.evalA a ∧
        ternaryCubicExplicitInvariantPair.evalB b=ternaryCubicExplicitInvariantPair.evalB a at hi
      rw [hi.1,hi.2,hij.1,hij.2]
      have huA : u*(1296*A)=A := by
        dsimp [u]
        rw [←mul_assoc,inv_mul_cancel₀ hA,one_mul]
      have hvB : v*(46656*B)=B := by
        dsimp [v]
        rw [←mul_assoc,inv_mul_cancel₀ hB,one_mul]
      rw [huA,hvB]
      have hw := cubicSection_chart_wedge v₀ hInv A B t (cubicBasisColumns i j) h₂ h₃
      change (cubicAugment (cubicTangentMatrix b) (cubicBasisColumns i j)).det*((1296:k)*46656)=
        (cubicAugment (cubicTangentMatrix a) cubicSectionDirections).det*
        (invariantJacobian ternaryCubicExplicitInvariantPair b*cubicBasisColumns i j).det at hw
      apply mul_right_cancel₀ (mul_ne_zero hA hB)
      rw [hw]
      dsimp [u,v,a]
      field_simp
  have hp : P 5 9≠0 := cubicAugmentedPolynomial_ne h₂ h₃
  have hr : R₀≠0 := fun h=>hp (by rw [he,h,zero_mul])
  have hQ : Q 5 9≠0 := fun h=>hp (by rw [he,h,mul_zero])
  have hd : (P 5 9).totalDegree≤8 := cubicAugmentedPolynomial_degree 5 9
  rw [he,totalDegree_mul_of_isDomain hr hQ,
    (cubicInvariantMinorPolynomial_homogeneous 5 9).totalDegree hQ] at hd
  have hR := totalDegree_eq_zero_iff_eq_C.mp (show R₀.totalDegree=0 by omega)
  refine ⟨R₀.coeff 0,fun h=>hr (hR.trans (by rw [h,map_zero])),?_⟩
  intro i j
  exact (he i j).trans (congrArg (· * Q i j) hR)

end SelmerRank
