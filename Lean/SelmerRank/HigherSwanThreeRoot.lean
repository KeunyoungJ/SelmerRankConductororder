import SelmerRank.HigherSwanThreeOrbit

/-! Integrality and separation of the two-torsion abscissae for a model
integral at a place over three. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem swan_two_integral {A E : Type} [CommRing A] [Field E] [Algebra A E]
    (W : WeierstrassCurve A) (u : A) (hu : 4*u = 1) (x : E)
    (hr : swanShiftT (W⁄E) x = 0) : IsIntegral A x := by
  let p : A[X] := X^3 + (C (u*W.b₂)*X^2 + C (2*u*W.b₄)*X + C (u*W.b₆))
  have hp : p.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (b:=((2:ℕ):WithBot ℕ)) _ (by decide)
    apply degree_add_le_of_degree_le
    · apply degree_add_le_of_degree_le
      · exact degree_C_mul_X_pow_le 2 _
      · exact (degree_C_mul_X_le _).trans (by decide)
    · exact degree_C_le.trans (by decide)
  let f := algebraMap A E
  have h₁ : 4 * f u = 1 := by rw [←map_ofNat f 4,←map_mul,hu,map_one]
  refine ⟨p,hp,?_⟩
  rw [←eval_map]
  simp only [p,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
    eval_add,eval_mul,eval_C,eval_X,eval_pow]
  change x^3 + (f (u*W.b₂)*x^2 + f (2*u*W.b₄)*x + f (u*W.b₆)) = 0
  rw [map_mul,map_mul,map_mul,map_ofNat,map_mul]
  simp only [swanShiftT,baseChange,map_b₂,map_b₄,map_b₆] at hr
  linear_combination f u * hr - x^3 * h₁

theorem swan_two_root {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (x y : F) (h : W.toAffine.Nonsingular x y)
    (hp : 2 • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    swanShiftT W x = 0 := by
  have he := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h ((two_nsmul _).symm.trans hp)
  rw [IsRoot.def,eval_toPoly_twoTorsionPolynomial] at he
  exact he


theorem swan_two_distinct {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (x y z t : F) (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular z t)
    (hp : 2 • (Affine.Point.some x y h : W.toAffine.Point) = 0)
    (hq : 2 • (Affine.Point.some z t h' : W.toAffine.Point) = 0)
    (hne : Affine.Point.some x y h ≠ Affine.Point.some z t h') : z ≠ x := by
  intro e
  apply hne
  rw [Affine.Point.some.injEq]
  exact ⟨e.symm,by rw [twoTorsion_y_eq W h hp,twoTorsion_y_eq W h' hq,e]⟩



variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
local notation "F" => LocalField v
local notation "O" => LocalIntegers v
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "τ" => localIntegralMap v L

theorem swan_three_root (hv : residueCharacteristic v = 3)
    (W : WeierstrassCurve F) (hW : W.IsIntegral O) (σ ρ : I)
    (P : (W⁄L).toAffine.Point) (hp : 2 • P = 0)
    (hm : Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom P ≠ P)
    (hf : Affine.Point.map (W':=W.toAffine) ρ.val.toAlgHom P = P) :
    ∃ x : B, swanShiftT (W⁄L) x.val = 0 ∧ σ.val x.val ≠ x.val ∧ ρ.val x.val = x.val := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let := hW
  let V := W.integralModel O
  have he : V⁄L = W⁄L := by
    rw [←baseChange_integralModel_eq O W]
    ext <;> rfl
  have hu : IsUnit (4:O) := by simpa using local_prime_unit v 4 (by rw [hv]; decide)
  obtain ⟨u,hu⟩ := hu
  cases P with
  | zero => exact (hm (map_zero _)).elim
  | some x y h =>
    let : DecidableEq L := Classical.typeDecidableEq L
    have hp' : 2 • (Affine.Point.some x y h : (W⁄L).toAffine.Point) = 0 := by
      convert hp using 1
      congr 9
      all_goals exact Subsingleton.elim _ _
    have hm' : Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (.some x y h) ≠ .some x y h := by
      intro e
      apply hm
      convert e using 1
      all_goals congr 9
      all_goals exact Subsingleton.elim _ _
    have hf' : Affine.Point.map (W':=W.toAffine) ρ.val.toAlgHom (.some x y h) = .some x y h := by
      convert hf using 1
      all_goals congr 9
      all_goals exact Subsingleton.elim _ _
    have hr := swan_two_root (W⁄L) x y h hp'
    have hi : x ∈ B := swan_two_integral V (u⁻¹).val (by rw [←hu,Units.mul_inv]) x (he.symm ▸ hr)
    refine ⟨⟨x,hi⟩,hr,?_,?_⟩
    · have ht := congrArg (Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom) hp'
      rw [map_nsmul,map_zero,Affine.Point.map_some] at ht
      rw [Affine.Point.map_some] at hm'
      exact swan_two_distinct (W⁄L) _ _ _ _ h _ hp' ht (Ne.symm hm')
    · rw [Affine.Point.map_some,Affine.Point.some.injEq] at hf'
      exact hf'.1

end SelmerRank.HigherRecord
