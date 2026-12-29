import SelmerRank.HigherWeilWedge
import SelmerRank.QuadricWeilTangent
import SelmerRank.QuadricWedgeIdentity

/-! Calibration of the level-four quotient tangent against the two
invariants. The same nonzero rational number works at every place. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option Elab.async false
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank.QuadricWeilCalibration
open HigherWeilWedge QuadricWeilTangent

variable {R S : Type} [CommRing R] [CommRing S]

theorem augmented_map (f : R →+* S) (i j : Fin 20) :
    MvPolynomial.map f (quadricAugmentedPolynomial i j) = quadricAugmentedPolynomial i j := by
  unfold quadricAugmentedPolynomial
  rw [RingHom.map_det]
  change ((quadricAugment _ _).map (MvPolynomial.map f)).det = _
  rw [quadricAugment_map,quadricTangentMatrix_map,quadricBasisColumns_map]
  simp only [map_X]

theorem minor_map (f : R →+* S) (i j : Fin 20) :
    MvPolynomial.map f (quadricInvariantMinorPolynomial i j) = quadricInvariantMinorPolynomial i j := by
  simp only [quadricInvariantMinorPolynomial,map_sub,map_mul,← pderiv_map,MvPolynomial.map_map]
  rw [show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

def basePoint : Fin 20 → ℤ := SectionKernel.quadricSection 0 0
def p₀ := eval basePoint (quadricAugmentedPolynomial 11 10)
def q₀ := eval basePoint (quadricInvariantMinorPolynomial 11 10)

theorem cross (i j : Fin 20) :
    C q₀ * quadricAugmentedPolynomial i j = C p₀ * quadricInvariantMinorPolynomial i j := by
  obtain ⟨N,hN⟩ := quadric_wedge_identity
  refine HigherWeilWedge.lift (fun t : Fin 20 × Fin 20 => quadricAugmentedPolynomial t.1 t.2)
    (fun t => quadricInvariantMinorPolynomial t.1 t.2) (11,10) basePoint (max N 191102976) ?_ (i,j)
  intro p hp h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn,hp'⟩ := max_lt_iff.mp h
  have h₁ : (24:ZMod p) ≠ 0 := by
    simpa using zmod_ne (a:=24) (p:=p) (by decide) (by omega)
  have h₂ : (331776:ZMod p) ≠ 0 := by
    simpa using zmod_ne (a:=331776) (p:=p) (by decide) (by omega)
  have h₃ : (191102976:ZMod p) ≠ 0 := by
    simpa using zmod_ne (a:=191102976) (p:=p) (by decide) hp'
  obtain ⟨c,_,hc⟩ := hN h₁ h₂ h₃ (by rw [ZMod.card]; exact hn)
  refine ⟨c,fun t => ?_⟩
  rw [augmented_map,minor_map,hc]

theorem wedge (x : Fin 20 → R) (U : Matrix (Fin 20) (Fin 2) R) :
    (q₀:R) * (quadricAugment (quadricTangentMatrix x) U).det =
      (p₀:R) * (invariantJacobian quadricDeltaStarInvariantPair x * U).det := by
  apply HigherWeilWedge.columns quadricAugmentIndex (quadricTangentMatrix x)
    (invariantJacobian quadricDeltaStarInvariantPair x) U q₀ p₀
  intro i j
  have h := congrArg (MvPolynomial.map (Int.castRingHom R)) (cross i j)
  rw [map_mul,map_mul,map_C,map_C,augmented_map,minor_map] at h
  have he := congrArg (eval x) h
  rw [map_mul,map_mul,eval_C,eval_C,quadricAugmentedPolynomial_eval,
    quadricInvariantMinorPolynomial_eval] at he
  exact he

def sectionDet : ℤ :=
  (quadricAugment (quadricTangentMatrix basePoint) quadricSectionDirections).det

theorem section_cast :
    (sectionDet : R) =
      (quadricAugment (quadricTangentMatrix (SectionKernel.quadricSection (0:R) 0))
        quadricSectionDirections).det := by
  change Int.castRingHom R _ = _
  unfold sectionDet basePoint
  rw [RingHom.map_det]
  change ((quadricAugment _ _).map (Int.castRingHom R)).det = _
  rw [quadricAugment_map,quadricTangentMatrix_map,quadricSectionDirections_map,
    quadricSection_map,map_zero]

theorem section_nonzero : sectionDet ≠ 0 := by
  intro h
  have hd := quadricAugment_section_det_ne (0:ℚ) 0 (by norm_num)
  rw [← section_cast,h,Int.cast_zero] at hd
  exact hd rfl

theorem section_eq : sectionDet = p₀ * 2 := by
  let T := quadricTangentMatrix (SectionKernel.quadricSection (0:ℚ) 0)
  let V : Matrix (Fin 20) (Fin 2) ℚ := quadricBasisColumns 11 10
  let C₀ : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![-1,-2]
  have he : quadricAugment T quadricSectionDirections =
      quadricAugment T V * fromBlocks 1 0 0 C₀ := by
    unfold quadricAugment
    rw [fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add,
      quadricSectionDirections_basis,
      Matrix.submatrix_mul V C₀ quadricAugmentIndex id id Function.bijective_id,Matrix.submatrix_id_id]
  have hp : (p₀:ℚ) = (quadricAugment T V).det := by
    unfold p₀ basePoint
    rw [quadricAugmentedPolynomial_eval]
    change Int.castRingHom ℚ _ = _
    rw [RingHom.map_det]
    change ((quadricAugment _ _).map (Int.castRingHom ℚ)).det = _
    rw [quadricAugment_map,quadricTangentMatrix_map,quadricBasisColumns_map,
      quadricSection_map,map_zero]
  apply (Int.cast_injective (α:=ℚ))
  rw [section_cast,Int.cast_mul,hp,he,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,
    show C₀ = _ from rfl,det_diagonal,Fin.prod_univ_two]
  norm_num

theorem p₀_ne : p₀ ≠ 0 := by
  intro h
  exact section_nonzero (by rw [section_eq,h,zero_mul])

theorem q₀_eq : q₀ * 2 = 331776 * 191102976 := by
  have h := wedge basePoint quadricSectionDirections
  rw [Int.cast_id,Int.cast_id] at h
  change q₀ * sectionDet =
    p₀ * (invariantJacobian quadricDeltaStarInvariantPair (SectionKernel.quadricSection (0:ℤ) 0) *
      quadricSectionDirections).det at h
  rw [quadricSection_invariantJacobian,det_diagonal,Fin.prod_univ_two,section_eq,
    mul_left_comm q₀] at h
  exact mul_left_cancel₀ p₀_ne h

theorem q₀_ne : q₀ ≠ 0 := by
  intro h
  have := q₀_eq
  rw [h] at this
  norm_num at this

/-- The determinant of the quotient action in the integral invariant coordinates. -/
def rawJacobian : ℚ := (p₀:ℚ) / q₀ / 4

/-- The determinant of the quotient action in coordinates in which the
chosen section has invariant pair (A,B). -/
def sectionJacobian : ℚ := (sectionDet:ℚ) / 4

theorem rawJacobian_ne : rawJacobian ≠ 0 :=
  div_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr p₀_ne) (Int.cast_ne_zero.mpr q₀_ne))
    (by norm_num)

theorem sectionJacobian_ne : sectionJacobian ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr section_nonzero) (by norm_num)

theorem sectionJacobian_eq :
    sectionJacobian = rawJacobian * (331776 * 191102976) := by
  rw [sectionJacobian,rawJacobian,section_eq,Int.cast_mul]
  have h := congrArg (Int.castRingHom ℚ) q₀_eq
  simp only [map_mul,map_ofNat,Int.coe_castRingHom] at h
  rw [← h]
  have hq : (q₀:ℚ) ≠ 0 := Int.cast_ne_zero.mpr q₀_ne
  field_simp
  norm_num

variable {k : Type} [Field k] [CharZero k]

def jac (x : Fin 20 → k) : Matrix (Fin 2) (Fin 20) k :=
  diagonal ![(331776:k)⁻¹,(191102976:k)⁻¹] * invariantJacobian quadricDeltaStarInvariantPair x

theorem jac_raw (x : Fin 20 → k) (U : Matrix (Fin 20) (Fin 2) k) :
    (quadricAugment (quotientTangent x) U).det =
      (rawJacobian:k) * (invariantJacobian quadricDeltaStarInvariantPair x * U).det := by
  have he := wedge x U
  rw [augment_det] at he
  have hq : (q₀:k) ≠ 0 := Int.cast_ne_zero.mpr q₀_ne
  rw [rawJacobian,Rat.cast_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Rat.cast_ofNat]
  field_simp
  linear_combination he

theorem jac_det (x : Fin 20 → k) (U : Matrix (Fin 20) (Fin 2) k) :
    (quadricAugment (quotientTangent x) U).det =
      (sectionJacobian:k) * (jac x * U).det := by
  rw [jac_raw,sectionJacobian_eq,jac,Matrix.mul_assoc,det_mul,det_diagonal,Fin.prod_univ_two]
  simp only [Rat.cast_mul,Rat.cast_ofNat,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp

theorem section_rightInverse (A B : k) :
    jac (SectionKernel.quadricSection A B) * (quadricSectionDirections (R:=k)) = 1 := by
  rw [jac,Matrix.mul_assoc,quadricSection_invariantJacobian,diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply,Matrix.one_apply]

theorem jac_of_rightInverse (x : Fin 20 → k) (U : Matrix (Fin 20) (Fin 2) k)
    (hU : jac x * U = 1) :
    (quadricAugment (quotientTangent x) U).det = (sectionJacobian:k) := by
  rw [jac_det,hU,det_one,mul_one]

theorem jac_section (A B : k) :
    (quadricAugment (quotientTangent (SectionKernel.quadricSection A B)) quadricSectionDirections).det =
      (sectionJacobian:k) :=
  jac_of_rightInverse _ _ (section_rightInverse A B)

theorem jac_nonzero (x : Fin 20 → k) (U : Matrix (Fin 20) (Fin 2) k)
    (hU : jac x * U = 1) :
    (quadricAugment (quotientTangent x) U).det ≠ 0 := by
  rw [jac_of_rightInverse x U hU]
  exact Rat.cast_ne_zero.mpr sectionJacobian_ne

end SelmerRank.QuadricWeilCalibration
