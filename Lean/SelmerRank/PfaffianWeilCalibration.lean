import SelmerRank.HigherWeilWedge
import SelmerRank.PfaffianWeilTangent
import SelmerRank.PfaffianWedgeIdentity
import SelmerRank.PfaffianWeilSectionDet
import SelmerRank.HigherWeilLocalCharts

/-! Calibration of the level-five quotient tangent against the two
invariants. The same nonzero rational number works at every place. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
set_option Elab.async false
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank.PfaffianWeilCalibration
open HigherWeilWedge PfaffianWeilTangent

variable {R S : Type} [CommRing R] [CommRing S]

theorem augmented_map (f : R →+* S) (i j : Fin 50) :
    MvPolynomial.map f (pfaffianAugmentedPolynomial i j) = pfaffianAugmentedPolynomial i j := by
  unfold pfaffianAugmentedPolynomial
  rw [RingHom.map_det]
  change ((pfaffianAugment _ _).map (MvPolynomial.map f)).det = _
  rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianBasisColumns_map]
  simp only [map_X]

variable (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

theorem minor_map (f : R →+* S) (i j : Fin 50) :
    MvPolynomial.map f (pfaffianInvariantMinorPolynomial hD N₀ i j) = pfaffianInvariantMinorPolynomial hD N₀ i j := by
  simp only [pfaffianInvariantMinorPolynomial,map_sub,map_mul,← pderiv_map,MvPolynomial.map_map]
  rw [show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

def basePoint : Fin 50 → ℤ := SectionKernel.pfaffianSection 0 0
def p₀ := eval basePoint (pfaffianAugmentedPolynomial 10 0)
def q₀ := eval basePoint (pfaffianInvariantMinorPolynomial hD N₀ 10 0)

theorem cross (hInv : FisherPfaffianRelativeInvariantInput) (i j : Fin 50) :
    C (q₀ hD N₀) * pfaffianAugmentedPolynomial i j = C p₀ * pfaffianInvariantMinorPolynomial hD N₀ i j := by
  obtain ⟨N,hN⟩ := pfaffian_wedge_identity hInv hD N₀
  refine HigherWeilWedge.lift (fun t : Fin 50 × Fin 50 => pfaffianAugmentedPolynomial t.1 t.2)
    (fun t => pfaffianInvariantMinorPolynomial hD N₀ t.1 t.2) (10,0) basePoint (max N 46656) ?_ (i,j)
  intro p hp h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn,hp'⟩ := max_lt_iff.mp h
  have h₁ : (30:ZMod p) ≠ 0 := by
    simpa using zmod_ne (a:=30) (p:=p) (by decide) (by omega)
  have h₂ : (1296:ZMod p) ≠ 0 := by
    simpa using zmod_ne (a:=1296) (p:=p) (by decide) (by omega)
  have h₃ : (46656:ZMod p) ≠ 0 := by
    simpa using zmod_ne (a:=46656) (p:=p) (by decide) hp'
  obtain ⟨c,_,hc⟩ := hN h₁ h₂ h₃ (by rw [ZMod.card]; exact hn)
  refine ⟨c,fun t => ?_⟩
  rw [augmented_map,minor_map hD N₀,hc]

theorem wedge (hInv : FisherPfaffianRelativeInvariantInput) (x : Fin 50 → R) (U : Matrix (Fin 50) (Fin 2) R) :
    (q₀ hD N₀:R) * (pfaffianAugment (pfaffianTangentMatrix x) U).det =
      (p₀:R) * (invariantJacobian (pfaffianActualInvariantPair hD N₀) x * U).det := by
  apply HigherWeilWedge.columns pfaffianAugmentIndex (pfaffianTangentMatrix x)
    (invariantJacobian (pfaffianActualInvariantPair hD N₀) x) U (q₀ hD N₀) p₀
  intro i j
  have h := congrArg (MvPolynomial.map (Int.castRingHom R)) (cross hD N₀ hInv i j)
  rw [map_mul,map_mul,map_C,map_C,augmented_map,minor_map hD N₀] at h
  have he := congrArg (eval x) h
  rw [map_mul,map_mul,eval_C,eval_C,pfaffianAugmentedPolynomial_eval,
    pfaffianInvariantMinorPolynomial_eval] at he
  exact he


def det₀ : ℤ :=
  (pfaffianAugment (pfaffianTangentMatrix basePoint) pfaffianSectionDirections).det

theorem section_cast :
    (det₀ : R) =
      (pfaffianAugment (pfaffianTangentMatrix (SectionKernel.pfaffianSection (0:R) 0))
        pfaffianSectionDirections).det := by
  change Int.castRingHom R _ = _
  unfold det₀ basePoint
  rw [RingHom.map_det]
  change ((pfaffianAugment _ _).map (Int.castRingHom R)).det = _
  rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianSectionDirections_map,
    pfaffianSection_map,map_zero]

theorem section_nonzero : det₀ ≠ 0 := by
  intro h
  have hd := pfaffianAugment_section_det_ne (0:ℚ) 0 (by norm_num)
  rw [← section_cast,h,Int.cast_zero] at hd
  exact hd rfl

theorem section_eq : det₀ = p₀ * 1 := by
  let T := pfaffianTangentMatrix (SectionKernel.pfaffianSection (0:ℚ) 0)
  let V : Matrix (Fin 50) (Fin 2) ℚ := pfaffianBasisColumns 10 0
  let C₀ : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![-1,-1]
  have he : pfaffianAugment T pfaffianSectionDirections =
      pfaffianAugment T V * fromBlocks 1 0 0 C₀ := by
    unfold pfaffianAugment
    rw [fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,add_zero,zero_add,
      pfaffianSectionDirections_basis,
      Matrix.submatrix_mul V C₀ pfaffianAugmentIndex id id Function.bijective_id,Matrix.submatrix_id_id]
  have hp : (p₀:ℚ) = (pfaffianAugment T V).det := by
    unfold p₀ basePoint
    rw [pfaffianAugmentedPolynomial_eval]
    change Int.castRingHom ℚ _ = _
    rw [RingHom.map_det]
    change ((pfaffianAugment _ _).map (Int.castRingHom ℚ)).det = _
    rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianBasisColumns_map,
      pfaffianSection_map,map_zero]
  apply (Int.cast_injective (α:=ℚ))
  rw [section_cast,Int.cast_mul,hp,he,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,
    show C₀ = _ from rfl,det_diagonal,Fin.prod_univ_two]
  norm_num

theorem p₀_ne : p₀ ≠ 0 := by
  intro h
  exact section_nonzero (by rw [section_eq,h,zero_mul])

variable (hInv : FisherPfaffianRelativeInvariantInput)
include hInv in
theorem q₀_eq : (q₀ hD N₀) * 1 = 1296 * 46656 := by
  have h := wedge hD N₀ hInv basePoint pfaffianSectionDirections
  rw [Int.cast_id,Int.cast_id] at h
  change (q₀ hD N₀) * det₀ =
    p₀ * (invariantJacobian (pfaffianActualInvariantPair hD N₀) (SectionKernel.pfaffianSection (0:ℤ) 0) *
      pfaffianSectionDirections).det at h
  rw [pfaffianSection_invariantJacobian hD N₀,det_diagonal,Fin.prod_univ_two,section_eq,
    mul_left_comm (q₀ hD N₀)] at h
  exact mul_left_cancel₀ p₀_ne h

include hInv in
theorem q₀_ne : (q₀ hD N₀) ≠ 0 := by
  intro h
  have := q₀_eq hD N₀ hInv
  rw [h] at this
  norm_num at this

/-- The determinant of the quotient action in the integral invariant coordinates. -/
def rawJacobian : ℚ := (p₀:ℚ) / (q₀ hD N₀) / 5

/-- The determinant of the quotient action in coordinates in which the
chosen section has invariant pair (A,B). -/
def sectionJacobian : ℚ := (det₀:ℚ) / 5

include hInv in
theorem rawJacobian_ne : rawJacobian hD N₀ ≠ 0 :=
  div_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr p₀_ne) (Int.cast_ne_zero.mpr (q₀_ne hD N₀ hInv)))
    (by norm_num)

theorem sectionJacobian_identical : sectionJacobian = PfaffianWeilSection.sectionJacobian := by
  rw [sectionJacobian,PfaffianWeilSection.sectionJacobian,section_cast]
  rfl

theorem sectionJacobian_ne : sectionJacobian ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr section_nonzero) (by norm_num)

include hInv in
theorem sectionJacobian_eq :
    sectionJacobian = rawJacobian hD N₀ * (1296 * 46656) := by
  rw [sectionJacobian,rawJacobian,section_eq,Int.cast_mul]
  have h := congrArg (Int.castRingHom ℚ) (q₀_eq hD N₀ hInv)
  simp only [map_mul,map_one,map_ofNat,Int.coe_castRingHom] at h
  rw [← h]
  have hq : ((q₀ hD N₀):ℚ) ≠ 0 := Int.cast_ne_zero.mpr (q₀_ne hD N₀ hInv)
  field_simp
  norm_num

variable {k : Type} [Field k] [CharZero k]

def jac (x : Fin 50 → k) : Matrix (Fin 2) (Fin 50) k :=
  diagonal ![(1296:k)⁻¹,(46656:k)⁻¹] * invariantJacobian (pfaffianActualInvariantPair hD N₀) x

include hInv in
theorem jac_raw (x : Fin 50 → k) (U : Matrix (Fin 50) (Fin 2) k) :
    (pfaffianAugment (quotientTangent x) U).det =
      (rawJacobian hD N₀:k) * (invariantJacobian (pfaffianActualInvariantPair hD N₀) x * U).det := by
  have he := wedge hD N₀ hInv x U
  rw [augment_det] at he
  have hq : ((q₀ hD N₀):k) ≠ 0 := Int.cast_ne_zero.mpr (q₀_ne hD N₀ hInv)
  rw [rawJacobian,Rat.cast_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Rat.cast_ofNat]
  field_simp
  linear_combination he

include hInv in
theorem jac_det (x : Fin 50 → k) (U : Matrix (Fin 50) (Fin 2) k) :
    (pfaffianAugment (quotientTangent x) U).det =
      (sectionJacobian:k) * (jac hD N₀ x * U).det := by
  rw [jac_raw hD N₀ hInv,sectionJacobian_eq hD N₀ hInv,jac,Matrix.mul_assoc,det_mul,det_diagonal,Fin.prod_univ_two]
  simp only [Rat.cast_mul,Rat.cast_ofNat,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp

theorem section_rightInverse (A B : k) :
    jac hD N₀ (SectionKernel.pfaffianSection A B) * (pfaffianSectionDirections (R:=k)) = 1 := by
  rw [jac,Matrix.mul_assoc,pfaffianSection_invariantJacobian hD N₀,diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply,Matrix.one_apply]

include hInv in
theorem jac_of_rightInverse (x : Fin 50 → k) (U : Matrix (Fin 50) (Fin 2) k)
    (hU : jac hD N₀ x * U = 1) :
    (pfaffianAugment (quotientTangent x) U).det = (sectionJacobian:k) := by
  rw [jac_det hD N₀ hInv,hU,det_one,mul_one]

include hInv in
theorem five_chart {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (g : PfaffianWeilGroup.GroupFive (LocalField v))
    (σ : (Fin 2 → LocalField v) → Fin 50 → LocalField v) (z : Fin 2 → LocalField v)
    (L : (Fin 2 → LocalField v) →L[LocalField v] (Fin 50 → LocalField v))
    (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin 50) (Fin 2) (LocalField v)) (hU : ∀ u, L u = U *ᵥ u)
    (hj : letI : CharZero (LocalField v) :=
      charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
      jac hD N₀ (σ z) * U = 1) :
    HigherWeilPatchVolume.Around v (PfaffianLocalHaar.groupHaar v)
      (HigherWeilPatchVolume.orbit (WeilPairAction.five (LocalField v)).act σ)
      (sectionJacobian : LocalField v) g z := by
  let : CharZero (LocalField v) :=
    charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  have hc := jac_of_rightInverse hD N₀ hInv _ U hj
  have h₀ : (sectionJacobian : LocalField v) ≠ 0 := Rat.cast_ne_zero.mpr sectionJacobian_ne
  have he := HigherWeilLocalCharts.five_chart v g σ z L hL U hU
    ((augment_det _ _).trans (congrArg (fun a => 5*a) hc))
    (mul_ne_zero (by norm_num) h₀)
  rwa [mul_div_cancel_left₀ _ (by norm_num : (5 : LocalField v) ≠ 0)] at he

end SelmerRank.PfaffianWeilCalibration
