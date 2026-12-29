import SelmerRank.PfaffianPairInvariant
import SelmerRank.RationalWeightedInvariant
import SelmerRank.PfaffianSectionDiscriminant

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

def pfaffianScalarTwo : Matrix (Fin 5) (Fin 5) ℚ := Matrix.diagonal (fun _=>2)

theorem pfaffianScalarTwo_character : pfaffianMatrixCharacter pfaffianScalarTwo 1=2^5 := by
  norm_num [pfaffianMatrixCharacter,pfaffianScalarTwo,det_diagonal,Fin.prod_univ_succ]

theorem pfaffianScalarTwo_action (a : Fin 50→ℚ) :
    pfaffianActionMatrix pfaffianScalarTwo 1 *ᵥ a=fun i=>2*a i := by
  rw [pfaffianActionMatrix_field]
  funext i
  unfold pfaffianScalarTwo
  rw [←Matrix.diagonal_one,pfaffianVectorTransform_diagonal]
  simp

theorem pfaffianPair_homogeneous (hInv : FisherPfaffianRelativeInvariantInput)
    (hDisc : FisherPfaffianDiscriminantInput)
    (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ) (hs : s=1∨s= -1)
    (hrel : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial) :
    c4.IsHomogeneous 20 ∧ c6.IsHomogeneous 30 := by
  have he (a : Fin 50→ℚ) := pfaffianPair_relative hInv hDisc c4 c6 s hs hrel a pfaffianScalarTwo 1
  constructor
  · apply weightedHomogeneous_of_rational_scale c4 (fun _=>1) 20
    intro a
    have h := (he a).1
    rw [pfaffianScalarTwo_action,pfaffianScalarTwo_character,←pow_mul] at h
    simpa [pfaffianInvariantEval] using h
  · apply weightedHomogeneous_of_rational_scale c6 (fun _=>1) 30
    intro a
    have h := (he a).2
    rw [pfaffianScalarTwo_action,pfaffianScalarTwo_character,←pow_mul] at h
    simpa [pfaffianInvariantEval] using h

def pfaffianSectionTorusG : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![1/2,1/8,1/16,1/32,1/64]

def pfaffianSectionTorusH : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.diagonal ![16,8,4,2,1]

theorem pfaffianSectionTorus_character :
    pfaffianMatrixCharacter pfaffianSectionTorusG pfaffianSectionTorusH=2 := by
  norm_num [pfaffianMatrixCharacter,pfaffianSectionTorusG,pfaffianSectionTorusH,det_diagonal,
    Fin.prod_univ_succ]

theorem pfaffianSectionTorus_action (A B : ℚ) :
    pfaffianActionMatrix pfaffianSectionTorusG pfaffianSectionTorusH *ᵥ
        SectionKernel.pfaffianSection A B=SectionKernel.pfaffianSection (16*A) (64*B) := by
  rw [pfaffianActionMatrix_field]
  funext i
  unfold pfaffianSectionTorusG pfaffianSectionTorusH
  rw [pfaffianVectorTransform_diagonal]
  fin_cases i <;>
    norm_num [pfaffianTorusIndex,pfaffianIndexPair,SectionKernel.pfaffianSection]

def pfaffianSectionInvariantPolynomial (P : MvPolynomial (Fin 50) ℤ) : MvPolynomial (Fin 2) ℤ :=
  pfaffianInvariantEval P (SectionKernel.pfaffianSection (X 0) (X 1))

theorem pfaffianSectionInvariantPolynomial_eval {R : Type} [CommRing R]
    (P : MvPolynomial (Fin 50) ℤ) (a : Fin 2→R) :
    eval a ((pfaffianSectionInvariantPolynomial P).map (Int.castRingHom R))=
      pfaffianInvariantEval P (SectionKernel.pfaffianSection (a 0) (a 1)) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) a
  rw [←MvPolynomial.eval₂_eq_eval_map]
  change φ (pfaffianSectionInvariantPolynomial P)=_
  unfold pfaffianSectionInvariantPolynomial
  rw [pfaffianInvariantEval_map]
  have he : (fun i=>φ (SectionKernel.pfaffianSection (X 0) (X 1) i))=
      SectionKernel.pfaffianSection (a 0) (a 1) := by
    funext i
    fin_cases i <;> simp [SectionKernel.pfaffianSection,φ]
  rw [he]

theorem pfaffianPair_section_weighted (hInv : FisherPfaffianRelativeInvariantInput)
    (hDisc : FisherPfaffianDiscriminantInput)
    (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ) (hs : s=1∨s= -1)
    (hrel : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial) :
    (pfaffianSectionInvariantPolynomial c4).IsWeightedHomogeneous ![4,6] 4 ∧
      (pfaffianSectionInvariantPolynomial c6).IsWeightedHomogeneous ![4,6] 6 := by
  have he (A B : ℚ) := pfaffianPair_relative hInv hDisc c4 c6 s hs hrel
    (SectionKernel.pfaffianSection A B) pfaffianSectionTorusG pfaffianSectionTorusH
  constructor
  · apply weightedHomogeneous_of_rational_scale _ ![4,6] 4
    intro a
    rw [pfaffianSectionInvariantPolynomial_eval,pfaffianSectionInvariantPolynomial_eval]
    have h := (he (a 0) (a 1)).1
    rw [pfaffianSectionTorus_action,pfaffianSectionTorus_character] at h
    norm_num at h ⊢
    exact h
  · apply weightedHomogeneous_of_rational_scale _ ![4,6] 6
    intro a
    rw [pfaffianSectionInvariantPolynomial_eval,pfaffianSectionInvariantPolynomial_eval]
    have h := (he (a 0) (a 1)).2
    rw [pfaffianSectionTorus_action,pfaffianSectionTorus_character] at h
    norm_num at h ⊢
    exact h

end SelmerRank
