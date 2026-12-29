import SelmerRank.PfaffianInvariantTangent
import SelmerRank.PfaffianPairNormalization
import SelmerRank.InvariantTangentWedge

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionDirections : Matrix (Fin 50) (Fin 2) R :=
  fun i j=>if j=0 then if i=10 then -1 else 0 else if i=0 then -1 else 0

theorem pfaffianSectionDirections_apply (i : Fin 50) (j : Fin 2) :
    pfaffianSectionDirections (R:=R) i j =
      if j=0 then if i=10 then -1 else 0 else if i=0 then -1 else 0 := by
  rfl

theorem pfaffianSectionDirections_mulVec (u : Fin 2→R) (i : Fin 50) :
    (pfaffianSectionDirections *ᵥ u) i =
      if i=10 then -u 0 else if i=0 then -u 1 else 0 := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp only [pfaffianSectionDirections_apply,show (1:Fin 2)≠0 by decide,ite_false]
  by_cases hi : i=10 <;> simp [hi,ite_mul]

theorem pfaffianSection_dual (A B : R) (u : Fin 2→R) :
    dualVector (SectionKernel.pfaffianSection A B) (pfaffianSectionDirections *ᵥ u) =
      SectionKernel.pfaffianSection (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)) := by
  funext i
  rw [←inl_fst_add_inr_snd_eq (dualVector (SectionKernel.pfaffianSection A B) (pfaffianSectionDirections *ᵥ u) i)]
  change (inl (SectionKernel.pfaffianSection A B i)+inr ((pfaffianSectionDirections *ᵥ u) i) : TrivSqZeroExt R R)=_
  rw [pfaffianSectionDirections_mulVec]
  fin_cases i <;> simp [SectionKernel.pfaffianSection,inl_neg] <;> abel

theorem pfaffianSection_invariantJacobian (hD : FisherPfaffianDiscriminantInput)
    (N : PfaffianNormalizedPair) (A B : R) :
    invariantJacobian (pfaffianActualInvariantPair hD N) (SectionKernel.pfaffianSection A B) *
      pfaffianSectionDirections (R:=R) = Matrix.diagonal (![1296,46656] : Fin 2→R) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  rw [←mulVec_mulVec]
  have he := invariantJacobian_dual (pfaffianActualInvariantPair hD N) (SectionKernel.pfaffianSection A B)
    (pfaffianSectionDirections *ᵥ u)
  have hv := pfaffianActualInvariantPair_section hD N (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1))
  rw [pfaffianSection_dual] at he
  have hnum (c : ℕ) (x y : R) :
      ((c:TrivSqZeroExt R R)*(inl x+inr y)).snd=(c:R)*y := by
    rw [←show (inl (c:R) : TrivSqZeroExt R R)=(c:TrivSqZeroExt R R) from map_natCast (inlHom R R) c,
      mul_add,←inl_mul,inl_mul_inr,snd_add,snd_inl,snd_inr,zero_add,smul_eq_mul]
  funext i
  fin_cases i
  · rw [mulVec_diagonal]
    calc
      _ = ((pfaffianActualInvariantPair hD N).evalA
          (SectionKernel.pfaffianSection (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)))).snd := he.1.symm
      _ = ((1296:TrivSqZeroExt R R)*(inl A+inr (u 0))).snd :=
        congrArg (fun d : TrivSqZeroExt R R=>d.snd) hv.1
      _ = _ := hnum 1296 A (u 0)
  · rw [mulVec_diagonal]
    calc
      _ = ((pfaffianActualInvariantPair hD N).evalB
          (SectionKernel.pfaffianSection (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)))).snd := he.2.symm
      _ = ((46656:TrivSqZeroExt R R)*(inl B+inr (u 1))).snd :=
        congrArg (fun d : TrivSqZeroExt R R=>d.snd) hv.2
      _ = _ := hnum 46656 B (u 1)


def pfaffianAugmentIndex : Fin 48⊕Fin 2 ≃ Fin 50 :=
  Equiv.ofBijective (Sum.elim pfaffianSectionProjection ![10,0]) (by decide)

def pfaffianAugment (T : Matrix (Fin 50) (Fin 48) R) (U : Matrix (Fin 50) (Fin 2) R) :
    Matrix (Fin 48⊕Fin 2) (Fin 48⊕Fin 2) R :=
  fromCols (T.submatrix pfaffianAugmentIndex id) (U.submatrix pfaffianAugmentIndex id)

theorem pfaffianAugment_section_det_ne {k : Type} [Field k] (A B : k) (hu : (30:k)≠0) :
    (pfaffianAugment (pfaffianTangentMatrix (SectionKernel.pfaffianSection A B)) pfaffianSectionDirections).det≠0 := by
  let T := pfaffianTangentMatrix (SectionKernel.pfaffianSection A B)
  let U : Matrix (Fin 50) (Fin 2) k := pfaffianSectionDirections
  let M := pfaffianAugment T U
  have hm : M=fromBlocks (T.submatrix pfaffianSectionProjection id) 0
      (T.submatrix ![10,0] id) (diagonal ![-1,-1]) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change pfaffianSectionDirections (R:=k) (pfaffianSectionProjection i) j=0
        rw [pfaffianSectionDirections_apply]
        fin_cases j <;> fin_cases i <;> simp [pfaffianSectionProjection]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change pfaffianSectionDirections (R:=k) (![10,0] i) j=diagonal ![-1,-1] i j
        rw [pfaffianSectionDirections_apply]
        fin_cases i <;> fin_cases j <;> simp
  have hd : (T.submatrix pfaffianSectionProjection id).det≠0 :=
    pfaffianSLChart_section_minor A B hu
  change M.det≠0
  rw [hm,det_fromBlocks_zero₁₂,det_diagonal,Fin.prod_univ_two]
  exact mul_ne_zero hd (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero))

end SelmerRank
