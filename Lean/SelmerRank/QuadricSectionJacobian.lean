import SelmerRank.QuadricInvariantTangent
import SelmerRank.QuadricSectionValues
import SelmerRank.InvariantTangentWedge

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def quadricSectionDirections : Matrix (Fin 20) (Fin 2) R :=
  fun i j=>if j=0 then if i=11 then -1 else 0 else if i=10 then -2 else 0

theorem quadricSectionDirections_apply (i : Fin 20) (j : Fin 2) :
    quadricSectionDirections (R:=R) i j =
      if j=0 then if i=11 then -1 else 0 else if i=10 then -2 else 0 := by
  rfl

theorem quadricSectionDirections_mulVec (u : Fin 2→R) (i : Fin 20) :
    (quadricSectionDirections *ᵥ u) i =
      if i=11 then -u 0 else if i=10 then -2*u 1 else 0 := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp only [quadricSectionDirections_apply,show (1:Fin 2)≠0 by decide,ite_false]
  by_cases hi : i=11 <;> simp [hi,ite_mul]

theorem quadricSection_dual (A B : R) (u : Fin 2→R) :
    dualVector (SectionKernel.quadricSection A B) (quadricSectionDirections *ᵥ u) =
      SectionKernel.quadricSection (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)) := by
  have hneg : (inl (-2:R) : TrivSqZeroExt R R)=(-2:TrivSqZeroExt R R) := by
    rw [inl_neg,show (inl (2:R) : TrivSqZeroExt R R)=2 from map_ofNat (inlHom R R) 2]
  have hB : (inl (-2*B)+inr (-2*u 1) : TrivSqZeroExt R R)=
      -2*(inl B+inr (u 1)) := by
    rw [←hneg,mul_add,←inl_mul,inl_mul_inr,smul_eq_mul]
  funext i
  rw [←inl_fst_add_inr_snd_eq (dualVector (SectionKernel.quadricSection A B) (quadricSectionDirections *ᵥ u) i)]
  change (inl (SectionKernel.quadricSection A B i)+inr ((quadricSectionDirections *ᵥ u) i) : TrivSqZeroExt R R)=_
  rw [quadricSectionDirections_mulVec]
  fin_cases i <;> simp [SectionKernel.quadricSection,inl_neg] <;> first
    | simpa using hB
    | exact map_ofNat (inlHom R R) 2
    | abel

theorem quadricSection_invariantJacobian (A B : R) :
    invariantJacobian quadricDeltaStarInvariantPair (SectionKernel.quadricSection A B) *
      quadricSectionDirections (R:=R) = Matrix.diagonal (![331776,191102976] : Fin 2→R) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  rw [←mulVec_mulVec]
  have he := invariantJacobian_dual quadricDeltaStarInvariantPair (SectionKernel.quadricSection A B)
    (quadricSectionDirections *ᵥ u)
  have hv := quadricSection_invariant_values (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1))
  rw [quadricSection_dual] at he
  have hnum (c : ℕ) (x y : R) :
      ((c:TrivSqZeroExt R R)*(inl x+inr y)).snd=(c:R)*y := by
    rw [←show (inl (c:R) : TrivSqZeroExt R R)=(c:TrivSqZeroExt R R) from map_natCast (inlHom R R) c,
      mul_add,←inl_mul,inl_mul_inr,snd_add,snd_inl,snd_inr,zero_add,smul_eq_mul]
  funext i
  fin_cases i
  · rw [mulVec_diagonal]
    calc
      _ = (quadricDeltaStarInvariantPair.evalA
          (SectionKernel.quadricSection (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)))).snd := he.1.symm
      _ = ((331776:TrivSqZeroExt R R)*(inl A+inr (u 0))).snd :=
        congrArg (fun d : TrivSqZeroExt R R=>d.snd) hv.1
      _ = _ := hnum 331776 A (u 0)
  · rw [mulVec_diagonal]
    calc
      _ = (quadricDeltaStarInvariantPair.evalB
          (SectionKernel.quadricSection (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)))).snd := he.2.symm
      _ = ((191102976:TrivSqZeroExt R R)*(inl B+inr (u 1))).snd :=
        congrArg (fun d : TrivSqZeroExt R R=>d.snd) hv.2
      _ = _ := hnum 191102976 B (u 1)


def quadricAugmentIndex : Fin 18⊕Fin 2 ≃ Fin 20 :=
  Equiv.ofBijective (Sum.elim quadricSectionProjection ![11,10]) (by decide)

def quadricAugment (T : Matrix (Fin 20) (Fin 18) R) (U : Matrix (Fin 20) (Fin 2) R) :
    Matrix (Fin 18⊕Fin 2) (Fin 18⊕Fin 2) R :=
  fromCols (T.submatrix quadricAugmentIndex id) (U.submatrix quadricAugmentIndex id)

theorem quadricAugment_section_det_ne {k : Type} [Field k] (A B : k) (hu : (24:k)≠0) :
    (quadricAugment (quadricTangentMatrix (SectionKernel.quadricSection A B)) quadricSectionDirections).det≠0 := by
  let T := quadricTangentMatrix (SectionKernel.quadricSection A B)
  let U : Matrix (Fin 20) (Fin 2) k := quadricSectionDirections
  let M := quadricAugment T U
  have hm : M=fromBlocks (T.submatrix quadricSectionProjection id) 0
      (T.submatrix ![11,10] id) (diagonal ![-1,-2]) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change quadricSectionDirections (R:=k) (quadricSectionProjection i) j=0
        rw [quadricSectionDirections_apply]
        fin_cases j <;> fin_cases i <;> simp [quadricSectionProjection]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change quadricSectionDirections (R:=k) (![11,10] i) j=diagonal ![-1,-2] i j
        rw [quadricSectionDirections_apply]
        fin_cases i <;> fin_cases j <;> simp
  have hd : (T.submatrix quadricSectionProjection id).det≠0 :=
    quadricSLChart_section_minor A B hu
  have h₂ : (2:k)≠0 := fun he=>hu (by rw [show (24:k)=12*2 by ring,he,mul_zero])
  change M.det≠0
  rw [hm,det_fromBlocks_zero₁₂,det_diagonal,Fin.prod_univ_two]
  exact mul_ne_zero hd (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr h₂))

end SelmerRank
