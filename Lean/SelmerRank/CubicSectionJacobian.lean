import SelmerRank.CubicInvariantTangent
import SelmerRank.CubicSectionIdentity
import SelmerRank.InvariantTangentWedge

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicSectionDirections : Matrix (Fin 10) (Fin 2) R :=
  fun i j=>if j=0 then if i=5 then 1 else 0 else if i=9 then 1 else 0

theorem cubicSectionDirections_apply (i : Fin 10) (j : Fin 2) :
    cubicSectionDirections (R:=R) i j =
      if j=0 then if i=5 then 1 else 0 else if i=9 then 1 else 0 := by
  rfl

theorem cubicSectionDirections_mulVec (u : Fin 2→R) (i : Fin 10) :
    (cubicSectionDirections *ᵥ u) i =
      if i=5 then u 0 else if i=9 then 1*u 1 else 0 := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp only [cubicSectionDirections_apply,show (1:Fin 2)≠0 by decide,ite_false]
  by_cases hi : i=5 <;> simp [hi,ite_mul]

theorem cubicSection_dual (A B : R) (u : Fin 2→R) :
    dualVector (cubicWeierstrassCoordinates A B) (cubicSectionDirections *ᵥ u) =
      cubicWeierstrassCoordinates (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)) := by
  funext i
  rw [←inl_fst_add_inr_snd_eq (dualVector (cubicWeierstrassCoordinates A B)
    (cubicSectionDirections *ᵥ u) i)]
  change (inl (cubicWeierstrassCoordinates A B i)+inr ((cubicSectionDirections *ᵥ u) i) :
    TrivSqZeroExt R R)=_
  rw [cubicSectionDirections_mulVec]
  fin_cases i <;> simp [cubicWeierstrassCoordinates,inl_neg]

theorem cubicSection_invariantJacobian (A B : R) :
    invariantJacobian ternaryCubicExplicitInvariantPair (cubicWeierstrassCoordinates A B) *
      cubicSectionDirections (R:=R) = Matrix.diagonal (![1296,46656] : Fin 2→R) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  rw [←mulVec_mulVec]
  have he := invariantJacobian_dual ternaryCubicExplicitInvariantPair (cubicWeierstrassCoordinates A B)
    (cubicSectionDirections *ᵥ u)
  have hv := cubicSection_invariant_values (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1))
  rw [cubicSection_dual] at he
  have hnum (c : ℕ) (x y : R) :
      ((c:TrivSqZeroExt R R)*(inl x+inr y)).snd=(c:R)*y := by
    rw [←show (inl (c:R) : TrivSqZeroExt R R)=(c:TrivSqZeroExt R R) from map_natCast (inlHom R R) c,
      mul_add,←inl_mul,inl_mul_inr,snd_add,snd_inl,snd_inr,zero_add,smul_eq_mul]
  funext i
  fin_cases i
  · rw [mulVec_diagonal]
    calc
      _ = (ternaryCubicExplicitInvariantPair.evalA
          (cubicWeierstrassCoordinates (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)))).snd := he.1.symm
      _ = ((1296:TrivSqZeroExt R R)*(inl A+inr (u 0))).snd :=
        congrArg (fun d : TrivSqZeroExt R R=>d.snd) hv.1
      _ = _ := hnum 1296 A (u 0)
  · rw [mulVec_diagonal]
    calc
      _ = (ternaryCubicExplicitInvariantPair.evalB
          (cubicWeierstrassCoordinates (inl A+inr (u 0) : TrivSqZeroExt R R) (inl B+inr (u 1)))).snd := he.2.symm
      _ = ((46656:TrivSqZeroExt R R)*(inl B+inr (u 1))).snd :=
        congrArg (fun d : TrivSqZeroExt R R=>d.snd) hv.2
      _ = _ := hnum 46656 B (u 1)


def cubicAugmentIndex : Fin 8⊕Fin 2 ≃ Fin 10 :=
  Equiv.ofBijective (Sum.elim cubicWeierstrassProjection ![5,9]) (by decide)

def cubicAugment (T : Matrix (Fin 10) (Fin 8) R) (U : Matrix (Fin 10) (Fin 2) R) :
    Matrix (Fin 8⊕Fin 2) (Fin 8⊕Fin 2) R :=
  fromCols (T.submatrix cubicAugmentIndex id) (U.submatrix cubicAugmentIndex id)

theorem cubicAugment_section_det_ne {k : Type} [Field k] (A B : k) (h₂ : (2:k)≠0) (h₃ : (3:k)≠0) :
    (cubicAugment (cubicTangentMatrix (cubicWeierstrassCoordinates A B)) cubicSectionDirections).det≠0 := by
  let T := cubicTangentMatrix (cubicWeierstrassCoordinates A B)
  let U : Matrix (Fin 10) (Fin 2) k := cubicSectionDirections
  let M := cubicAugment T U
  have hm : M=fromBlocks (T.submatrix cubicWeierstrassProjection id) 0
      (T.submatrix ![5,9] id) ((1 : Matrix (Fin 2) (Fin 2) k)) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change cubicSectionDirections (R:=k) (cubicWeierstrassProjection i) j=0
        rw [cubicSectionDirections_apply]
        fin_cases j <;> fin_cases i <;> simp [cubicWeierstrassProjection]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change cubicSectionDirections (R:=k) (![5,9] i) j=(1 : Matrix (Fin 2) (Fin 2) k) i j
        rw [cubicSectionDirections_apply]
        fin_cases i <;> fin_cases j <;> simp
  have hd : (T.submatrix cubicWeierstrassProjection id).det≠0 :=
    cubicSLChart_weierstrass_minor h₂ h₃ A B
  change M.det≠0
  rw [hm,det_fromBlocks_zero₁₂,det_one,mul_one]
  exact hd

end SelmerRank
