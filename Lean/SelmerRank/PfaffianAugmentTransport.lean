import SelmerRank.PfaffianTangentTransport
import SelmerRank.PfaffianSectionJacobian
import SelmerRank.PfaffianChartDeterminant

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

/-- Reindex the augmented matrix to the actual representation coordinate
order and apply the general complementary determinant identity. -/
theorem pfaffianAugment_transport (T : Matrix (Fin 50) (Fin 48) k)
    (D E : Matrix (Fin 2) (Fin 50) k) (U V : Matrix (Fin 50) (Fin 2) k)
    (L : Matrix (Fin 50) (Fin 50) k) (G : Matrix (Fin 48) (Fin 48) k)
    (hDT : D*T=0) (hA : (pfaffianAugment T U).det≠0)
    (hL : L.det=1) (hG : G.det=1) (hE : E*L=D) :
    (pfaffianAugment (L*T*G) V).det*(D*U).det =
      (pfaffianAugment T U).det*(E*V).det := by
  let e := pfaffianAugmentIndex
  let T' := T.submatrix e id
  let D' := D.submatrix id e
  let E' := E.submatrix id e
  let U' := U.submatrix e id
  let L' := L.submatrix e e
  let W := L⁻¹*V
  let W' := W.submatrix e id
  have hW : L*W=V := mul_nonsing_inv_cancel_left _ _ (by rw [hL]; exact isUnit_one)
  have hd : D'*T'=0 := by
    change D.submatrix id e*T.submatrix e id=_
    rw [submatrix_mul_equiv,hDT,submatrix_id_id]
  have hu : D'*U'=D*U := by
    change D.submatrix id e*U.submatrix e id=_
    rw [submatrix_mul_equiv,submatrix_id_id]
  have he : E'*L'=D' := by
    change E.submatrix id e*L.submatrix e e=_
    rw [submatrix_mul_equiv,hE]
  have hLt : L'.det=1 := by
    change (L.submatrix e e).det=_
    rw [det_submatrix_equiv_self,hL]
  have hWV : L'*W'=V.submatrix e id := by
    change L.submatrix e e*W.submatrix e id=_
    rw [submatrix_mul_equiv,hW]
  have hTG : L'*T'*G=(L*T*G).submatrix e id := by
    change L.submatrix e e*T.submatrix e id*G=_
    rw [submatrix_mul_equiv]
    have h := submatrix_mul_equiv (L*T) G e (Equiv.refl (Fin 48)) id
    simpa only [Equiv.coe_refl,submatrix_id_id] using h
  have hEV : E'*(V.submatrix e id)=E*V := by
    change E.submatrix id e*V.submatrix e id=_
    rw [submatrix_mul_equiv,submatrix_id_id]
  have h := augmentedTangent_transport T' D' U' W' L' G E' hd hA hLt hG he
  rw [hTG,hWV,hu,hEV] at h
  exact h

theorem pfaffianSection_chart_wedge (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N : PfaffianNormalizedPair) (A B : k) (t : Fin 48→k) (V : Matrix (Fin 50) (Fin 2) k)
    (hu : (30:k)≠0) :
    let a := SectionKernel.pfaffianSection A B
    let b := fun i=>eval t (pfaffianSLChart a i)
    (pfaffianAugment (pfaffianTangentMatrix b) V).det*((1296:k)*46656) =
      (pfaffianAugment (pfaffianTangentMatrix a) pfaffianSectionDirections).det*
        (invariantJacobian (pfaffianActualInvariantPair hD N) b*V).det := by
  dsimp only
  let a := SectionKernel.pfaffianSection A B
  let g := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j)))
  let L := pfaffianActionMatrix g h
  let b := L *ᵥ a
  let G := pfaffianAdjointMatrix g g⁻¹ h h⁻¹
  have hb : (fun i=>eval t (pfaffianSLChart a i))=b := pfaffianSLChart_action_matrix a t
  rw [hb]
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  have hgg : g⁻¹*g=1 := nonsing_inv_mul _ (by rw [hg]; exact isUnit_one)
  have hhh : h⁻¹*h=1 := nonsing_inv_mul _ (by rw [hh]; exact isUnit_one)
  have hg' : g⁻¹.det=1 := by
    have he := congrArg Matrix.det hgg
    rwa [det_mul,hg,mul_one,det_one] at he
  have hh' : h⁻¹.det=1 := by
    have he := congrArg Matrix.det hhh
    rwa [det_mul,hh,mul_one,det_one] at he
  have h₂ : (2:k)≠0 := fun he=>hu (by rw [show (30:k)=15*2 by ring,he,mul_zero])
  have hT : pfaffianTangentMatrix b=L*pfaffianTangentMatrix a*G :=
    pfaffianTangentMatrix_transport h₂ a g g⁻¹ h h⁻¹ hgg hhh
  rw [hT]
  have hL : L.det=1 := pfaffianActionChart_det h₂ t
  have hG : G.det=1 := pfaffianAdjointMatrix_det _ _ _ _ hgg hhh hg hg' hh hh'
  have he := pfaffianAugment_transport (pfaffianTangentMatrix a)
    (invariantJacobian (pfaffianActualInvariantPair hD N) a) (invariantJacobian (pfaffianActualInvariantPair hD N) b)
    pfaffianSectionDirections V L G (pfaffianInvariantJacobian_tangent hInv hD N a)
    (pfaffianAugment_section_det_ne A B hu) hL hG (pfaffianInvariantJacobian_transport hInv hD N a t)
  rw [pfaffianSection_invariantJacobian hD N A B,det_diagonal,Fin.prod_univ_two] at he
  exact he

end SelmerRank
