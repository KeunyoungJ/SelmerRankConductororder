import SelmerRank.QuadricTangentTransport
import SelmerRank.QuadricSectionJacobian

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

/-- Reindex the augmented matrix to the actual representation coordinate
order and apply the general complementary determinant identity. -/
theorem quadricAugment_transport (T : Matrix (Fin 20) (Fin 18) k)
    (D E : Matrix (Fin 2) (Fin 20) k) (U V : Matrix (Fin 20) (Fin 2) k)
    (L : Matrix (Fin 20) (Fin 20) k) (G : Matrix (Fin 18) (Fin 18) k)
    (hDT : D*T=0) (hA : (quadricAugment T U).det≠0)
    (hL : L.det=1) (hG : G.det=1) (hE : E*L=D) :
    (quadricAugment (L*T*G) V).det*(D*U).det =
      (quadricAugment T U).det*(E*V).det := by
  let e := quadricAugmentIndex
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
    have h := submatrix_mul_equiv (L*T) G e (Equiv.refl (Fin 18)) id
    simpa only [Equiv.coe_refl,submatrix_id_id] using h
  have hEV : E'*(V.submatrix e id)=E*V := by
    change E.submatrix id e*V.submatrix e id=_
    rw [submatrix_mul_equiv,submatrix_id_id]
  have h := augmentedTangent_transport T' D' U' W' L' G E' hd hA hLt hG he
  rw [hTG,hWV,hu,hEV] at h
  exact h

theorem quadricSection_chart_wedge (A B : k) (t : Fin 18→k) (V : Matrix (Fin 20) (Fin 2) k)
    (hu : (24:k)≠0) :
    let a := SectionKernel.quadricSection A B
    let b := fun i=>eval t (quadricSLChart a i)
    (quadricAugment (quadricTangentMatrix b) V).det*((331776:k)*191102976) =
      (quadricAugment (quadricTangentMatrix a) quadricSectionDirections).det*
        (invariantJacobian quadricDeltaStarInvariantPair b*V).det := by
  dsimp only
  let a := SectionKernel.quadricSection A B
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList (fun j=>t (quadricChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList (fun j=>t (quadricChartIndex (Sum.inr j)))
  let L := quadricActionMatrix g h
  let b := L *ᵥ a
  let G := quadricAdjointMatrix g g⁻¹ h h⁻¹
  have hb : (fun i=>eval t (quadricSLChart a i))=b := quadricSLChart_action_matrix a t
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
  have hT : quadricTangentMatrix b=L*quadricTangentMatrix a*G :=
    quadricTangentMatrix_transport a g g⁻¹ h h⁻¹ hgg hhh
  rw [hT]
  have hL : L.det=1 := quadricActionChart_det t
  have hG : G.det=1 := quadricAdjointMatrix_det _ _ _ _ hgg hhh hg hg' hh hh'
  have he := quadricAugment_transport (quadricTangentMatrix a)
    (invariantJacobian quadricDeltaStarInvariantPair a) (invariantJacobian quadricDeltaStarInvariantPair b)
    quadricSectionDirections V L G (quadricInvariantJacobian_tangent a)
    (quadricAugment_section_det_ne A B hu) hL hG (quadricInvariantJacobian_transport a t)
  rw [quadricSection_invariantJacobian A B,det_diagonal,Fin.prod_univ_two] at he
  exact he

end SelmerRank
