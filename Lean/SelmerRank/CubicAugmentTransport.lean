import SelmerRank.CubicTangentTransport
import SelmerRank.CubicChartDeterminant
import SelmerRank.CubicSectionJacobian

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical BigOperators NumberField

namespace SelmerRank
variable {k : Type} [Field k]

/-- Reindex the augmented matrix to the actual representation coordinate
order and apply the general complementary determinant identity. -/
theorem cubicAugment_transport (T : Matrix (Fin 10) (Fin 8) k)
    (D E : Matrix (Fin 2) (Fin 10) k) (U V : Matrix (Fin 10) (Fin 2) k)
    (L : Matrix (Fin 10) (Fin 10) k) (G : Matrix (Fin 8) (Fin 8) k)
    (hDT : D*T=0) (hA : (cubicAugment T U).det≠0)
    (hL : L.det=1) (hG : G.det=1) (hE : E*L=D) :
    (cubicAugment (L*T*G) V).det*(D*U).det =
      (cubicAugment T U).det*(E*V).det := by
  let e := cubicAugmentIndex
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
    have h := submatrix_mul_equiv (L*T) G e (Equiv.refl (Fin 8)) id
    simpa only [Equiv.coe_refl,submatrix_id_id] using h
  have hEV : E'*(V.submatrix e id)=E*V := by
    change E.submatrix id e*V.submatrix e id=_
    rw [submatrix_mul_equiv,submatrix_id_id]
  have h := augmentedTangent_transport T' D' U' W' L' G E' hd hA hLt hG he
  rw [hTG,hWV,hu,hEV] at h
  exact h

variable {K : Type} [Field K] [NumberField K]

theorem cubicSection_chart_wedge (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (A B : k) (t : Fin 8→k) (V : Matrix (Fin 10) (Fin 2) k)
    (h₂ : (2:k)≠0) (h₃ : (3:k)≠0) :
    let a := cubicWeierstrassCoordinates A B
    let b := fun i=>eval t (cubicSLChart a i)
    (cubicAugment (cubicTangentMatrix b) V).det*((1296:k)*46656) =
      (cubicAugment (cubicTangentMatrix a) cubicSectionDirections).det*
        (invariantJacobian ternaryCubicExplicitInvariantPair b*V).det := by
  dsimp only
  let a := cubicWeierstrassCoordinates A B
  let g := slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun j=>t (cubicChartIndex j))
  let L := cubicActionMatrix g
  let b := L *ᵥ a
  let G := cubicAdjointMatrix g g⁻¹
  have hb : (fun i=>eval t (cubicSLChart a i))=b := cubicSLChart_action_matrix a t
  rw [hb]
  have hg : g.det=1 := slChart_det _ _
  have hgg : g⁻¹*g=1 := nonsing_inv_mul _ (by rw [hg]; exact isUnit_one)
  have hg' : g⁻¹.det=1 := by
    have he := congrArg Matrix.det hgg
    rwa [det_mul,hg,mul_one,det_one] at he
  have hT : cubicTangentMatrix b=L*cubicTangentMatrix a*G :=
    cubicTangentMatrix_transport a g g⁻¹ hgg
  rw [hT]
  have hL : L.det=1 := cubicActionChart_det t
  have hG : G.det=1 := cubicAdjointMatrix_det _ _ hgg hg hg'
  have he := cubicAugment_transport (cubicTangentMatrix a)
    (invariantJacobian ternaryCubicExplicitInvariantPair a) (invariantJacobian ternaryCubicExplicitInvariantPair b)
    cubicSectionDirections V L G (cubicInvariantJacobian_tangent v hInv a)
    (cubicAugment_section_det_ne A B h₂ h₃) hL hG (cubicInvariantJacobian_transport v hInv a t)
  rw [cubicSection_invariantJacobian A B,det_diagonal,Fin.prod_univ_two] at he
  exact he

end SelmerRank
