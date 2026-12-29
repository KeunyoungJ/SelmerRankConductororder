import SelmerRank.QuarticProjectiveAction
import SelmerRank.QuarticTrivialStabilizer

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite MulAction
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

theorem quarticGeometricStabilizer_embedding (f : BinaryQuartic F) (hf : f.nonsingular) :
    ∃ A B : AlgebraicClosure F,(trivialQuartic A B).nonsingular ∧
      ∃ e : stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f →*
        stabilizer (PGL(Fin 2,AlgebraicClosure F))ᵐᵒᵖ (trivialQuartic A B),Function.Injective e := by
  let L := AlgebraicClosure F
  let j := algebraMap F L
  let f' := f.map j
  have hnf : f'.nonsingular := (BinaryQuartic.map_nonsingular _ j).mpr hf
  obtain ⟨t,ht⟩ := f'.exists_geometric_normalization hnf
  let A := f'.normalizedA
  let B := f'.normalizedB
  let p := trivialQuartic A B
  have hp : p.nonsingular := by
    change (trivialQuartic f'.normalizedA f'.normalizedB).nonsingular
    rw [←ht]
    exact (f'.normalized_transform t.val t.det_ne_zero).2.2.mpr hnf
  let S := stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f
  let g (s : S) : GL (Fin 2) F := quarticProjectiveRepresentative s.val.unop
  let G (s : S) : GL (Fin 2) L := t⁻¹*GeneralLinearGroup.map j (g s)*t
  have hfix (s : S) : p.transform (G s).val=p := by
    have h : f.transform (g s).val=f := s.property
    have h' : f'.transform (GeneralLinearGroup.map j (g s)).val=f' := by
      change (f.map j).transform ((g s).val.map j)= f.map j
      rw [← BinaryQuartic.map_transform,h]
    have ht' : f'.transform t.val=p := ht
    rw [←ht',BinaryQuartic.transform_mul]
    change f'.transform (t * G s).val=f'.transform t.val
    have he : t * G s = GeneralLinearGroup.map j (g s) * t := by dsimp [G]; group
    rw [he]
    change f'.transform ((GeneralLinearGroup.map j (g s)).val*t.val)=_
    rw [←BinaryQuartic.transform_mul,h']
  let e (s : S) : stabilizer (PGL(Fin 2,L))ᵐᵒᵖ p := ⟨op (ProjGenLinGroup.mk (G s)),by
    change op (ProjGenLinGroup.mk (G s)) • p=p
    rw [quarticProjective_smul_mk]
    exact hfix s⟩
  have he (s : S) : (e s).val.unop=(ProjGenLinGroup.mk t)⁻¹*ProjGenLinGroup.map j s.val.unop*ProjGenLinGroup.mk t := by
    change ProjGenLinGroup.mk (G s)=_
    unfold G g
    rw [map_mul,map_mul,map_inv,←ProjGenLinGroup.map_mk,quarticProjectiveRepresentative_spec]
  let E : S→*stabilizer (PGL(Fin 2,L))ᵐᵒᵖ p := {
    toFun := e
    map_one' := by
      apply Subtype.ext
      apply unop_injective
      rw [he]
      simp
    map_mul' s s' := by
      apply Subtype.ext
      apply unop_injective
      change (e (s*s')).val.unop=(e s').val.unop*(e s).val.unop
      rw [he,he,he]
      simp only [Subgroup.coe_mul,unop_mul,map_mul]
      group }
  refine ⟨A,B,hp,E,?_⟩
  intro s s' h
  have h' := congrArg (fun s : stabilizer (PGL(Fin 2,L))ᵐᵒᵖ p=>s.val.unop) h
  change (e s).val.unop=(e s').val.unop at h'
  rw [he,he] at h'
  apply Subtype.ext
  apply unop_injective
  exact projectiveLinear_base_injective (mul_left_cancel (mul_right_cancel h'))

theorem quarticProjectiveStabilizer_sq_one (f : BinaryQuartic F) (hf : f.nonsingular)
    (s : stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f) : s*s=1 := by
  obtain ⟨A,B,hp,e,he⟩ := quarticGeometricStabilizer_embedding f hf
  apply he
  rw [map_mul,map_one,trivialQuarticStabilizer_sq_one A B hp]

theorem quarticProjectiveStabilizer_card_le_four (f : BinaryQuartic F) (hf : f.nonsingular) :
    Nat.card (stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f)≤4 := by
  obtain ⟨A,B,hp,e,he⟩ := quarticGeometricStabilizer_embedding f hf
  obtain ⟨hfin,hcard⟩ := trivialQuarticStabilizer_card A B hp
  let := hfin
  exact (Nat.card_le_card_of_injective e he).trans hcard.le

end SelmerRank
