import SelmerRank.QuarticRationalOrbitCount
import SelmerRank.ProjectiveLineFaithful

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

def quarticProjectiveRepresentative (q : PGL(Fin 2,F)) : GL (Fin 2) F :=
  (ProjGenLinGroup.mk_surjective q).choose

omit [CharZero F] in
theorem quarticProjectiveRepresentative_spec (q : PGL(Fin 2,F)) :
    ProjGenLinGroup.mk (quarticProjectiveRepresentative q)=q :=
  (ProjGenLinGroup.mk_surjective q).choose_spec

def BinaryQuartic.projectiveTransform (f : BinaryQuartic F) (q : PGL(Fin 2,F)) :
    BinaryQuartic F := f.transform (quarticProjectiveRepresentative q).val

theorem BinaryQuartic.projectiveTransform_mk (f : BinaryQuartic F) (g : GL (Fin 2) F) :
    f.projectiveTransform (ProjGenLinGroup.mk g)=f.transform g.val :=
  f.transform_eq_of_projective_eq _ _ (quarticProjectiveRepresentative_spec _)

instance quarticProjectiveMulAction : MulAction (PGL(Fin 2,F))ᵐᵒᵖ (BinaryQuartic F) where
  smul g f := f.projectiveTransform g.unop
  one_smul f := by
    change f.projectiveTransform 1=f
    rw [← map_one (ProjGenLinGroup.mk : GL (Fin 2) F →* PGL(Fin 2,F)),f.projectiveTransform_mk]
    exact f.transform_one
  mul_smul g h f := by
    change f.projectiveTransform (h.unop*g.unop)=
      (f.projectiveTransform h.unop).projectiveTransform g.unop
    obtain ⟨g',hg⟩ := ProjGenLinGroup.mk_surjective g.unop
    obtain ⟨h',hh⟩ := ProjGenLinGroup.mk_surjective h.unop
    rw [←hg,←hh,←map_mul,f.projectiveTransform_mk,f.projectiveTransform_mk,
      BinaryQuartic.projectiveTransform_mk]
    exact (f.transform_mul _ _).symm

theorem quarticProjective_smul_mk (f : BinaryQuartic F) (g : GL (Fin 2) F) :
    op (ProjGenLinGroup.mk g) • f=f.transform g.val := f.projectiveTransform_mk g

/-- Every nonsingular quartic has at most 4! projective stabilizer
elements. The proof uses the geometric four-point set, so it covers
nonsplit quartics and exceptional j as well. -/
theorem quarticProjectiveStabilizer_bound (f : BinaryQuartic F) (hf : f.nonsingular) :
    Finite (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f) ∧
      Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f)≤24 := by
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
  obtain ⟨hfin,hcard⟩ := trivialQuarticRoots_card A B hp
  let : Fintype p.projectiveRoots := Fintype.ofFinite _
  let S := MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f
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
  let perm (s : S) : Equiv.Perm p.projectiveRoots :=
    (projectiveLineGLEquiv (G s)).subtypeEquiv fun z=>by
      change z∈p.projectiveRoots ↔ projectiveLineGLMap (G s) z∈p.projectiveRoots
      calc
        _ ↔ z∈(p.transform (G s).val).projectiveRoots := by rw [hfix s]
        _ ↔ _ := p.mem_projectiveRoots_transform _ _
  have hi : Function.Injective perm := by
    intro s s' he
    have hagree : ∀ z∈p.projectiveRoots,projectiveLineGLMap (G s) z=projectiveLineGLMap (G s') z := by
      intro z hz
      exact congrArg (fun e : Equiv.Perm p.projectiveRoots=>(e ⟨z,hz⟩).val) he
    have heq := projectiveLineGLMap_trivialQuartic_agree A B hp (G s) (G s') hagree
    unfold G at heq
    simp only [map_mul,map_inv,←ProjGenLinGroup.map_mk] at heq
    have heq' := mul_left_cancel (mul_right_cancel heq)
    have heq'' := projectiveLinear_base_injective (F:=F) heq'
    rw [quarticProjectiveRepresentative_spec,quarticProjectiveRepresentative_spec] at heq''
    exact Subtype.ext (unop_injective heq'')
  refine ⟨Finite.of_injective perm hi,?_⟩
  have h := Nat.card_le_card_of_injective perm hi
  rw [Nat.card_eq_fintype_card (α:=Equiv.Perm p.projectiveRoots),Fintype.card_perm,
    ←Nat.card_eq_fintype_card,hcard] at h
  exact h.trans (by decide)

end SelmerRank
