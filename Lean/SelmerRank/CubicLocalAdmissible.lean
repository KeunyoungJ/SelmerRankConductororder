import SelmerRank.CubicLocalProjective
import SelmerRank.AdelicStabilizerMass

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def cubicProjectiveRepresentative (v : FinitePrime K) (g : PGL(Fin 3,LocalField v)) :
    GL (Fin 3) (LocalField v) :=
  (ProjGenLinGroup.mk_surjective g).choose

theorem cubicProjectiveRepresentative_spec (v : FinitePrime K) (g : PGL(Fin 3,LocalField v)) :
    ProjGenLinGroup.mk (cubicProjectiveRepresentative v g) = g :=
  (ProjGenLinGroup.mk_surjective g).choose_spec

abbrev LocalCubicAdmissible (f : TernaryCubic (LocalField v)) :=
  AdmissibleCoset (localCubicU v) f id (fun x=>x.IsLocalIntegral v)

def localCubicAdmissibleElementMap (f : TernaryCubic (LocalField v))
    (l : AdmissibleElement (L:=LocalCubicPGL v) f id (fun x=>x.IsLocalIntegral v)) :
    admissibleCubicCosets v f := by
  let g := cubicProjectiveRepresentative v l.val.unop
  refine ⟨Quotient.mk (localProjectiveMatrixSetoid v 3) g.val,g.val,g.det_ne_zero,?_,rfl⟩
  have he : op (ProjGenLinGroup.mk g)=l.val := unop_injective (cubicProjectiveRepresentative_spec v _)
  have hh := l.property
  change (l.val • f).IsLocalIntegral v at hh
  rw [←he,cubicProjective_smul_mk] at hh
  exact hh

def localCubicAdmissibleMap (f : TernaryCubic (LocalField v)) :
    LocalCubicAdmissible v f → admissibleCubicCosets v f :=
  Quotient.lift (localCubicAdmissibleElementMap v f) (by
    intro l l' h
    apply Subtype.ext
    apply Quotient.sound
    let g := cubicProjectiveRepresentative v l.val.unop
    let g' := cubicProjectiveRepresentative v l'.val.unop
    change localProjectiveMatrixRel v g.val g'.val
    apply (localCubicU_rightRel v g g').mp
    unfold g g'
    rw [cubicProjectiveRepresentative_spec,cubicProjectiveRepresentative_spec,op_unop,op_unop]
    exact h)

/-- The existing local matrix admissible cosets are exactly the
admissible cosets of the actual local projective group. -/
def localCubicAdmissibleEquiv (f : TernaryCubic (LocalField v)) :
    LocalCubicAdmissible v f ≃ admissibleCubicCosets v f := by
  apply Equiv.ofBijective (localCubicAdmissibleMap v f)
  constructor
  · intro q q' he
    induction q using Quotient.inductionOn with
    | _ l =>
      induction q' using Quotient.inductionOn with
      | _ l' =>
        apply Quotient.sound
        let g := cubicProjectiveRepresentative v l.val.unop
        let g' := cubicProjectiveRepresentative v l'.val.unop
        have h : localProjectiveMatrixRel v g.val g'.val :=
          Quotient.exact (congrArg Subtype.val he)
        have hr := (localCubicU_rightRel v g g').mpr h
        unfold g g' at hr
        rw [cubicProjectiveRepresentative_spec,cubicProjectiveRepresentative_spec,op_unop,op_unop] at hr
        exact hr
  · rintro ⟨q,hq⟩
    obtain ⟨g,hg,hi,he⟩ := hq
    let G := GeneralLinearGroup.mkOfDetNeZero g hg
    let l := op (ProjGenLinGroup.mk G)
    have hl : (l • f).IsLocalIntegral v := by
      rw [cubicProjective_smul_mk]
      exact hi
    refine ⟨admissibleCosetMk (localCubicU v) f id (fun x=>x.IsLocalIntegral v) l hl,?_⟩
    apply Subtype.ext
    change Quotient.mk (localProjectiveMatrixSetoid v 3) (cubicProjectiveRepresentative v l.unop).val=q
    rw [←he]
    apply Quotient.sound
    change localProjectiveMatrixRel v (cubicProjectiveRepresentative v l.unop).val G.val
    apply (localCubicU_rightRel v _ G).mp
    rw [cubicProjectiveRepresentative_spec]
    rfl

theorem localCubicAdmissible_card (f : TernaryCubic (LocalField v)) :
    Nat.card (LocalCubicAdmissible v f)=Nat.card (admissibleCubicCosets v f) :=
  Nat.card_congr (localCubicAdmissibleEquiv v f)

theorem cubicProjective_discriminant (hInv : FisherCubicDiscriminantInvariant v)
    (g : LocalCubicPGL v) (f : TernaryCubic (LocalField v)) :
    (g • f).discriminant v = f.discriminant v := by
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [← show op (ProjGenLinGroup.mk G) = g from unop_injective hG, cubicProjective_smul_mk]
  exact hInv f G.val G.det_ne_zero

theorem localCubicAdmissible_finite_of_arrival (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hd : f.discriminant v ≠ 0)
    (g : LocalCubicPGL v) (hg : (g • f).IsLocalIntegral v) : Finite (LocalCubicAdmissible v f) := by
  let : Finite (admissibleCubicCosets v (g • f)) :=
    (admissibleCubicCosets_bound v hInv (g • f) hg (cubicProjective_discriminant v hInv g f ▸ hd)).1
  let : Finite (LocalCubicAdmissible v (g • f)) := Finite.of_equiv _ (localCubicAdmissibleEquiv v _).symm
  exact Finite.of_equiv _ (AdmissibleCoset.translateEquiv (localCubicU v) g f (fun x => x.IsLocalIntegral v))

end SelmerRank
