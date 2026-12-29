import SelmerRank.QuarticLocalProjective
import SelmerRank.AdelicStabilizerMass

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

local instance localAdmissibleCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

abbrev LocalQuarticAdmissible (f : BinaryQuartic (LocalField v)) :=
  AdmissibleCoset (localQuarticU v) f id (fun x=>x.IsLocalIntegral v)

def localQuarticAdmissibleElementMap (f : BinaryQuartic (LocalField v))
    (l : AdmissibleElement (L:=LocalQuarticPGL v) f id (fun x=>x.IsLocalIntegral v)) :
    admissibleQuarticCosets v f := by
  let g := quarticProjectiveRepresentative l.val.unop
  refine ⟨Quotient.mk (localProjectiveRightSetoid v) g.val,g.val,g.det_ne_zero,?_,rfl⟩
  have he : op (ProjGenLinGroup.mk g)=l.val := unop_injective (quarticProjectiveRepresentative_spec _)
  have hh := l.property
  change (l.val • f).IsLocalIntegral v at hh
  rw [←he,quarticProjective_smul_mk] at hh
  exact hh

def localQuarticAdmissibleMap (f : BinaryQuartic (LocalField v)) :
    LocalQuarticAdmissible v f → admissibleQuarticCosets v f :=
  Quotient.lift (localQuarticAdmissibleElementMap v f) (by
    intro l l' h
    apply Subtype.ext
    apply Quotient.sound
    let g := quarticProjectiveRepresentative l.val.unop
    let g' := quarticProjectiveRepresentative l'.val.unop
    change localProjectiveRightRel v g.val g'.val
    apply (localQuarticU_rightRel v g g').mp
    unfold g g'
    rw [quarticProjectiveRepresentative_spec,quarticProjectiveRepresentative_spec,op_unop,op_unop]
    exact h)

/-- The existing local matrix admissible cosets are exactly the
admissible cosets of the actual local projective group. -/
def localQuarticAdmissibleEquiv (f : BinaryQuartic (LocalField v)) :
    LocalQuarticAdmissible v f ≃ admissibleQuarticCosets v f := by
  apply Equiv.ofBijective (localQuarticAdmissibleMap v f)
  constructor
  · intro q q' he
    induction q using Quotient.inductionOn with
    | _ l =>
      induction q' using Quotient.inductionOn with
      | _ l' =>
        apply Quotient.sound
        let g := quarticProjectiveRepresentative l.val.unop
        let g' := quarticProjectiveRepresentative l'.val.unop
        have h : localProjectiveRightRel v g.val g'.val :=
          Quotient.exact (congrArg Subtype.val he)
        have hr := (localQuarticU_rightRel v g g').mpr h
        unfold g g' at hr
        rw [quarticProjectiveRepresentative_spec,quarticProjectiveRepresentative_spec,op_unop,op_unop] at hr
        exact hr
  · rintro ⟨q,hq⟩
    obtain ⟨g,hg,hi,he⟩ := hq
    let G := GeneralLinearGroup.mkOfDetNeZero g hg
    let l := op (ProjGenLinGroup.mk G)
    have hl : (l • f).IsLocalIntegral v := by
      rw [quarticProjective_smul_mk]
      exact hi
    refine ⟨admissibleCosetMk (localQuarticU v) f id (fun x=>x.IsLocalIntegral v) l hl,?_⟩
    apply Subtype.ext
    change Quotient.mk (localProjectiveRightSetoid v) (quarticProjectiveRepresentative l.unop).val=q
    rw [←he]
    apply Quotient.sound
    change localProjectiveRightRel v (quarticProjectiveRepresentative l.unop).val G.val
    apply (localQuarticU_rightRel v _ G).mp
    rw [quarticProjectiveRepresentative_spec]
    rfl

theorem localQuarticAdmissible_card (f : BinaryQuartic (LocalField v)) :
    Nat.card (LocalQuarticAdmissible v f)=Nat.card (admissibleQuarticCosets v f) :=
  Nat.card_congr (localQuarticAdmissibleEquiv v f)

theorem localQuarticAdmissible_finite (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0) :
    Finite (LocalQuarticAdmissible v f) := by
  let : Finite (admissibleQuarticCosets v f) := (admissibleQuarticCosets_power_bound v f hf hd).1
  exact Finite.of_equiv _ (localQuarticAdmissibleEquiv v f).symm

namespace AdmissibleCoset
variable {L V : Type} [Group L] [MulAction L V]

def translateMap (U : Subgroup L) (a : L) (x : V) (P : V→Prop) :
    AdmissibleCoset U (a • x) id P → AdmissibleCoset U x id P :=
  Quotient.map (fun l=>⟨l.val*a,by
    change P ((l.val*a) • x)
    rw [mul_smul]
    exact l.property⟩) (by
    intro l l' h
    change QuotientGroup.rightRel U l.val l'.val at h
    change QuotientGroup.rightRel U (l.val*a) (l'.val*a)
    rw [QuotientGroup.rightRel_apply] at h ⊢
    rwa [show (l'.val*a)*(l.val*a)⁻¹=l'.val*l.val⁻¹ by group])

def translateEquiv (U : Subgroup L) (a : L) (x : V) (P : V→Prop) :
    AdmissibleCoset U (a • x) id P ≃ AdmissibleCoset U x id P := by
  apply Equiv.ofBijective (translateMap U a x P)
  constructor
  · intro q q' h
    induction q using Quotient.inductionOn with
    | _ l =>
      induction q' using Quotient.inductionOn with
      | _ l' =>
        apply Quotient.sound
        change QuotientGroup.rightRel U l.val l'.val
        unfold translateMap at h
        simp only [Quotient.map_mk] at h
        have hr := Quotient.exact h
        change QuotientGroup.rightRel U (l.val*a) (l'.val*a) at hr
        rw [QuotientGroup.rightRel_apply] at hr ⊢
        rwa [show (l'.val*a)*(l.val*a)⁻¹=l'.val*l.val⁻¹ by group] at hr
  · intro q
    induction q using Quotient.inductionOn with
    | _ l =>
      have hl : P ((l.val*a⁻¹) • a • x) := by
        rw [←mul_smul, mul_assoc,inv_mul_cancel,mul_one]
        exact l.property
      refine ⟨admissibleCosetMk U (a • x) id P (l.val*a⁻¹) hl,?_⟩
      apply congrArg (Quotient.mk (admissibleCosetSetoid U x id P))
      apply Subtype.ext
      change l.val*a⁻¹*a=l.val
      group

end AdmissibleCoset

theorem quarticProjective_discInvariant (g : LocalQuarticPGL v)
    (f : BinaryQuartic (LocalField v)) : (g • f).discInvariant=f.discInvariant := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have he : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←he,quarticProjective_smul_mk]
  unfold BinaryQuartic.discInvariant
  rw [f.transform_I _ a.det_ne_zero,f.transform_J _ a.det_ne_zero]

theorem localQuarticAdmissible_finite_of_arrival (f : BinaryQuartic (LocalField v))
    (hd : f.discInvariant≠0) (a : LocalQuarticPGL v) (ha : (a • f).IsLocalIntegral v) :
    Finite (LocalQuarticAdmissible v f) := by
  let : Finite (LocalQuarticAdmissible v (a • f)) :=
    localQuarticAdmissible_finite v (a • f) ha (quarticProjective_discInvariant v a f ▸ hd)
  exact Finite.of_equiv _ (AdmissibleCoset.translateEquiv (localQuarticU v) a f (fun x=>x.IsLocalIntegral v))

end SelmerRank
