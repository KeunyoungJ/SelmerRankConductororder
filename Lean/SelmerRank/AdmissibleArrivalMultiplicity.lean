import SelmerRank.AdelicStabilizerMass
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open MulAction MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SelmerRank
variable {G V : Type} [Group G] [MulAction G V] (U : Subgroup G) (f : V) (P : V→Prop)
variable (hP : ∀ (u : U) x,P (u.val • x)↔P x)

abbrev IntegralOrbitArrival := AdmissibleElement (L:=G) f id P

/-- The actual admissible elements are the disjoint union of one copy
of U for each admissible left integral coset. -/
def admissibleArrivalParamEquiv :
    (AdmissibleCoset U f id P×U) ≃ IntegralOrbitArrival (G:=G) f P := by
  let F (t : AdmissibleCoset U f id P×U) : IntegralOrbitArrival (G:=G) f P :=
    ⟨t.2.val*t.1.out.val,by
      change P ((t.2.val*t.1.out.val) • f)
      rw [mul_smul]
      exact (hP t.2 _).mpr t.1.out.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro a b he
    have hc (t : AdmissibleCoset U f id P×U) :
        Quotient.mk (admissibleCosetSetoid U f id P) (F t)=t.1 := by
      rw [←Quotient.out_eq t.1]
      apply Quotient.sound
      change QuotientGroup.rightRel U (F t).val t.1.out.val
      apply QuotientGroup.rightRel_apply.mpr
      change t.1.out.val*(t.2.val*t.1.out.val)⁻¹∈U
      rw [show t.1.out.val*(t.2.val*t.1.out.val)⁻¹=t.2.val⁻¹ by group]
      exact U.inv_mem t.2.property
    have h : a.1=b.1 := by rw [←hc a,←hc b,he]
    apply Prod.ext h
    apply Subtype.ext
    have hv := congrArg Subtype.val he
    change a.2.val*a.1.out.val=b.2.val*b.1.out.val at hv
    rw [h] at hv
    exact mul_right_cancel hv
  · intro b
    let q := Quotient.mk (admissibleCosetSetoid U f id P) b
    have hr := Quotient.exact (Quotient.out_eq q)
    change QuotientGroup.rightRel U q.out.val b.val at hr
    refine ⟨⟨q,⟨b.val*q.out.val⁻¹,QuotientGroup.rightRel_apply.mp hr⟩⟩,?_⟩
    apply Subtype.ext
    change (b.val*q.out.val⁻¹)*q.out.val=b.val
    group

theorem admissibleArrivalParamEquiv_apply (q : AdmissibleCoset U f id P) (u : U) :
    (admissibleArrivalParamEquiv U f P hP (q,u)).val=u.val*q.out.val := rfl

omit hP in
/-- The fiber over an admissible point `g • f` is the left coset
`g * stabilizer G f` of the full stabilizer. -/
def admissibleArrivalFiberEquiv (x : V) (hx : P x) (g : G) (hg : g • f=x) :
    stabilizer G f ≃ {l : IntegralOrbitArrival (G:=G) f P // l.val • f=x} := by
  let F (s : stabilizer G f) : {l : IntegralOrbitArrival (G:=G) f P // l.val • f=x} :=
    ⟨⟨g*s.val,by change P ((g*s.val) • f); rw [mul_smul,s.property,hg]; exact hx⟩,
      by change (g*s.val) • f=x; rw [mul_smul,s.property,hg]⟩
  apply Equiv.ofBijective F
  constructor
  · intro s t he
    apply Subtype.ext
    exact mul_left_cancel (congrArg (fun l=>l.val.val) he)
  · intro l
    let s : stabilizer G f := ⟨g⁻¹*l.val.val,by
      change (g⁻¹*l.val.val) • f=f
      rw [mul_smul,l.property,←hg,←mul_smul,inv_mul_cancel,one_smul]⟩
    refine ⟨s,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change g*(g⁻¹*l.val.val)=l.val.val
    group

include hP in
theorem arrivalFiber_card (x : V) (hx : P x) (g : G) (hg : g • f=x) :
    Nat.card {t : AdmissibleCoset U f id P×U //
      t.2.val • (t.1.out.val • f)=x}=Nat.card (stabilizer G f) := by
  let e := admissibleArrivalParamEquiv U f P hP
  have he (t : AdmissibleCoset U f id P×U) :
      t.2.val • (t.1.out.val • f)=x ↔ (e t).val • f=x := by
    rw [←mul_smul]
    rfl
  exact (Nat.card_congr (e.subtypeEquiv he)).trans
    (Nat.card_congr (admissibleArrivalFiberEquiv f P x hx g hg).symm)

variable {D I X : Type} (p : D→I) (F : D→X)

/-- A partition into injective pieces counts every arrival precisely
once via the index of its piece. -/
def arrivalPieceEquiv (hp : ∀ d e : D,p d=p e→F d=F e→d=e) (x : X) :
    {d : D // F d=x} ≃ {i : I // x∈F '' (p ⁻¹' {i})} := by
  apply Equiv.ofBijective (fun d=>⟨p d.val,⟨d.val,rfl,d.property⟩⟩)
  constructor
  · intro d e he
    apply Subtype.ext
    exact hp d.val e.val (congrArg Subtype.val he) (d.property.trans e.property.symm)
  · rintro ⟨i,⟨d,hd,hx⟩⟩
    exact ⟨⟨d,hx⟩,Subtype.ext hd⟩

end SelmerRank
