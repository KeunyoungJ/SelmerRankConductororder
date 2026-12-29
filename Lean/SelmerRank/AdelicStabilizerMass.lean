import SelmerRank.AdelicOrbitDecomposition

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MulAction
open scoped Classical

namespace SelmerRank
variable {G L X V : Type} [Group G] [Group L] [MulAction G X] [MulAction L V]
variable (φ : G→*L) (U : Subgroup L) (f : X) (j : X→V) (P : V→Prop)
variable (hj : ∀ g x,j (g • x)=φ g • j x)

def admissibleCosetSetoid : Setoid (AdmissibleElement (L:=L) f j P) :=
  Setoid.comap Subtype.val (QuotientGroup.rightRel U)

abbrev AdmissibleCoset := Quotient (admissibleCosetSetoid U f j P)

def admissibleCosetMk (l : L) (hl : P (l • j f)) : AdmissibleCoset U f j P :=
  Quotient.mk _ ⟨l,hl⟩

def admissibleRightMul (t : (stabilizer G f)ᵐᵒᵖ) :
    AdmissibleElement (L:=L) f j P→AdmissibleElement (L:=L) f j P :=
  fun l=>⟨l.val*φ (MulOpposite.unop t).val,by
    rw [mul_smul,←hj,(MulOpposite.unop t).property]
    exact l.property⟩

def admissibleCosetMul (t : (stabilizer G f)ᵐᵒᵖ) :
    AdmissibleCoset U f j P→AdmissibleCoset U f j P :=
  Quotient.map (admissibleRightMul φ f j P hj t) (by
    intro l l' he
    change QuotientGroup.rightRel U l.val l'.val at he
    change QuotientGroup.rightRel U (l.val*φ (MulOpposite.unop t).val)
      (l'.val*φ (MulOpposite.unop t).val)
    apply QuotientGroup.rightRel_apply.mpr
    rw [show (l'.val*φ (MulOpposite.unop t).val)*(l.val*φ (MulOpposite.unop t).val)⁻¹ =
      l'.val*l.val⁻¹ by group]
    exact QuotientGroup.rightRel_apply.mp he)

@[instance_reducible] def admissibleCosetAction : MulAction (stabilizer G f)ᵐᵒᵖ (AdmissibleCoset U f j P) where
  smul := admissibleCosetMul φ U f j P hj
  one_smul q := by
    induction q using Quotient.inductionOn with
    | _ l =>
      apply congrArg (Quotient.mk (admissibleCosetSetoid U f j P))
      apply Subtype.ext
      change l.val*φ 1=l.val
      rw [map_one,mul_one]
  mul_smul t s q := by
    induction q using Quotient.inductionOn with
    | _ l =>
      apply congrArg (Quotient.mk (admissibleCosetSetoid U f j P))
      apply Subtype.ext
      change l.val*φ ((MulOpposite.unop s).val*(MulOpposite.unop t).val)=
        l.val*φ (MulOpposite.unop s).val*φ (MulOpposite.unop t).val
      rw [map_mul,mul_assoc]

def admissibleCosetToDouble : AdmissibleCoset U f j P→AdelicDoubleQuotient φ U f j P :=
  Quotient.lift (Quotient.mk (adelicDoubleRel φ U f j P)) (by
    intro l l' he
    apply Quotient.sound
    change QuotientGroup.rightRel U l.val l'.val at he
    let u : U := ⟨l'.val*l.val⁻¹,QuotientGroup.rightRel_apply.mp he⟩
    refine ⟨u,1,?_⟩
    change l'.val=(l'.val*l.val⁻¹)*l.val*φ 1
    rw [map_one,mul_one,mul_assoc,inv_mul_cancel,mul_one])

theorem admissibleCosetToDouble_eq (q q' : AdmissibleCoset U f j P) :
    letI := admissibleCosetAction φ U f j P hj
    admissibleCosetToDouble φ U f j P q=admissibleCosetToDouble φ U f j P q' ↔
      q'∈orbit (stabilizer G f)ᵐᵒᵖ q := by
  let := admissibleCosetAction φ U f j P hj
  induction q using Quotient.inductionOn with
  | _ l =>
    induction q' using Quotient.inductionOn with
    | _ l' =>
      constructor
      · intro he
        obtain ⟨u,t,ht⟩ := Quotient.exact he
        refine ⟨MulOpposite.op t,?_⟩
        change Quotient.mk (admissibleCosetSetoid U f j P) (admissibleRightMul φ f j P hj (MulOpposite.op t) l)=
          Quotient.mk _ l'
        apply Quotient.sound
        change QuotientGroup.rightRel U (l.val*φ t.val) l'.val
        apply QuotientGroup.rightRel_apply.mpr
        rw [ht]
        have heq : ((u:L)*l.val*φ t.val)*(l.val*φ t.val)⁻¹=u.val := by group
        rw [heq]
        exact u.property
      · rintro ⟨t,ht⟩
        change Quotient.mk (admissibleCosetSetoid U f j P) (admissibleRightMul φ f j P hj t l)=
          Quotient.mk _ l' at ht
        have he := Quotient.exact ht
        change QuotientGroup.rightRel U (l.val*φ (MulOpposite.unop t).val) l'.val at he
        let u : U := ⟨l'.val*(l.val*φ (MulOpposite.unop t).val)⁻¹,QuotientGroup.rightRel_apply.mp he⟩
        apply Quotient.sound
        refine ⟨u,MulOpposite.unop t,?_⟩
        change l'.val=(l'.val*(l.val*φ (MulOpposite.unop t).val)⁻¹)*l.val*φ (MulOpposite.unop t).val
        group

def adelicCosetOrbitEquiv :
    letI := admissibleCosetAction φ U f j P hj
    Quotient (orbitRel (stabilizer G f)ᵐᵒᵖ (AdmissibleCoset U f j P)) ≃
    AdelicDoubleQuotient φ U f j P := by
  letI := admissibleCosetAction φ U f j P hj
  let e : Quotient (orbitRel (stabilizer G f)ᵐᵒᵖ (AdmissibleCoset U f j P))→
      AdelicDoubleQuotient φ U f j P := Quotient.lift (admissibleCosetToDouble φ U f j P) (by
    intro q q' he
    change q∈orbit (stabilizer G f)ᵐᵒᵖ q' at he
    exact (admissibleCosetToDouble_eq φ U f j P hj q q').mpr (mem_orbit_symm.mp he))
  apply Equiv.ofBijective e
  constructor
  · intro q q' he
    rw [←Quotient.out_eq q,←Quotient.out_eq q']
    apply Quotient.sound
    exact mem_orbit_symm.mp ((admissibleCosetToDouble_eq φ U f j P hj q.out q'.out).mp (by
      change e (Quotient.mk _ q.out)=e (Quotient.mk _ q'.out)
      rw [Quotient.out_eq,Quotient.out_eq]
      exact he))
  · intro q
    refine ⟨Quotient.mk _ (Quotient.mk _ q.out),?_⟩
    exact Quotient.out_eq q

variable (β : L) (a : G) (ha : P ((β*φ a) • j f))

theorem admissibleCoset_stab_condition (t : (stabilizer G f)ᵐᵒᵖ) :
    letI := admissibleCosetAction φ U f j P hj
    t∈stabilizer (stabilizer G f)ᵐᵒᵖ (admissibleCosetMk U f j P (β*φ a) ha) ↔
      a*(MulOpposite.unop t).val*a⁻¹ ∈ betaSubgroup φ U β := by
  let := admissibleCosetAction φ U f j P hj
  change (admissibleCosetMul φ U f j P hj t (admissibleCosetMk U f j P (β*φ a) ha)=
    admissibleCosetMk U f j P (β*φ a) ha) ↔ _
  rw [show admissibleCosetMul φ U f j P hj t (admissibleCosetMk U f j P (β*φ a) ha)=
    Quotient.mk (admissibleCosetSetoid U f j P)
      (admissibleRightMul φ f j P hj t ⟨β*φ a,ha⟩) from rfl]
  constructor
  · intro he
    have h := Quotient.exact he.symm
    change QuotientGroup.rightRel U (β*φ a) ((β*φ a)*φ (MulOpposite.unop t).val) at h
    change β*φ (a*(MulOpposite.unop t).val*a⁻¹)*β⁻¹∈U
    rw [map_mul,map_mul,map_inv]
    have heq : β*(φ a*φ (MulOpposite.unop t).val*(φ a)⁻¹)*β⁻¹=
        ((β*φ a)*φ (MulOpposite.unop t).val)*(β*φ a)⁻¹ := by group
    rw [heq]
    exact QuotientGroup.rightRel_apply.mp h
  · intro h
    symm
    apply Quotient.sound
    change QuotientGroup.rightRel U (β*φ a) ((β*φ a)*φ (MulOpposite.unop t).val)
    apply QuotientGroup.rightRel_apply.mpr
    change β*φ (a*(MulOpposite.unop t).val*a⁻¹)*β⁻¹∈U at h
    rw [map_mul,map_mul,map_inv] at h
    have heq : ((β*φ a)*φ (MulOpposite.unop t).val)*(β*φ a)⁻¹=
        β*(φ a*φ (MulOpposite.unop t).val*(φ a)⁻¹)*β⁻¹ := by group
    rwa [heq]

/-- The stabilizer in the finite coset action is conjugate to the
arithmetic stabilizer fixing the corresponding rational model. -/
def admissibleCosetStabilizerEquiv :
    letI := admissibleCosetAction φ U f j P hj
    stabilizer (stabilizer G f)ᵐᵒᵖ (admissibleCosetMk U f j P (β*φ a) ha) ≃
      stabilizer (betaSubgroup φ U β) (a • f) := by
  letI := admissibleCosetAction φ U f j P hj
  refine {
    toFun := fun t=> ⟨⟨a*(MulOpposite.unop t.val).val*a⁻¹,
      (admissibleCoset_stab_condition φ U f j P hj β a ha _).mp t.property⟩,by
      change (a*(MulOpposite.unop t.val).val*a⁻¹) • (a • f)=a • f
      rw [mul_smul,inv_smul_smul,mul_smul,(MulOpposite.unop t.val).property]⟩
    invFun := fun z=>by
      let t : stabilizer G f := ⟨a⁻¹*z.val.val*a,by
        change (a⁻¹*z.val.val*a) • f=f
        rw [mul_assoc,mul_smul,mul_smul]
        have h : z.val.val • (a • f)=a • f := z.property
        rw [h,inv_smul_smul]⟩
      refine ⟨MulOpposite.op t,(admissibleCoset_stab_condition φ U f j P hj β a ha _).mpr ?_⟩
      change a*(a⁻¹*z.val.val*a)*a⁻¹∈betaSubgroup φ U β
      convert z.val.property using 1 ; group
    left_inv := fun t=>by
      apply Subtype.ext
      apply MulOpposite.unop_injective
      apply Subtype.ext
      change a⁻¹*(a*(MulOpposite.unop t.val).val*a⁻¹)*a=(MulOpposite.unop t.val).val
      group
    right_inv := fun z=>by
      apply Subtype.ext
      apply Subtype.ext
      change a*(a⁻¹*z.val.val*a)*a⁻¹=z.val.val
      group }

end SelmerRank
