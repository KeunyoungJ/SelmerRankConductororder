import SelmerRank.IntegralOrbitFibers
import SelmerRank.OrbitAveraging

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {G X : Type} [Group G] [MulAction G X]

/-- The orbit in the representation reached by the right coset. -/
def rightCosetOrbit (U : Subgroup G) (x : X)
    (q : Quotient (QuotientGroup.rightRel U)) : Quotient (MulAction.orbitRel U X) :=
  Quotient.mk _ (q.out • x)

/-- A finite set of right cosets maps to at most its own cardinality
many integral orbits. In the reverse direction a fiber is at most
the size of the rational stabilizer. -/
theorem rightCosetOrbit_count (U : Subgroup G) (x : X)
    (S : Finset (Quotient (QuotientGroup.rightRel U)))
    [Finite (MulAction.stabilizer G x)] :
    S.card ≤ Nat.card (MulAction.stabilizer G x)*(S.image (rightCosetOrbit U x)).card := by
  apply Finset.card_le_mul_card_image _ _
  intro y hy
  obtain ⟨q₀,hq₀,hqeq⟩ := Finset.mem_image.mp hy
  let T := S.filter (fun q=>rightCosetOrbit U x q=y)
  let u (q : T) : U :=
    (show q.val.out • x ∈ MulAction.orbit U (q₀.out • x) from
      Quotient.exact ((Finset.mem_filter.mp q.property).2.trans hqeq.symm)).choose
  have hu (q : T) : (u q : G) • (q₀.out • x)=q.val.out • x :=
    (show q.val.out • x ∈ MulAction.orbit U (q₀.out • x) from
      Quotient.exact ((Finset.mem_filter.mp q.property).2.trans hqeq.symm)).choose_spec
  let h (q : T) : MulAction.stabilizer G x :=
    ⟨q₀.out⁻¹*(u q : G)⁻¹*q.val.out,by
      change (q₀.out⁻¹*(u q : G)⁻¹*q.val.out) • x=x
      rw [mul_smul,mul_smul,←hu q,inv_smul_smul,inv_smul_smul]⟩
  have hi : Function.Injective h := by
    intro q q' he
    have hrep (q : T) : q.val.out=(u q : G)*q₀.out*(h q : G) := by
      dsimp [h]
      group
    have hrel : q'.val.out*q.val.out⁻¹ ∈ U := by
      rw [hrep q,hrep q',show (h q' : G)=(h q : G) from congrArg Subtype.val he.symm]
      have heq : (u q' : G)*q₀.out*(h q : G)*((u q : G)*q₀.out*(h q : G))⁻¹ =
          (u q' : G)*(u q : G)⁻¹ := by group
      rw [heq]
      exact U.mul_mem (u q').property (U.inv_mem (u q).property)
    apply Subtype.ext
    rw [←Quotient.out_eq q.val,←Quotient.out_eq q'.val]
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hrel)
  have hc := Nat.card_le_card_of_injective h hi
  rw [Nat.card_eq_fintype_card (α:=T),Fintype.card_coe] at hc
  exact hc


/-- Right multiplication by the rational stabilizer on the right-coset
space commutes with the left integral-group orbit relation. -/
def rightCosetStabilizerMul (U : Subgroup G) (x : X)
    (h : (MulAction.stabilizer G x)ᵐᵒᵖ) :
    Quotient (QuotientGroup.rightRel U)→Quotient (QuotientGroup.rightRel U) :=
  Quotient.map (fun g : G=>g*(MulOpposite.unop h).val) (by
    intro g g' he
    apply QuotientGroup.rightRel_apply.mpr
    have he' : (g'*(MulOpposite.unop h).val)*(g*(MulOpposite.unop h).val)⁻¹=g'*g⁻¹ := by group
    rw [he']
    exact QuotientGroup.rightRel_apply.mp he)

instance rightCosetStabilizerAction (U : Subgroup G) (x : X) :
    MulAction (MulAction.stabilizer G x)ᵐᵒᵖ (Quotient (QuotientGroup.rightRel U)) where
  smul := rightCosetStabilizerMul U x
  one_smul q := by
    induction q using Quotient.inductionOn with
    | _ g => change Quotient.mk _ (g*1)=Quotient.mk _ g; rw [mul_one]
  mul_smul h k q := by
    induction q using Quotient.inductionOn with
    | _ g =>
      change Quotient.mk _ (g*((MulOpposite.unop k).val*(MulOpposite.unop h).val)) =
        Quotient.mk _ ((g*(MulOpposite.unop k).val)*(MulOpposite.unop h).val)
      rw [mul_assoc]

theorem rightCosetOrbit_eq_iff (U : Subgroup G) (x : X)
    (q q' : Quotient (QuotientGroup.rightRel U)) :
    rightCosetOrbit U x q=rightCosetOrbit U x q' ↔
      q∈MulAction.orbit (MulAction.stabilizer G x)ᵐᵒᵖ q' := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (show q.out • x∈MulAction.orbit U (q'.out • x) from Quotient.exact he)
    change (u:G) • (q'.out • x)=q.out • x at hu
    let h : MulAction.stabilizer G x := ⟨q'.out⁻¹*(u:G)⁻¹*q.out,by
      change (q'.out⁻¹*(u:G)⁻¹*q.out) • x=x
      rw [mul_smul,mul_smul,←hu,inv_smul_smul,inv_smul_smul]⟩
    refine ⟨MulOpposite.op h,?_⟩
    rw [←Quotient.out_eq q',←Quotient.out_eq q]
    change Quotient.mk _ (q'.out*(h:G))=Quotient.mk _ q.out
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have heq : q.out*(q'.out*(h:G))⁻¹=(u:G) := by dsimp [h]; group
    rw [heq]
    exact u.property
  · rintro ⟨h,hh⟩
    have hcoset : Quotient.mk (QuotientGroup.rightRel U) (q'.out*(MulOpposite.unop h).val)=q := by
      rw [←hh]
      change _ = rightCosetStabilizerMul U x h q'
      conv_rhs => rw [←Quotient.out_eq q']
      rfl
    have hu : q.out*(q'.out*(MulOpposite.unop h).val)⁻¹∈U :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (hcoset.trans (Quotient.out_eq q).symm))
    apply Quotient.sound
    refine ⟨⟨_,hu⟩,?_⟩
    have hfix : (MulOpposite.unop h).val • x=x := (MulOpposite.unop h).property
    change (q.out*(q'.out*(MulOpposite.unop h).val)⁻¹) • (q'.out • x)=q.out • x
    rw [←mul_smul, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,mul_smul]
    have hinv : (MulOpposite.unop h).val⁻¹ • x=x := by
      calc
        _ = (MulOpposite.unop h).val⁻¹ • ((MulOpposite.unop h).val • x) := congrArg (fun z=> (MulOpposite.unop h).val⁻¹ • z) hfix.symm
        _ = _ := inv_smul_smul _ _
    rw [hinv]

end SelmerRank
