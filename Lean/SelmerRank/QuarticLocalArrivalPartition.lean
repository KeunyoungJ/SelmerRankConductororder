import SelmerRank.QuarticLocalUPartition
import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.QuarticCoefficientTopology
import SelmerRank.AdmissibleArrivalMultiplicity

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Matrix MulAction Set
open scoped Classical NumberField MatrixGroups Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable (f : BinaryQuartic (LocalField v))

abbrev QuarticLocalArrivalIndex :=
  LocalQuarticAdmissible v f×QuarticLocalUIndex v (quarticLocalUChartDepth v)

def quarticLocalArrivalCode (t : LocalQuarticAdmissible v f×localQuarticU v) :
    QuarticLocalArrivalIndex v f :=
  (t.1,⟨quarticLocalUCode v (quarticLocalUChartDepth v) t.2,Set.mem_range_self _⟩)

def quarticLocalArrival (t : LocalQuarticAdmissible v f×localQuarticU v) : Fin 5→LocalField v :=
    (t.2.val • (t.1.out.val • f)).coeffs

def quarticLocalArrivalPiece (i : QuarticLocalArrivalIndex v f) : Set (Fin 5→LocalField v) :=
    quarticLocalArrival v f '' (quarticLocalArrivalCode v f ⁻¹' {i})

def quarticLocalIntegralOrbit : Set (Fin 5→LocalField v) :=
    {x | ∃ g : LocalQuarticPGL v,(g • f).IsLocalIntegral v ∧ (g • f).coeffs=x}

theorem quarticLocalArrivalCode_injOn (hf : f.nonsingular)
    (t s : LocalQuarticAdmissible v f×localQuarticU v)
    (hc : quarticLocalArrivalCode v f t=quarticLocalArrivalCode v f s)
    (he : quarticLocalArrival v f t=quarticLocalArrival v f s) : t=s := by
  have hq := congrArg Prod.fst hc
  change t.1=s.1 at hq
  apply Prod.ext hq
  have hn : (t.1.out.val • f).nonsingular := by
    change (t.1.out.val • f).discInvariant≠0
    rwa [quarticProjective_discInvariant]
  have h : t.2.val • (t.1.out.val • f)=s.2.val • (t.1.out.val • f) := by
    unfold quarticLocalArrival at he
    rw [←hq] at he
    rw [←BinaryQuartic.ofCoeffs_coeffs (t.2.val • (t.1.out.val • f)),
      ←BinaryQuartic.ofCoeffs_coeffs (s.2.val • (t.1.out.val • f)),he]
  have hh := congrArg (fun x : QuarticLocalArrivalIndex v f=>x.2.val) hc
  change quarticLocalUCode v _ t.2=quarticLocalUCode v _ s.2 at hh
  exact quarticLocalUCode_smul_injOn v _ le_rfl _ hn _ (by rfl) hh.symm h

theorem quarticLocalArrivalPiece_eq (i : QuarticLocalArrivalIndex v f) :
    quarticLocalArrivalPiece v f i=
    (fun u : localQuarticU v=>(u.val • (i.1.out.val • f)).coeffs) ''
      quarticLocalUPiece v (quarticLocalUChartDepth v) i.2 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h : quarticLocalArrivalCode v f t=i := ht
    have hq : t.1=i.1 := congrArg Prod.fst h
    have hc : quarticLocalUCode v _ t.2=i.2.val := congrArg (fun x : QuarticLocalArrivalIndex v f=>x.2.val) h
    exact ⟨t.2,hc,by rw [←hq]; rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(i.1,u),?_,rfl⟩
    change quarticLocalArrivalCode v f (i.1,u)=i
    exact Prod.ext rfl (Subtype.ext hu)

theorem quarticLocalArrivalPiece_isCompact (i : QuarticLocalArrivalIndex v f) :
    IsCompact (quarticLocalArrivalPiece v f i) := by
  rw [quarticLocalArrivalPiece_eq]
  have h := (quarticLocalUPiece_partition v (quarticLocalUChartDepth v)).2.2 i.2
  apply h.2.2.image
  have hc := quarticCoefficientProjectiveAction_continuous_fixed (F:=LocalField v) (i.1.out.val • f)
  have hp : Continuous (fun u : localQuarticU v=>u.val) := continuous_subtype_val
  exact hc.comp hp

theorem quarticLocalIntegralOrbit_eq_union :
    quarticLocalIntegralOrbit v f=⋃ i : QuarticLocalArrivalIndex v f,quarticLocalArrivalPiece v f i := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    let e := admissibleArrivalParamEquiv (localQuarticU v) f (fun y=>y.IsLocalIntegral v)
      (fun u y=>localQuarticU_integral_iff v u.val u.property y)
    let t := e.symm ⟨g,hg⟩
    have ht : t.2.val*t.1.out.val=g := congrArg Subtype.val (e.apply_symm_apply ⟨g,hg⟩)
    refine Set.mem_iUnion.mpr ⟨quarticLocalArrivalCode v f t,t,rfl,?_⟩
    rw [quarticLocalArrival,←mul_smul,ht]
  · intro h
    obtain ⟨i,t,ht,rfl⟩ := Set.mem_iUnion.mp h
    refine ⟨t.2.val*t.1.out.val,?_,?_⟩
    · rw [mul_smul]
      exact (localQuarticU_integral_iff v t.2.val t.2.property _).mpr t.1.out.property
    · rw [mul_smul]
      rfl

theorem quarticLocalIntegralOrbit_isCompact [Finite (LocalQuarticAdmissible v f)] :
    IsCompact (quarticLocalIntegralOrbit v f) := by
  let := quarticLocalUIndex_finite v (quarticLocalUChartDepth v)
  rw [quarticLocalIntegralOrbit_eq_union]
  exact isCompact_iUnion (quarticLocalArrivalPiece_isCompact v f)

/-- At any integral arrival point the number of injective coset and
residue-chart pieces containing it is exactly the full stabilizer size. -/
theorem quarticLocalArrivalPiece_card (hf : f.nonsingular)
    (x : Fin 5→LocalField v) (hx : x∈quarticLocalIntegralOrbit v f) :
    Nat.card {i : QuarticLocalArrivalIndex v f // x∈quarticLocalArrivalPiece v f i}=
      Nat.card (stabilizer (LocalQuarticPGL v) f) := by
  obtain ⟨g,hg,rfl⟩ := hx
  have e := arrivalPieceEquiv (quarticLocalArrivalCode v f) (quarticLocalArrival v f)
    (quarticLocalArrivalCode_injOn v f hf) (g • f).coeffs
  have h := arrivalFiber_card (localQuarticU v) f (fun y=>y.IsLocalIntegral v)
    (fun u y=>localQuarticU_integral_iff v u.val u.property y) (g • f) hg g rfl
  have he (t : LocalQuarticAdmissible v f×localQuarticU v) :
      quarticLocalArrival v f t=(g • f).coeffs ↔ t.2.val • (t.1.out.val • f)=g • f := by
    constructor
    · intro he
      exact (BinaryQuartic.ofCoeffs_coeffs _).symm.trans
        ((congrArg BinaryQuartic.ofCoeffs he).trans (BinaryQuartic.ofCoeffs_coeffs _))
    · intro he
      exact congrArg BinaryQuartic.coeffs he
  exact (Nat.card_congr e.symm).trans ((Nat.card_congr (Equiv.subtypeEquivRight he)).trans h)

end SelmerRank
