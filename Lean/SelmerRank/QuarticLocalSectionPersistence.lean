import SelmerRank.WeightedMeasureCover
import SelmerRank.QuarticLocalSectionCharts
import SelmerRank.QuarticLocalArrivalPartition

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter MulAction
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticLocalUPiece_chart (n : ℕ) (hn : 1≤n) (j : QuarticLocalUIndex v n) :
    ∃ b : Bool,∃ a : quarticLocalChartResidues v n (quarticChartResidueSet v b),
      ∀ (p : BinaryQuartic (LocalField v)) (y : Fin 5→LocalField v),
      (∃ u∈quarticLocalUPiece v n j,(u.val • p).coeffs=y) ↔
      ∃ z∈quarticLocalUFieldBall v n a.val,(p.transform (quarticLocalUFieldMatrix v b z)).coeffs=y := by
  rcases j with ⟨j,u,rfl⟩
  obtain ⟨x,rfl⟩ := quarticLocalUChartMap_surjective v u
  rcases x with (x|x)
  · refine ⟨false,⟨localVectorResidue v 3 n x.val,x.val,x.property,rfl⟩,?_⟩
    intro p y
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,rfl⟩ := quarticLocalUChartMap_surjective v w
      change quarticLocalUCode v n (quarticLocalUChartMap v z)=
        quarticLocalUCode v n (quarticLocalUChartMap v (.inl x)) at hw
      rw [quarticLocalUCode_apply_chart,quarticLocalUCode_apply_chart] at hw
      rcases z with (z|z) <;> try contradiction
      refine ⟨quarticLocalUFieldVector v z.val,⟨z.val,Sum.inl.inj hw,rfl⟩,?_⟩
      rw [quarticLocalUFieldMatrix_apply0,quarticLocalChart0_transform]
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hm : z∈quarticLocalChart0 v :=
        quarticLocalChart_fiber_subset v n hn _ x.val x.property hz
      refine ⟨quarticLocalUChartMap v (.inl ⟨z,hm⟩),?_,?_⟩
      · change quarticLocalUCode v n (quarticLocalUChartMap v (.inl ⟨z,hm⟩))=
          quarticLocalUCode v n (quarticLocalUChartMap v (.inl x))
        rw [quarticLocalUCode_apply_chart,quarticLocalUCode_apply_chart]
        exact congrArg Sum.inl (show localVectorResidue v 3 n z=localVectorResidue v 3 n x.val from hz)
      · rw [quarticLocalChart0_transform,quarticLocalUFieldMatrix_apply0]
  · refine ⟨true,⟨localVectorResidue v 3 n x.val,x.val,x.property,rfl⟩,?_⟩
    intro p y
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,rfl⟩ := quarticLocalUChartMap_surjective v w
      change quarticLocalUCode v n (quarticLocalUChartMap v z)=
        quarticLocalUCode v n (quarticLocalUChartMap v (.inr x)) at hw
      rw [quarticLocalUCode_apply_chart,quarticLocalUCode_apply_chart] at hw
      rcases z with (z|z)
      · contradiction
      refine ⟨quarticLocalUFieldVector v z.val,⟨z.val,Sum.inr.inj hw,rfl⟩,?_⟩
      rw [quarticLocalUFieldMatrix_apply1,quarticLocalChart1_transform]
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hm : z∈quarticLocalChart1 v :=
        quarticLocalChart_fiber_subset v n hn _ x.val x.property hz
      refine ⟨quarticLocalUChartMap v (.inr ⟨z,hm⟩),?_,?_⟩
      · change quarticLocalUCode v n (quarticLocalUChartMap v (.inr ⟨z,hm⟩))=
          quarticLocalUCode v n (quarticLocalUChartMap v (.inr x))
        rw [quarticLocalUCode_apply_chart,quarticLocalUCode_apply_chart]
        exact congrArg Sum.inr (show localVectorResidue v 3 n z=localVectorResidue v 3 n x.val from hz)
      · rw [quarticLocalChart1_transform,quarticLocalUFieldMatrix_apply1]

namespace QuarticLocalSection
variable {v : FinitePrime K} {f : BinaryQuartic (LocalField v)} (S : QuarticLocalSection v f)

def arrivalAt (s : Fin 2→LocalField v) := quarticSectionModel S.family S.G s

def arrivalOver (s : Fin 2→LocalField v) (t : LocalQuarticAdmissible v f×localQuarticU v) :
    Fin 5→LocalField v := (t.2.val • (t.1.out.val • S.arrivalAt s)).coeffs

def arrivalBlock (i : QuarticLocalArrivalIndex v f) : Set (Fin 5→LocalField v) :=
  {y | ∃ s∈S.domain,∃ u∈quarticLocalUPiece v (quarticLocalUChartDepth v) i.2,
    S.arrivalOver s (i.1,u)=y}

def arrivalUnion : Set (Fin 5→LocalField v) := ⋃ i,S.arrivalBlock i

def integralBlock (i : QuarticLocalArrivalIndex v f) : Set (Fin 5→LocalIntegers v) :=
  (fun x : Fin 5→LocalIntegers v=>fun j=>(x j:LocalField v)) ⁻¹' S.arrivalBlock i

def integralUnion : Set (Fin 5→LocalIntegers v) := ⋃ i,S.integralBlock i

theorem arrivalBlock_chart (i : QuarticLocalArrivalIndex v f) :
    ∃ b : Bool,∃ a : quarticLocalChartResidues v (quarticLocalUChartDepth v) (quarticChartResidueSet v b),
      S.arrivalBlock i=quarticLocalChartRegion v S.family (S.arrivalMatrix i.1) (quarticChartSwap v b)
        (quarticLocalUFieldBall v (quarticLocalUChartDepth v) a.val) S.domain := by
  obtain ⟨b,a,h⟩ := quarticLocalUPiece_chart v (quarticLocalUChartDepth v)
    (Nat.succ_le_succ (Nat.zero_le _)) i.2
  refine ⟨b,a,?_⟩
  have he (x : QuarticChartAxis→LocalField v) :
      quarticChartCoeffs v (S.family.chart (S.arrivalMatrix i.1) (quarticChartSwap v b) x)=
      ((i.1.out.val • S.arrivalAt (x ∘ Sum.inr)).transform
        (quarticLocalUFieldMatrix v b (x ∘ Sum.inl))).coeffs := by
    unfold arrivalAt
    rw [←S.arrivalMatrix_model,quarticSectionModel,S.family.model_center]
    simp only [QuarticChartFamily.chart,quarticFullChartApply,quarticChartCoeffs,Function.comp_assoc,
      Equiv.self_comp_symm,Function.comp_id]
    rfl
  ext y
  constructor
  · rintro ⟨s,hs,hy⟩
    obtain ⟨z,hz,rfl⟩ := (h (i.1.out.val • S.arrivalAt s) y).mp hy
    exact ⟨_,⟨Sum.elim z s,⟨hz,hs⟩,rfl⟩,he (Sum.elim z s)⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x ∘ Sum.inr,hx.2,?_⟩
    rw [he x]
    apply (h (i.1.out.val • S.arrivalAt (x ∘ Sum.inr))
      ((i.1.out.val • S.arrivalAt (x ∘ Sum.inr)).transform
        (quarticLocalUFieldMatrix v b (x ∘ Sum.inl))).coeffs).mpr
    exact ⟨x ∘ Sum.inl,hx.1,rfl⟩

theorem arrivalBlock_clopen (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d)
    (i : QuarticLocalArrivalIndex v f) : IsClopen (S.arrivalBlock i) := by
  obtain ⟨b,a,he⟩ := S.arrivalBlock_chart i
  have h := S.chartPiece i.1 b a d hd hjac
  rw [he]
  exact ⟨h.compact_region.isClosed,h.region_open⟩

theorem arrivalAt_pair (s : Fin 2→LocalField v) :
    quarticFieldVectorPair v (S.arrivalAt s).coeffs=S.family.parameters s := by
  rw [quarticFieldVectorPair,BinaryQuartic.ofCoeffs_coeffs]
  exact quarticSectionModel_invariants S.family S.G S.det_ne_zero s

theorem arrivalAt_smul_pair (s : Fin 2→LocalField v) (g : LocalQuarticPGL v) :
    quarticFieldVectorPair v (g • S.arrivalAt s).coeffs=S.family.parameters s := by
  obtain ⟨a,ha⟩ := Matrix.ProjGenLinGroup.mk_surjective g.unop
  have he : MulOpposite.op (Matrix.ProjGenLinGroup.mk a)=g := MulOpposite.unop_injective ha
  rw [←he,quarticProjective_smul_mk,quarticFieldVectorPair,BinaryQuartic.ofCoeffs_coeffs,
    quarticNormalizedInvariantPair_transform _ _ a.det_ne_zero]
  exact quarticSectionModel_invariants S.family S.G S.det_ne_zero s

theorem arrivalOver_pair (s : Fin 2→LocalField v) (t : LocalQuarticAdmissible v f×localQuarticU v) :
    quarticFieldVectorPair v (S.arrivalOver s t)=S.family.parameters s := by
  rw [arrivalOver,←mul_smul,S.arrivalAt_smul_pair]

theorem arrivalOver_injective (s : Fin 2→LocalField v) (hs : s∈S.domain)
    (t u : LocalQuarticAdmissible v f×localQuarticU v)
    (hc : quarticLocalArrivalCode v f t=quarticLocalArrivalCode v f u)
    (he : S.arrivalOver s t=S.arrivalOver s u) : t=u := by
  have hq := congrArg Prod.fst hc
  change t.1=u.1 at hq
  apply Prod.ext hq
  have hn : (t.1.out.val • S.arrivalAt s).nonsingular := by
    change (t.1.out.val • S.arrivalAt s).discInvariant≠0
    rw [quarticProjective_discInvariant]
    exact S.nonsingular s hs
  unfold arrivalOver at he
  rw [←hq] at he
  have h := congrArg BinaryQuartic.ofCoeffs he
  rw [BinaryQuartic.ofCoeffs_coeffs,BinaryQuartic.ofCoeffs_coeffs] at h
  have hh := congrArg (fun x : QuarticLocalArrivalIndex v f=>x.2.val) hc
  change quarticLocalUCode v _ t.2=quarticLocalUCode v _ u.2 at hh
  exact quarticLocalUCode_smul_injOn v _ le_rfl _ hn _ (by rfl) hh.symm h

theorem arrivalBlock_fiber (s : Fin 2→LocalField v) (hs : s∈S.domain)
    (x : Fin 5→LocalField v) (hx : quarticFieldVectorPair v x=S.family.parameters s)
    (i : QuarticLocalArrivalIndex v f) :
    x∈S.arrivalBlock i ↔ x∈S.arrivalOver s '' (quarticLocalArrivalCode v f ⁻¹' {i}) := by
  constructor
  · rintro ⟨t,ht,u,hu,rfl⟩
    have hts := S.parameters_injOn ht hs ((S.arrivalOver_pair t (i.1,u)).symm.trans hx)
    subst t
    exact ⟨(i.1,u),Prod.ext rfl (Subtype.ext hu),rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have h : quarticLocalArrivalCode v f t=i := ht
    subst i
    exact ⟨s,hs,t.2,rfl,rfl⟩

def arrivalOverEquiv (s : Fin 2→LocalField v) (hs : s∈S.domain) :
    LocalQuarticAdmissible v f×localQuarticU v ≃
      IntegralOrbitArrival (G:=LocalQuarticPGL v) (S.arrivalAt s) (fun y=>y.IsLocalIntegral v) :=
  (admissibleArrivalParamEquiv (localQuarticU v) f (fun x=>x.IsLocalIntegral v)
    (fun u x=>localQuarticU_integral_iff v u.val u.property x)).trans
    (Equiv.subtypeEquivRight (S.same_arrivals s hs))

theorem arrivalBlock_card (s : Fin 2→LocalField v) (hs : s∈S.domain)
    (x : Fin 5→LocalField v) (hx : x∈quarticLocalIntegralOrbit v (S.arrivalAt s)) :
    Nat.card {i : QuarticLocalArrivalIndex v f // x∈S.arrivalBlock i}=
      Nat.card (stabilizer (LocalQuarticPGL v) (S.arrivalAt s)) := by
  obtain ⟨g,hg,rfl⟩ := hx
  let y := g • S.arrivalAt s
  let e := S.arrivalOverEquiv s hs
  have he (t : LocalQuarticAdmissible v f×localQuarticU v) :
      S.arrivalOver s t=y.coeffs ↔ (e t).val • S.arrivalAt s=y := by
    change (t.2.val • (t.1.out.val • S.arrivalAt s)).coeffs=y.coeffs ↔
      (t.2.val*t.1.out.val) • S.arrivalAt s=y
    rw [mul_smul]
    exact ⟨fun h=>(BinaryQuartic.ofCoeffs_coeffs _).symm.trans
      ((congrArg BinaryQuartic.ofCoeffs h).trans (BinaryQuartic.ofCoeffs_coeffs _)),
      congrArg BinaryQuartic.coeffs⟩
  let e₁ := Equiv.subtypeEquivRight (S.arrivalBlock_fiber s hs y.coeffs (S.arrivalAt_smul_pair s g))
  let e₂ := arrivalPieceEquiv _ _ (S.arrivalOver_injective s hs) y.coeffs
  let e₃ := admissibleArrivalFiberEquiv (S.arrivalAt s) (fun x=>x.IsLocalIntegral v) y hg g rfl
  exact Nat.card_congr (e₁.trans (e₂.symm.trans ((e.subtypeEquiv he).trans e₃.symm)))

theorem arrivalUnion_iff (x : Fin 5→LocalField v) :
    x∈S.arrivalUnion ↔ ∃ s∈S.domain,x∈quarticLocalIntegralOrbit v (S.arrivalAt s) := by
  constructor
  · intro hx
    obtain ⟨i,s,hs,u,hu,rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨s,hs,u.val*i.1.out.val,?_,?_⟩
    · rw [mul_smul]
      exact (localQuarticU_integral_iff v u.val u.property _).mpr
        ((S.same_arrivals s hs i.1.out.val).mp i.1.out.property)
    · rw [mul_smul]
      rfl
  · rintro ⟨s,hs,g,hg,rfl⟩
    let e := S.arrivalOverEquiv s hs
    let t := e.symm ⟨g,hg⟩
    have ht : t.2.val*t.1.out.val=g := congrArg Subtype.val (e.apply_symm_apply ⟨g,hg⟩)
    apply Set.mem_iUnion.mpr
    refine ⟨quarticLocalArrivalCode v f t,s,hs,t.2,rfl,?_⟩
    change (t.2.val • (t.1.out.val • S.arrivalAt s)).coeffs=_
    rw [←mul_smul,ht]

include S in
theorem arrivalIndex_finite : Finite (QuarticLocalArrivalIndex v f) := by
  have h₁ := S.integral S.s₀ S.center_mem
  have h₂ := S.nonsingular S.s₀ S.center_mem
  rw [S.center_eq] at h₁ h₂
  let := localQuarticAdmissible_finite v f h₁ h₂
  let := quarticLocalUIndex_finite v (quarticLocalUChartDepth v)
  infer_instance

theorem arrivalAt_stabilizer_persist (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d) :
    ∃ V : Set (Fin 2→LocalField v),IsOpen V ∧ IsCompact V ∧ quarticNormalizedInvariantPair f∈V ∧
      V⊆S.base ∧ ∀ s∈S.domain,S.family.parameters s∈V →
        Nat.card (stabilizer (LocalQuarticPGL v) (S.arrivalAt s))=
          Nat.card (stabilizer (LocalQuarticPGL v) f) := by
  let := S.arrivalIndex_finite
  let σ (s : Fin 2→LocalField v) := (S.arrivalAt s).coeffs
  let m (s : Fin 2→LocalField v) := Nat.card (stabilizer (LocalQuarticPGL v) (S.arrivalAt s))
  have hσ : Continuous σ := quarticSectionModel_coeffs_continuous S.family S.G S.det_ne_zero
  have hc (s : Fin 2→LocalField v) (hs : s∈S.domain) :
      Nat.card {i : QuarticLocalArrivalIndex v f // σ s∈S.arrivalBlock i}=m s := by
    apply S.arrivalBlock_card s hs
    refine ⟨1,?_,?_⟩
    · rw [one_smul]
      exact S.integral s hs
    · rw [one_smul]
  have hev := finiteClopenCover_section_persist S.arrivalBlock (S.arrivalBlock_clopen d hd hjac)
    σ S.s₀ hσ.continuousAt S.domain (S.domain_open.mem_nhds S.center_mem) m hc
  obtain ⟨U,hU,hUs,ho,hcpt⟩ := localFieldVector_compact_open_nhds v hev
  have hsub : U⊆S.domain := fun _ h=>(hU h).1
  refine ⟨S.family.parameters '' U,?_,hcpt.image (QuarticLocalChartPiece.parameter_continuous S.family),
    ⟨S.s₀,hUs,?_⟩,Set.image_mono hsub,?_⟩
  · rw [←S.param_eq]
    exact S.param.isOpen_image_of_subset_source ho (hsub.trans S.domain_subset)
  · rw [←quarticSectionModel_invariants S.family S.G S.det_ne_zero,S.center_eq]
  · rintro s hs ⟨t,ht,he⟩
    have hts := S.parameters_injOn (hsub ht) hs he
    subst s
    have hh : m t=m S.s₀ := (hU ht).2
    have he' : S.arrivalAt S.s₀=f := S.center_eq
    simpa only [m,he'] using hh

theorem integralBlock_measurable (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d)
    (i : QuarticLocalArrivalIndex v f) : MeasurableSet (S.integralBlock i) :=
  (S.arrivalBlock_clopen d hd hjac i).isOpen.measurableSet.preimage
    (show Measurable (fun x : Fin 5→LocalIntegers v=>fun j=>(x j:LocalField v)) by fun_prop)

theorem integralUnion_iff (x : Fin 5→LocalIntegers v) :
    x∈S.integralUnion ↔ (fun j=>(x j:LocalField v))∈S.arrivalUnion := by
  unfold integralUnion integralBlock arrivalUnion
  rw [←Set.preimage_iUnion]
  rfl

theorem integralBlock_card_persist (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d) :
    ∃ V : Set (Fin 2→LocalField v),IsOpen V ∧ IsCompact V ∧ quarticNormalizedInvariantPair f∈V ∧
      V⊆S.base ∧ ∀ x∈S.integralUnion,quarticLocalVectorPair v x∈V →
        Nat.card {i : QuarticLocalArrivalIndex v f // x∈S.integralBlock i}=
          Nat.card (stabilizer (LocalQuarticPGL v) f) := by
  obtain ⟨V,hV,hC,hf,hVB,h⟩ := S.arrivalAt_stabilizer_persist d hd hjac
  refine ⟨V,hV,hC,hf,hVB,?_⟩
  intro x hx hpx
  let y := fun j=>(x j:LocalField v)
  obtain ⟨s,hs,hsy⟩ := (S.arrivalUnion_iff y).mp ((S.integralUnion_iff x).mp hx)
  have hp : quarticLocalVectorPair v x=S.family.parameters s := by
    obtain ⟨g,_,he⟩ := hsy
    change quarticFieldVectorPair v y=_
    rw [←he,S.arrivalAt_smul_pair]
  rw [hp] at hpx
  exact (S.arrivalBlock_card s hs y hsy).trans (h s hs hpx)

theorem integralUnion_clopen (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d) :
    IsClopen S.integralUnion := by
  let := S.arrivalIndex_finite
  have hc : Continuous (fun x : Fin 5→LocalIntegers v=>fun j=>(x j:LocalField v)) := by fun_prop
  have h (i : QuarticLocalArrivalIndex v f) : IsClopen (S.integralBlock i) :=
    (S.arrivalBlock_clopen d hd hjac i).preimage hc
  exact ⟨isClosed_iUnion_of_finite (fun i=>(h i).isClosed),isOpen_iUnion (fun i=>(h i).isOpen)⟩

include S in
theorem arrivalCounts :
    Finite (LocalQuarticAdmissible v f) ∧ Nonempty (LocalQuarticAdmissible v f) ∧
      Nat.card (stabilizer (LocalQuarticPGL v) f)≠0 := by
  have h₁ := S.integral S.s₀ S.center_mem
  have h₂ := S.nonsingular S.s₀ S.center_mem
  rw [S.center_eq] at h₁ h₂
  let := (quarticProjectiveStabilizer_bound f h₂).1
  refine ⟨localQuarticAdmissible_finite v f h₁ h₂,?_,Nat.card_pos.ne'⟩
  exact ⟨admissibleCosetMk (localQuarticU v) f id (fun y=>y.IsLocalIntegral v) 1 (by simpa using h₁)⟩

end QuarticLocalSection
end SelmerRank


