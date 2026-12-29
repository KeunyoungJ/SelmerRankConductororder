import SelmerRank.QuarticLocalSectionPersistence
import SelmerRank.QuarticLocalUResidueCells
import SelmerRank.QuarticLocalSectionRestriction
import SelmerRank.QuarticLocalSectionWeights

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option Elab.async false
noncomputable section
open MeasureTheory Set MulAction
open scoped Classical MatrixGroups NumberField Topology ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticLocalUIndex_mass (n : ℕ) (hn : 1≤n) :
    (Nat.card (QuarticLocalUIndex v n):ℝ)/primeNorm v^(n*3)=1-(primeNorm v)⁻¹^2 := by
  let := quarticLocalChartResidues_finite v n (quarticResidueChart0 (k:=LocalResidue v))
  let := quarticLocalChartResidues_finite v n (quarticResidueChart1 (k:=LocalResidue v))
  rw [←Nat.card_congr (quarticLocalResidueCellEquiv v n),Nat.card_sum,Nat.cast_add]
  exact quarticLocalChartResidues_mass_sum v n hn

theorem quarticLocalUFieldBall_mass_ennreal (n : ℕ) (a : QuarticLocalUChartResidue v n) :
    localFieldVectorHaar v 3 (quarticLocalUFieldBall v n a)=ENNReal.ofReal (1/primeNorm v^(n*3)) := by
  rw [←quarticLocalUFieldBall_mass v n a,Measure.real_def,
    ENNReal.ofReal_toReal (quarticLocalUFieldBall_open_compact v n a).2.measure_lt_top.ne]

namespace QuarticLocalSection
variable {v : FinitePrime K} {f : BinaryQuartic (LocalField v)} (S : QuarticLocalSection v f)

def integralBlockFactor (v : FinitePrime K) (f : BinaryQuartic (LocalField v)) : ℝ≥0∞ :=
  ENNReal.ofReal ((1:ℝ)/Nat.card (LocalQuarticAdmissible v f)) *
    ENNReal.ofReal ‖(3072:LocalField v)‖ *
      ENNReal.ofReal (1/primeNorm v^(quarticLocalUChartDepth v*3))

include S in
theorem integralBlockFactor_total [Fintype (QuarticLocalArrivalIndex v f)] :
    (∑ _ : QuarticLocalArrivalIndex v f,integralBlockFactor v f)=
    ENNReal.ofReal (‖(3072:LocalField v)‖ * (1-(primeNorm v)⁻¹^2)) := by
  let := S.arrivalCounts.1
  let := S.arrivalCounts.2.1
  let := quarticLocalUIndex_finite v (quarticLocalUChartDepth v)
  let n := quarticLocalUChartDepth v
  let N := Nat.card (LocalQuarticAdmissible v f)
  let M := Nat.card (QuarticLocalUIndex v n)
  have hN : (0:ℝ)<N := by exact_mod_cast (Nat.card_pos (α:=LocalQuarticAdmissible v f))
  have hq : 0<primeNorm v := primeNorm_pos v
  have hvol := quarticLocalUIndex_mass v n (Nat.succ_le_succ (Nat.zero_le _))
  have he : ((N*M:ℕ):ℝ) * (1/N * ‖(3072:LocalField v)‖ * (1/primeNorm v^(n*3)))=
      ‖(3072:LocalField v)‖ * (1-(primeNorm v)⁻¹^2) := by
    rw [←hvol,Nat.cast_mul]
    change (N:ℝ)*M*(1/N*‖(3072:LocalField v)‖*(1/primeNorm v^(n*3)))=‖(3072:LocalField v)‖*(M/primeNorm v^(n*3))
    field_simp
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.card_prod,←he,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  rfl

theorem arrivalUnion_integral_weight (A : IntegralContent K)
    (hpair : ∀ s∈S.domain, let p := S.arrivalAt s
      localValuation v p.normalizedA≤1 ∧ localValuation v p.normalizedB≤1 ∧ quarticPlaceContent v p=contentAt A v)
    (y : Fin 5→LocalField v) (hy : y∈S.arrivalUnion) :
    (BinaryQuartic.ofCoeffs y).IsLocalIntegral v ∧
      quarticPlaceWeight v (contentAt A v) (BinaryQuartic.ofCoeffs y)=
        1/Nat.card (LocalQuarticAdmissible v f) := by
  obtain ⟨s,hs,g,hg,rfl⟩ := (S.arrivalUnion_iff y).mp hy
  rw [BinaryQuartic.ofCoeffs_coeffs]
  obtain ⟨hA,hB,hc⟩ := hpair s hs
  have hw := quarticLocalOrbit_arrivalWeight v (contentAt A v) (S.arrivalAt s)
    (quarticSectionModel_soluble S.family S.G S.det_ne_zero s) hA hB hc g hg
  have he : Nat.card (LocalQuarticAdmissible v f)=Nat.card (LocalQuarticAdmissible v (S.arrivalAt s)) :=
    Nat.card_congr (quarticLocalAdmissibleCongruentEquiv v f (S.arrivalAt s) (S.same_arrivals s hs))
  exact ⟨hg,hw.trans (by rw [he])⟩

theorem integralBlock_pushforward (A : IntegralContent K) (hI : IgusaLocalChangeOfVariablesInput K)
    (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d)
    (hpair : ∀ s∈S.domain, let p := S.arrivalAt s
      localValuation v p.normalizedA≤1 ∧ localValuation v p.normalizedB≤1 ∧ quarticPlaceContent v p=contentAt A v)
    (i : QuarticLocalArrivalIndex v f) :
    Measure.map (quarticLocalVectorPair v)
      (((localVectorHaar v 5).restrict (S.integralBlock i)).withDensity
        (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
      integralBlockFactor v f • (localFieldVectorHaar v 2).restrict S.base := by
  obtain ⟨b,a,he⟩ := S.arrivalBlock_chart i
  unfold integralBlock
  rw [he,integralBlockFactor,←quarticLocalUFieldBall_mass_ennreal v (quarticLocalUChartDepth v) a.val]
  exact S.chart_weighted_pushforward i.1 b a A hI d hd hjac hpair

theorem integralUnion_pushforward_near (A : IntegralContent K) (hI : IgusaLocalChangeOfVariablesInput K)
    (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d)
    (hpair : ∀ s∈S.domain, let p := S.arrivalAt s
      localValuation v p.normalizedA≤1 ∧ localValuation v p.normalizedB≤1 ∧ quarticPlaceContent v p=contentAt A v) :
    ∃ V : Set (Fin 2→LocalField v), IsOpen V ∧ IsCompact V ∧ quarticNormalizedInvariantPair f∈V ∧
      V⊆S.base ∧ ∀ D⊆V,MeasurableSet D →
      Measure.map (quarticLocalVectorPair v)
        (((localVectorHaar v 5).restrict (S.integralUnion ∩ quarticLocalVectorPair v ⁻¹' D)).withDensity
          (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
        ((Nat.card (stabilizer (LocalQuarticPGL v) f):ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (‖(3072:LocalField v)‖*(1-(primeNorm v)⁻¹^2))) •
          (localFieldVectorHaar v 2).restrict D := by
  let := S.arrivalIndex_finite
  let : Fintype (QuarticLocalArrivalIndex v f) := Fintype.ofFinite _
  obtain ⟨V,hVo,hVc,hf,hVB,hm⟩ := S.integralBlock_card_persist d hd hjac
  refine ⟨V,hVo,hVc,hf,hVB,?_⟩
  intro D hDV hD
  have h := finiteCover_map_withDensity_cut (localVectorHaar v 5) (localFieldVectorHaar v 2)
    (quarticLocalVectorPair v) (quarticLocalVectorPair_continuous v).measurable
    (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))
    S.integralBlock S.integralUnion S.base D (S.integralBlock_measurable d hd hjac)
    (S.integralUnion_clopen d hd hjac).isOpen.measurableSet hD (Set.subset_iUnion S.integralBlock)
    (Nat.card (stabilizer (LocalQuarticPGL v) f)) S.arrivalCounts.2.2
    (fun x hx hy=>hm x hx (hDV hy)) (fun _=>integralBlockFactor v f)
    (S.integralBlock_pushforward A hI d hd hjac hpair)
  rw [S.integralBlockFactor_total,Set.inter_eq_self_of_subset_right (hDV.trans hVB)] at h
  exact h

theorem integralUnion_restrictBase (B : Set (Fin 2→LocalField v)) (ho : IsOpen B) (hc : IsCompact B)
    (hcenter : quarticNormalizedInvariantPair f∈B) :
    (S.restrictBase B ho hc hcenter).integralUnion=S.integralUnion ∩ quarticLocalVectorPair v ⁻¹' B := by
  let T := S.restrictBase B ho hc hcenter
  ext x
  let y := fun j=>(x j:LocalField v)
  rw [T.integralUnion_iff,T.arrivalUnion_iff,Set.mem_inter_iff,S.integralUnion_iff,S.arrivalUnion_iff]
  change (∃ s∈S.domain ∩ S.family.parameters ⁻¹' B,y∈quarticLocalIntegralOrbit v (S.arrivalAt s)) ↔
    (∃ s∈S.domain,y∈quarticLocalIntegralOrbit v (S.arrivalAt s)) ∧ quarticFieldVectorPair v y∈B
  have he (s : Fin 2→LocalField v) (hs : y∈quarticLocalIntegralOrbit v (S.arrivalAt s)) :
      quarticFieldVectorPair v y=S.family.parameters s := by
    obtain ⟨g,_,hg⟩ := hs
    rw [←hg,S.arrivalAt_smul_pair]
  constructor
  · rintro ⟨s,⟨hs,hb⟩,hy⟩
    exact ⟨⟨s,hs,hy⟩,(he s hy).symm ▸ (show S.family.parameters s∈B from hb)⟩
  · rintro ⟨⟨s,hs,hy⟩,hb⟩
    rw [he s hy] at hb
    exact ⟨s,⟨hs,hb⟩,hy⟩

theorem exists_weighted_section (S : QuarticLocalSection v f)
    (A : IntegralContent K) (hI : IgusaLocalChangeOfVariablesInput K) (c : ℕ) (hc : (c:ℤ)=contentAt A v)
    (hbase : quarticNormalizedInvariantPair f∈quarticLocalInvariantBase v c) :
    ∃ T : QuarticLocalSection v f,T.base⊆quarticLocalInvariantBase v c ∧ IsClopen T.integralUnion ∧
      ∀ D⊆T.base,MeasurableSet D →
      Measure.map (quarticLocalVectorPair v)
        (((localVectorHaar v 5).restrict (T.integralUnion ∩ quarticLocalVectorPair v ⁻¹' D)).withDensity
          (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
        ((Nat.card (stabilizer (LocalQuarticPGL v) f):ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (‖(3072:LocalField v)‖*(1-(primeNorm v)⁻¹^2))) •
          (localFieldVectorHaar v 2).restrict D := by
  obtain ⟨R,hR,d,hd,hjac⟩ := S.exists_content_region c hbase
  have hp (s : Fin 2→LocalField v) (hs : s∈R.domain) :
      let p := R.arrivalAt s
      localValuation v p.normalizedA≤1 ∧ localValuation v p.normalizedB≤1 ∧
        quarticPlaceContent v p=contentAt A v := by
    rw [←hc]
    exact R.integral_pair_of_base c hR s hs
  obtain ⟨V,ho,hcp,hcenter,hV,h⟩ := R.integralUnion_pushforward_near A hI d hd hjac hp
  let T := R.restrictBase V ho hcp hcenter
  have ht : T.base=V := R.restrictBase_base V ho hcp hcenter hV
  have ht' : T.integralUnion=R.integralUnion ∩ quarticLocalVectorPair v ⁻¹' V :=
    R.integralUnion_restrictBase V ho hcp hcenter
  refine ⟨T,ht.symm ▸ hV.trans hR,?_,?_⟩
  · exact T.integralUnion_clopen d hd (fun s hs=>hjac s hs.1)
  · intro D hD hm
    rw [ht] at hD
    rw [ht',Set.inter_assoc,←Set.preimage_inter,Set.inter_eq_self_of_subset_right hD]
    exact h D hD hm

theorem integralUnion_center_iff (x : Fin 5→LocalIntegers v)
    (hx : quarticLocalVectorPair v x=quarticNormalizedInvariantPair f) :
    x∈S.integralUnion ↔ ∃ g : LocalQuarticPGL v,g • f=quarticLocalVectorModel v x := by
  let y := fun j=>(x j:LocalField v)
  rw [S.integralUnion_iff,S.arrivalUnion_iff]
  have h0 : S.arrivalAt S.s₀=f := S.center_eq
  constructor
  · rintro ⟨s,hs,g,hg,he⟩
    have hpair := S.arrivalAt_smul_pair s g
    rw [he] at hpair
    have hp : S.family.parameters s=S.family.parameters S.s₀ := by
      rw [←hpair,←quarticSectionModel_invariants S.family S.G S.det_ne_zero S.s₀,S.center_eq]
      exact hx
    have hss := S.parameters_injOn hs S.center_mem hp
    rw [hss,h0] at he
    exact ⟨g,(BinaryQuartic.ofCoeffs_coeffs _).symm.trans (congrArg BinaryQuartic.ofCoeffs he)⟩
  · rintro ⟨g,hg⟩
    refine ⟨S.s₀,S.center_mem,g,?_,?_⟩
    · rw [h0,hg]
      exact quarticLocalVectorModel_integral v x
    · rw [h0,hg]
      exact BinaryQuartic.coeffs_ofCoeffs y

end QuarticLocalSection
end SelmerRank


