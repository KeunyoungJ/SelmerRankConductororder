import SelmerRank.QuarticLocalSectionCharts
import SelmerRank.QuarticLocalInvariantBase

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Set Filter
open scoped Classical NumberField Topology

namespace SelmerRank.QuarticLocalSection
variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K}
variable {f : BinaryQuartic (LocalField v)} (S : QuarticLocalSection v f)

def restrict (T : Set (Fin 2→LocalField v)) (ho : IsOpen T) (hc : IsCompact T)
    (hs : S.s₀∈T) (hT : T⊆S.domain) : QuarticLocalSection v f where
  family := S.family
  G := S.G
  det_ne_zero := S.det_ne_zero
  s₀ := S.s₀
  center_eq := S.center_eq
  param := S.param
  param_eq := S.param_eq
  domain := T
  domain_open := ho
  domain_compact := hc
  center_mem := hs
  domain_subset := hT.trans S.domain_subset
  jac_ne_zero := fun s hs=>S.jac_ne_zero s (hT hs)
  nonsingular := fun s hs=>S.nonsingular s (hT hs)
  integral := fun s hs=>S.integral s (hT hs)
  same_arrivals := fun s hs=>S.same_arrivals s (hT hs)

def restrictBase (B : Set (Fin 2→LocalField v)) (ho : IsOpen B) (hc : IsCompact B)
    (hcenter : quarticNormalizedInvariantPair f∈B) : QuarticLocalSection v f := by
  let T := S.domain∩S.family.parameters⁻¹' B
  have hcont := QuarticLocalChartPiece.parameter_continuous S.family
  have hs : S.s₀∈T := by
    refine ⟨S.center_mem,?_⟩
    change S.family.parameters S.s₀∈B
    rw [←quarticSectionModel_invariants S.family S.G S.det_ne_zero,S.center_eq]
    exact hcenter
  exact S.restrict T (S.domain_open.inter (ho.preimage hcont))
    (S.domain_compact.inter_right (hc.isClosed.preimage hcont)) hs inter_subset_left

theorem restrictBase_base (B : Set (Fin 2→LocalField v)) (ho : IsOpen B) (hc : IsCompact B)
    (hcenter : quarticNormalizedInvariantPair f∈B) (hB : B⊆S.base) :
    (S.restrictBase B ho hc hcenter).base=B := by
  change S.family.parameters '' (S.domain∩S.family.parameters⁻¹' B)=B
  rw [Set.image_inter_preimage]
  exact Set.inter_eq_self_of_subset_right hB

/-- Shrink an actual local section so its parameter Jacobian has fixed
norm and all invariant pairs have the chosen content. -/
theorem exists_content_region (S : QuarticLocalSection v f) (c : ℕ)
    (hc : quarticNormalizedInvariantPair f∈quarticLocalInvariantBase v c) :
    ∃ T : QuarticLocalSection v f, T.base⊆quarticLocalInvariantBase v c ∧
      ∃ d : ℝ,0<d ∧ ∀ s∈T.domain,‖T.family.jac s‖=d := by
  let d := ‖S.family.jac S.s₀‖
  have hd : 0<d := norm_pos_iff.mpr (S.jac_ne_zero S.s₀ S.center_mem)
  let U := (S.domain ∩ S.family.parameters ⁻¹' quarticLocalInvariantBase v c) ∩
    {s | ‖S.family.jac s‖=d}
  have ho : IsOpen U := (S.domain_open.inter ((quarticLocalInvariantBase_isOpen v c).preimage
    (QuarticLocalChartPiece.parameter_continuous S.family))).inter
      (QuarticLocalChartPiece.norm_level_open (quarticSectionJac_continuous S.family) hd.ne')
  have hs : S.s₀∈U := by
    refine ⟨⟨S.center_mem,?_⟩,rfl⟩
    change S.family.parameters S.s₀∈quarticLocalInvariantBase v c
    rw [←quarticSectionModel_invariants S.family S.G S.det_ne_zero,S.center_eq]
    exact hc
  obtain ⟨T,hTo,hTc,hsT,hTU⟩ := localFieldVector_compactOpen_nhds v 2 S.s₀ U ho hs
  refine ⟨S.restrict T hTo hTc hsT (fun _ h=>(hTU h).1.1),?_,d,hd,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact (hTU hs).1.2
  · intro s hs
    exact (hTU hs).2

theorem integral_pair_of_base (c : ℕ) (hbase : S.base⊆quarticLocalInvariantBase v c)
    (s : Fin 2→LocalField v) (hs : s∈S.domain) :
    let p := quarticSectionModel S.family S.G s
    localValuation v p.normalizedA≤1 ∧ localValuation v p.normalizedB≤1 ∧ quarticPlaceContent v p=c := by
  let p := quarticSectionModel S.family S.G s
  apply ((quarticNormalizedPair_mem_base v c p).mp ?_).2
  rw [quarticSectionModel_invariants S.family S.G S.det_ne_zero]
  exact hbase ⟨s,hs,rfl⟩

end SelmerRank.QuarticLocalSection
