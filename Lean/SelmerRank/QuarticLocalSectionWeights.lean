import SelmerRank.QuarticLocalSectionCharts

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Matrix.ProjGenLinGroup MulOpposite Set
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K}

theorem quarticLocalU_smul_of_localGL2 (H : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hH : localGL2 v H) :
    ∃ u : localQuarticU v,∀ z : BinaryQuartic (LocalField v),u.val • z=z.transform H := by
  let g := GeneralLinearGroup.mkOfDetNeZero H (localGL2_det_ne_zero v hH)
  let u : LocalQuarticPGL v := op (ProjGenLinGroup.mk g)
  have hu : u∈localQuarticU v := by
    apply (localQuarticU_mem_mk v g).mpr
    exact (localProjectiveRightRel_one_iff v H).mpr ⟨1,one_ne_zero,H,hH,by rw [one_smul]⟩
  refine ⟨⟨u,hu⟩,?_⟩
  intro z
  exact quarticProjective_smul_mk z g

namespace QuarticLocalSection
variable {f : BinaryQuartic (LocalField v)} (S : QuarticLocalSection v f)

theorem chartModel_arrival (q : LocalQuarticAdmissible v f)
    (b : Bool)
    (a : quarticLocalChartResidues v (quarticLocalUChartDepth v) (quarticChartResidueSet v b))
    (x : QuarticChartAxis→LocalField v)
    (hx : x ∘ Sum.inl∈quarticLocalUFieldBall v (quarticLocalUChartDepth v) a.val) :
    ∃ u : localQuarticU v,
      ((S.family.model x).transform (S.arrivalMatrix q)).transform
        (quarticChartGroupPart x*quarticChartSwap v b) =
        u.val • (q.out.val • quarticSectionModel S.family S.G (x ∘ Sum.inr)) := by
  let n := quarticLocalUChartDepth v
  let H := quarticChartGroupPart x*quarticChartSwap v b
  have hH := quarticLocalUFieldMatrix_integral v n
    (Nat.succ_le_succ (Nat.zero_le _)) b a (x ∘ Sum.inl) hx
  change localGL2 v H at hH
  obtain ⟨u,hu⟩ := quarticLocalU_smul_of_localGL2 H hH
  let s := x ∘ Sum.inr
  let p := quarticSectionModel S.family S.G s
  refine ⟨u,?_⟩
  calc
    ((S.family.model x).transform (S.arrivalMatrix q)).transform H =
        (quarticSectionModel S.family (S.arrivalMatrix q) s).transform H :=
      congrArg (fun t : BinaryQuartic (LocalField v)=>(t.transform (S.arrivalMatrix q)).transform H)
        (S.family.model_center x).symm
    _ = (q.out.val • p).transform H :=
      congrArg (fun t : BinaryQuartic (LocalField v)=>t.transform H) (S.arrivalMatrix_model q s)
    _ = u.val • (q.out.val • p) := (hu (q.out.val • p)).symm

theorem arrivalModel_integral_weight (q : LocalQuarticAdmissible v f) (u : localQuarticU v)
    (s : Fin 2→LocalField v) (hs : s∈S.domain) (c : ℤ)
    (hpair : let p := quarticSectionModel S.family S.G s
      localValuation v p.normalizedA≤1 ∧ localValuation v p.normalizedB≤1 ∧ quarticPlaceContent v p=c) :
    let p := u.val • (q.out.val • quarticSectionModel S.family S.G s)
    p.IsLocalIntegral v ∧ quarticPlaceWeight v c p=1/Nat.card (LocalQuarticAdmissible v f) := by
  let p := quarticSectionModel S.family S.G s
  let l : LocalQuarticPGL v := u.val*q.out.val
  have hq : (q.out.val • p).IsLocalIntegral v :=
    (S.same_arrivals s hs q.out.val).mp q.out.property
  have hi : (l • p).IsLocalIntegral v := by
    change ((u.val*q.out.val) • p).IsLocalIntegral v
    rw [mul_smul]
    exact (localQuarticU_integral_iff v u.val u.property _).mpr hq
  change (u.val • (q.out.val • p)).IsLocalIntegral v ∧ quarticPlaceWeight v c (u.val • (q.out.val • p))=_
  rw [←mul_smul]
  obtain ⟨ha,hb,hc⟩ := hpair
  refine ⟨hi,?_⟩
  have hw := quarticLocalOrbit_arrivalWeight v c p
    (quarticSectionModel_soluble S.family S.G S.det_ne_zero s) ha hb hc l hi
  have hcard : Nat.card (LocalQuarticAdmissible v f)=Nat.card (LocalQuarticAdmissible v p) :=
    Nat.card_congr (quarticLocalAdmissibleCongruentEquiv v f p (S.same_arrivals s hs))
  rw [←hcard] at hw
  exact hw

theorem chartModel_integral_weight (q : LocalQuarticAdmissible v f)
    (b : Bool)
    (a : quarticLocalChartResidues v (quarticLocalUChartDepth v) (quarticChartResidueSet v b))
    (c : ℤ)
    (hpair : ∀ s∈S.domain, let x := quarticSectionModel S.family S.G s
      localValuation v x.normalizedA≤1 ∧ localValuation v x.normalizedB≤1 ∧ quarticPlaceContent v x=c)
    (x : QuarticChartAxis→LocalField v)
    (hx : x∈quarticChartBox v (quarticLocalUFieldBall v (quarticLocalUChartDepth v) a.val) S.domain) :
    let F := ((S.family.model x).transform (S.arrivalMatrix q)).transform
      (quarticChartGroupPart x*quarticChartSwap v b)
    F.IsLocalIntegral v ∧ quarticPlaceWeight v c F=1/Nat.card (LocalQuarticAdmissible v f) := by
  obtain ⟨u,hu⟩ := S.chartModel_arrival q b a x hx.1
  dsimp only
  rw [hu]
  exact S.arrivalModel_integral_weight q u _ hx.2 c (hpair _ hx.2)

theorem chart_weighted_pushforward (q : LocalQuarticAdmissible v f)
    (b : Bool)
    (a : quarticLocalChartResidues v (quarticLocalUChartDepth v) (quarticChartResidueSet v b))
    (A : IntegralContent K) (hI : IgusaLocalChangeOfVariablesInput K)
    (d : ℝ) (hd : 0<d) (hjac : ∀ s∈S.domain,‖S.family.jac s‖=d)
    (hpair : ∀ s∈S.domain, let x := quarticSectionModel S.family S.G s
      localValuation v x.normalizedA≤1 ∧ localValuation v x.normalizedB≤1 ∧ quarticPlaceContent v x=contentAt A v) :
    let D := quarticLocalUFieldBall v (quarticLocalUChartDepth v) a.val
    Measure.map (quarticLocalVectorPair v)
      (((localVectorHaar v 5).restrict
        (quarticIntegralChartRegion v S.family (S.arrivalMatrix q) (quarticChartSwap v b) D S.domain)).withDensity
        (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
      (ENNReal.ofReal ((1:ℝ)/Nat.card (LocalQuarticAdmissible v f)) *
        ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D) •
          (localFieldVectorHaar v 2).restrict S.base := by
  exact (S.chartPiece q b a d hd hjac).weighted_map_of_model hI A _
    (S.chartModel_integral_weight q b a (contentAt A v) hpair)

end QuarticLocalSection
end SelmerRank
