import SelmerRank.QuarticLocalSectionPushforward
import SelmerRank.QuarticLocalFiberRepresentatives
import SelmerRank.QuarticLocalJacobianFactor
import SelmerRank.WeightedCompactFiberCover

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
noncomputable section
open MeasureTheory Set Matrix NumberField WeierstrassCurve MulAction SelmerRank.QuarticPoint
open scoped Classical MatrixGroups NumberField Topology ENNReal BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticLocalPushforwardFactor : ℝ := ‖(1536:LocalField v)‖*(1-(primeNorm v)⁻¹^2)

theorem quarticLocalPairDepth_integral {c : ℕ} {p : Fin 2→LocalField v}
    (hp : p∈quarticLocalPairDepth v c) :
    localValuation v (p 0)≤1 ∧ localValuation v (p 1)≤1 := by
  have ht (n : ℕ) : residueThreshold n≤1 := by
    simpa only [residueThreshold,Int.natCast_zero,neg_zero,WithZero.exp_zero] using
      (residueThreshold_antitone (Nat.zero_le n))
  exact ⟨hp.1.trans (ht _),hp.2.trans (ht _)⟩

/-- The weighted finite-place pushforward on a common neighborhood of
one regular invariant pair. All soluble orbits, all admissible cosets
and all integral chart pieces are included. -/
theorem quarticLocalHaar_patch_of_curve (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic]
    (c : ℕ) (hc : (c:ℤ)=contentAt A v)
    (hp : (![W.a₄,W.a₆] : Fin 2→LocalField v)∈quarticLocalInvariantBase v c) :
    ∃ V : Set (Fin 2→LocalField v),IsOpen V ∧ IsCompact V ∧ ![W.a₄,W.a₆]∈V ∧
      V⊆quarticLocalInvariantBase v c ∧ ∀ D⊆V,MeasurableSet D →
      Measure.map (quarticLocalVectorPair v)
        (((localVectorHaar v 5).restrict (quarticLocalVectorPair v ⁻¹' D)).withDensity
          (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
      ENNReal.ofReal (quarticLocalPushforwardFactor v) • (localFieldVectorHaar v 2).restrict D := by
  let p : Fin 2→LocalField v := ![W.a₄,W.a₆]
  let π := quarticLocalVectorPair v
  let μ := localVectorHaar v 5
  let ν := localFieldVectorHaar v 2
  let w (x : Fin 5→LocalIntegers v) := ENNReal.ofReal (quarticVectorPlaceWeight v A x)
  let : Finite (SolubleOrbit W) := (solubleOrbit_mass_finitePlace v hM W).1
  let : Fintype (SolubleOrbit W) := Fintype.ofFinite _
  obtain ⟨hA,hB⟩ := quarticLocalPairDepth_integral v hp.1.1
  choose R hR hRi using fun o : SolubleOrbit W=>localOrbit_integralRepresentative v W hA hB o
  have hr (o : SolubleOrbit W) : quarticNormalizedInvariantPair (R o).val.val=p := by
    funext i
    fin_cases i
    · exact (R o).val.property.1
    · exact (R o).val.property.2.1
  have hS (o : SolubleOrbit W) : Nonempty (QuarticLocalSection v (R o).val.val) :=
    quarticLocalSection_exists v (R o).val.val (hRi o) (R o).val.property.2.2 (R o).property
  let S (o : SolubleOrbit W) := Classical.choice (hS o)
  choose T hTb hTc hT using fun o : SolubleOrbit W=>(S o).exists_weighted_section A hI c hc
    (by rw [hr o]; exact hp)
  let C (o : SolubleOrbit W) := (T o).integralUnion
  let Z : Set (Fin 5→LocalIntegers v) :=
    {x | quarticDeltaStarData.eval x≠0 ∧ quarticVectorPlaceWeight v A x=0}
  have hπ : Continuous π := quarticLocalVectorPair_continuous v
  have hcov (x : Fin 5→LocalIntegers v) (hx : π x=p) : x∈Z ∨ ∃ o,x∈C o := by
    by_cases hw : quarticVectorPlaceWeight v A x=0
    · refine Or.inl ⟨(quarticLocalVector_deltaStar_ne_zero v x).mpr ?_,hw⟩
      exact ((quarticNormalizedPair_mem_base v c _).mp (by change π x∈_; rw [hx]; exact hp)).1
    · obtain ⟨o,g,hg,he⟩ := localOrbit_weightFiber_cover v W A c R hR hp x hx hw
      refine Or.inr ⟨o,((T o).integralUnion_center_iff x (hx.trans (hr o).symm)).mpr ⟨g,?_⟩⟩
      exact (BinaryQuartic.ofCoeffs_coeffs _).symm.trans (congrArg BinaryQuartic.ofCoeffs he)
  have hdis (o u : SolubleOrbit W) (hne : o≠u) (x : Fin 5→LocalIntegers v)
      (hx : π x=p) (ho : x∈C o) (hu : x∈C u) : False := by
    have hne' : localOrbitClass v W (R o)≠localOrbitClass v W (R u) := by rwa [hR o,hR u]
    have hd := localOrbit_integralOrbits_disjoint v W (R o) (R u) hne'
    obtain ⟨g,hg⟩ := ((T o).integralUnion_center_iff x (hx.trans (hr o).symm)).mp ho
    obtain ⟨t,ht⟩ := ((T u).integralUnion_center_iff x (hx.trans (hr u).symm)).mp hu
    let y : Fin 5→LocalField v := fun i=>(x i:LocalField v)
    have hmem (o : SolubleOrbit W) (g : LocalQuarticPGL v)
        (hg : g • (R o).val.val=quarticLocalVectorModel v x) :
        y∈quarticLocalIntegralOrbit v (R o).val.val :=
      ⟨g,hg.symm ▸ quarticLocalVectorModel_integral v x,
        (congrArg BinaryQuartic.coeffs hg).trans (BinaryQuartic.coeffs_ofCoeffs _)⟩
    exact Set.disjoint_left.mp hd (hmem o g hg) (hmem u t ht)
  obtain ⟨U,hUo,hUp,hU,hUd⟩ := compactFiber_disjoint_cover π hπ p C hTc Z
    (quarticLocalWeight_zero_regular_open v A) hcov hdis
  let Q := (U ∩ quarticLocalInvariantBase v c) ∩ ⋂ o : SolubleOrbit W,(T o).base
  have hQo : IsOpen Q := (hUo.inter (quarticLocalInvariantBase_isOpen v c)).inter
    (isOpen_iInter_of_finite fun o=>(T o).base_open)
  have hQp : p∈Q := ⟨⟨hUp,hp⟩,Set.mem_iInter.mpr fun o=>(hr o) ▸ (T o).center_base⟩
  obtain ⟨V,hVo,hVc,hVp,hVQ⟩ := localFieldVector_compactOpen_nhds v 2 p Q hQo hQp
  refine ⟨V,hVo,hVc,hVp,fun _ hx=>(hVQ hx).1.2,?_⟩
  intro D hDV hD
  let E (o : SolubleOrbit W) := C o∩π ⁻¹' D
  have hE (o : SolubleOrbit W) : MeasurableSet (E o) :=
    (hTc o).isOpen.measurableSet.inter (hD.preimage hπ.measurable)
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro o u hne
    have hsub (i : SolubleOrbit W) : E i⊆C i∩π ⁻¹' U :=
      fun _ hx=>⟨hx.1,(hVQ (hDV hx.2)).1.1⟩
    exact (hUd hne).mono (hsub o) (hsub u)
  have hwR : (μ.restrict (⋃ o,E o)).withDensity w=(μ.restrict (π ⁻¹' D)).withDensity w := by
    apply withDensity_restrict_eq_of_zero_outside μ w (MeasurableSet.iUnion hE) (hD.preimage hπ.measurable)
    · exact Set.iUnion_subset fun _=>Set.inter_subset_right
    · intro x hx hno
      rcases hU x ((hVQ (hDV hx)).1.1) with hZ|⟨o,ho⟩
      · exact (congrArg ENNReal.ofReal hZ.2).trans ENNReal.ofReal_zero
      · exact (hno (Set.mem_iUnion.mpr ⟨o,ho,hx⟩)).elim
  let k (o : SolubleOrbit W) : ℝ≥0∞ :=
    (Nat.card (stabilizer (LocalQuarticPGL v) (R o).val.val):ℝ≥0∞)⁻¹*
      ENNReal.ofReal (‖(3072:LocalField v)‖*(1-(primeNorm v)⁻¹^2))
  have hsum := finiteDisjointCover_map_withDensity μ ν π hπ.measurable w E D hE hEd k
    (fun o=>hT o D (fun _ hx=>Set.mem_iInter.mp (hVQ (hDV hx)).2 o) hD)
  rw [hwR] at hsum
  have hk : (∑ o,k o)=ENNReal.ofReal (quarticLocalPushforwardFactor v) := by
    unfold k quarticLocalPushforwardFactor
    have hnn : 0≤primeNorm v ^ localNatOrder v 2 := pow_nonneg (primeNorm_pos v).le _
    have hm := localOrbit_representatives_mass v W R hM
    rw [tsum_fintype] at hm
    rw [←Finset.sum_mul,hm,←ENNReal.ofReal_mul hnn]
    congr 1
    calc
      primeNorm v ^ localNatOrder v 2 * (‖(3072:LocalField v)‖*(1-(primeNorm v)⁻¹^2)) =
          (‖(3072:LocalField v)‖*primeNorm v ^ localNatOrder v 2)*(1-(primeNorm v)⁻¹^2) := by ring
      _ = _ := by rw [quarticLocalJacobian_mass_factor]
  rw [hk] at hsum
  exact hsum

theorem quarticLocalHaar_patch (A : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (p : Fin 2→LocalField v) (c : ℕ) (hc : (c:ℤ)=contentAt A v)
    (hp : p∈quarticLocalInvariantBase v c) :
    ∃ V : Set (Fin 2→LocalField v),IsOpen V ∧ IsCompact V ∧ p∈V ∧
      V⊆quarticLocalInvariantBase v c ∧ ∀ D⊆V,MeasurableSet D →
      Measure.map (quarticLocalVectorPair v)
        (((localVectorHaar v 5).restrict (quarticLocalVectorPair v ⁻¹' D)).withDensity
          (fun x=>ENNReal.ofReal (quarticVectorPlaceWeight v A x))) =
      ENNReal.ofReal (quarticLocalPushforwardFactor v) • (localFieldVectorHaar v 2).restrict D := by
  let W := quarticLocalShortCurve v p
  let : W.IsElliptic := quarticLocalShortCurve_elliptic v p hp.2
  have he : (![W.a₄,W.a₆] : Fin 2→LocalField v)=p := by
    funext i
    fin_cases i <;> rfl
  have h := quarticLocalHaar_patch_of_curve v A hI hM W c hc (he.symm ▸ hp)
  rwa [he] at h

end SelmerRank
