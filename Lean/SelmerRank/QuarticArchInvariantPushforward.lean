import SelmerRank.QuarticArchWeightedTupleMass

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart
/- Identify the translated matrix windows with the actual opposite projective group action. -/
section


attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper completionCharZero
variable {K : Type} [Field K] [NumberField K]

def translate (g : QuarticArchGroup K) : ArchMatrix K :=
  fun v=>(quarticProjectiveRepresentative (g v).unop).val

theorem translate_det (g : QuarticArchGroup K) (v : InfinitePlace K) :
    (translate g v).det≠0 := (quarticProjectiveRepresentative _).det_ne_zero

def model (z : ArchVector K 5) : QuarticArchSpace K :=
  fun v=>BinaryQuartic.ofCoeffs (z v)

theorem place_graph_pair (v : InfinitePlace K) (σ b : Bool) (hb : archLabelAllowed v σ b)
    (t : ℝ) (ht : 0<t) (p : Fin 2→v.Completion) (hp : p∈placeBase v σ)
    (q : BinaryQuartic v.Completion) (hq : placeGraph v t b p q) :
    quarticNormalizedInvariantPair q=p := by
  let : (shortCurve p).IsElliptic := shortCurve_elliptic p hp.1
  let d : {b // archLabelAllowed v (archCurveLabel v (shortCurve p)) b} :=
    ⟨b,by rw [hp.2]; exact hb⟩
  let f := uniformArchFiber v (shortCurve p) t ht d
  have hf : q=f.val.val := archCurveGraph_unique v (shortCurve p) q _ hq
    (uniformArchFiber_graph v (shortCurve p) t ht d)
  rw [hf]
  funext i
  fin_cases i
  · exact f.val.property.1
  · exact f.val.property.2.1

theorem tupleWindow_iff (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) (z : ArchVector K 5) :
    z∈tupleWindow σ (fun v=>(b v).val) t (translate g) ↔
      tuplePair z∈tupleBase σ ∧ ∃ r : QuarticArchSpace K,
        (∀ v,placeGraph v t (b v).val (tuplePair z v) (r v)) ∧
        g⁻¹ • model z∈quarticArchSmallWindowOrbit r := by
  constructor
  · intro hz
    choose p hp r hr x hx he using fun v=>show ∃ p∈placeBase v (σ v),
      ∃ r,placeGraph v t (b v).val p r ∧ ∃ x∈quarticArchWindowBox v.Completion,
        ((r.transform (quarticArchWindowMatrix x)).transform (translate g v)).coeffs=z v
      from hz v trivial
    let u : QuarticArchWindowParameters K := fun v=>⟨x v,hx v⟩
    have heq : tuplePair z=p := by
      funext v
      change pair (z v)=p v
      rw [←he v,pair,BinaryQuartic.ofCoeffs_coeffs,
        quarticNormalizedInvariantPair_transform _ _ (translate_det g v),
        quarticNormalizedInvariantPair_transform _ _ (quarticArchWindowMatrix_det (u v))]
      exact place_graph_pair v (σ v) (b v).val (b v).property t ht (p v) (hp v) (r v) (hr v)
    rw [heq]
    refine ⟨fun v _=>hp v,r,hr,quarticArchWindowChart u,
      fun v _=>⟨u v,rfl⟩,eq_inv_smul_iff.mpr ?_⟩
    funext v
    change ((quarticArchWindowChart u • r) v).transform (translate g v)=BinaryQuartic.ofCoeffs (z v)
    rw [quarticArchWindowChart_action,←he v,BinaryQuartic.ofCoeffs_coeffs]
  · rintro ⟨hp,r,hr,u,hu,he⟩ v _
    rw [←quarticArchWindowChart_range] at hu
    obtain ⟨x,rfl⟩ := hu
    refine ⟨tuplePair z v,hp v trivial,r v,hr v,(x v).val,(x v).property,?_⟩
    have h := congrFun (eq_inv_smul_iff.mp he) v
    change ((quarticArchWindowChart x • r) v).transform (translate g v)=BinaryQuartic.ofCoeffs (z v) at h
    rw [quarticArchWindowChart_action] at h
    rw [h,BinaryQuartic.coeffs_ofCoeffs]

abbrev tuples (p : ArchVector K 2) (v : InfinitePlace K) := shortCurve (p v)

theorem tupleWindow_iff_section (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) (z : ArchVector K 5) :
    z∈tupleWindow σ (fun v=>(b v).val) t (translate g) ↔
      tuplePair z∈tupleBase σ ∧
        archSectionWindow σ (fun v=>(b v).val) (archCoordinatesA (tuples (tuplePair z)))
          (archCoordinatesB (tuples (tuplePair z))) t (quarticArchComplexCoefficients (g⁻¹ • model z)) := by
  rw [tupleWindow_iff σ b t ht g z]
  apply and_congr_right
  intro hp
  let W := tuples (tuplePair z)
  let (v : InfinitePlace K) : (W v).IsElliptic := shortCurve_elliptic _ (hp v trivial).1
  have he : archSignVector W=σ := ((tupleBase_iff _ _).mp hp).2
  subst σ
  rw [archSectionWindow_iff (uniformArchTuple_graph W t ht b)]
  constructor
  · rintro ⟨r,hr,hg⟩
    have e : r=uniformArchTuple W t ht b := funext fun v=>archCurveGraph_unique v (W v) _ _
      (hr v) (uniformArchFiber_graph v (W v) t ht (b v))
    rwa [e] at hg
  · exact fun h=>⟨_,fun v=>uniformArchFiber_graph v (W v) t ht (b v),h⟩

def branchWeight (σ : ArchSectionLabels K) (b : ArchSectionIndex σ) (t : ℝ)
    (g : QuarticArchGroup K) : ArchVector K 5→ℝ≥0∞ :=
  (tupleWindow σ (fun v=>(b v).val) t (translate g)).indicator
    (fun _=>(archSignStabilizer σ:ℝ≥0∞)⁻¹)

def windowSum (t : ℝ) (g : QuarticArchGroup K) : ArchVector K 5→ℝ≥0∞ :=
  ∑ σ : ArchSectionLabels K,∑ b : ArchSectionIndex σ,branchWeight σ b t g

theorem windowSum_actual (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) (z : ArchVector K 5)
    (hz : tuplePair z∈regularTuple K) :
    letI : ∀ v, (tuples (tuplePair z) v).IsElliptic := fun v=>shortCurve_elliptic _ (hz v)
    windowSum t g z = ∑ b : ArchSectionIndex (archSignVector (tuples (tuplePair z))),
      quarticArchWindowWeight (uniformArchTuple (tuples (tuplePair z)) t ht b)
        (model z) g (quarticArchSmallWindow K) := by
  let (v : InfinitePlace K) : (tuples (tuplePair z) v).IsElliptic := shortCurve_elliptic _ (hz v)
  let W := tuples (tuplePair z)
  unfold windowSum
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (archSignVector W) (Finset.mem_univ _)]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun b _=>?_)
    rw [uniformArchTuple_weight,branchWeight,Set.indicator_apply,
      tupleWindow_iff_section _ _ t ht g z,and_iff_right ((tupleBase_iff (archSignVector W) _).mpr ⟨hz,rfl⟩)]
    rfl
  · intro σ _ hσ
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun b _=>?_
    apply Set.indicator_of_notMem
    intro h
    exact hσ ((tupleBase_iff _ _).mp ((tupleWindow_iff _ _ t ht g z).mp h).1).2.symm

theorem windowSum_zero (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) (z : ArchVector K 5)
    (hz : tuplePair z∉regularTuple K) : windowSum t g z=0 := by
  simp only [windowSum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun σ _=>Finset.sum_eq_zero fun b _=>?_
  apply Set.indicator_of_notMem
  intro h
  exact hz ((tupleBase_iff _ _).mp ((tupleWindow_iff _ _ t ht g z).mp h).1).1

variable (μ : ∀ v : InfinitePlace K,Measure v.Completion) [∀ v,(μ v).IsAddHaarMeasure]

include μ in
theorem branchWeight_measurable (σ : ArchSectionLabels K) (b : ArchSectionIndex σ) (t : ℝ)
    (ht : 0<t) (g : QuarticArchGroup K) : Measurable (branchWeight σ b t g) :=
  measurable_const.indicator (tuple_map μ σ b t ht _ (translate_det g)).1

include μ in
theorem windowSum_measurable (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    Measurable (windowSum t g) := by
  simp only [windowSum]
  rw [show (∑ σ : ArchSectionLabels K,∑ b : ArchSectionIndex σ,branchWeight σ b t g)=
    (fun x=>∑ σ : ArchSectionLabels K,∑ b : ArchSectionIndex σ,branchWeight σ b t g x) by
      funext x; simp only [Finset.sum_apply]]
  exact Finset.measurable_sum _ fun σ _=> Finset.measurable_sum _ fun b _=>
    branchWeight_measurable μ σ b t ht g

theorem density_fintype {α ι : Type} [Fintype ι] [MeasurableSpace α] (M : Measure α)
    (f : ι→α→ℝ≥0∞) (hf : ∀ i,Measurable (f i)) :
    M.withDensity (∑ i,f i) = ∑ i,M.withDensity (f i) := by
  have h := withDensity_tsum (μ:=M) hf
  rwa [tsum_fintype,Measure.sum_fintype] at h

theorem windowSum_measure (t : ℝ) (ht : 0<t) (g : QuarticArchGroup K) :
    (archVectorHaar μ 5).withDensity (windowSum t g)=totalMeasure μ t (translate g) := by
  unfold windowSum totalMeasure
  rw [density_fintype]
  · refine Finset.sum_congr rfl (fun σ _=>?_)
    rw [density_fintype]
    · refine Finset.sum_congr rfl (fun b _=>?_)
      rw [branchWeight,withDensity_indicator (tuple_map μ σ b t ht _ (translate_det g)).1,
        withDensity_const]
    · exact fun b=>branchWeight_measurable μ σ b t ht g
  · intro σ
    rw [show (∑ b : ArchSectionIndex σ,branchWeight σ b t g) =
      (fun x=>∑ b : ArchSectionIndex σ,branchWeight σ b t g x) by funext x; rw [Finset.sum_apply]]
    exact Finset.measurable_sum _ fun b _=>branchWeight_measurable μ σ b t ht g

/-- The scalar C is fixed by the choice of completion Haar measures, uniformly
in the translation, the positive section scale and every Borel invariant cut. -/
theorem archWindow_pushforward :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight μ)=C • quarticArchHaarMeasure K ∧
      ∀ t : ℝ,0<t→∀ (g : QuarticArchGroup K) (D : Set (ArchVector K 2)),MeasurableSet D →
        (quarticArchHaarMeasure K (quarticArchSmallWindow K))⁻¹ •
          Measure.map tuplePair (((archVectorHaar μ 5).withDensity (windowSum t g)).restrict
            (tuplePair ⁻¹' D))=
        (ENNReal.ofReal ((1536:ℝ)^(Module.finrank ℚ K)) * C) •
          (archVectorHaar μ 2).restrict (D ∩ regularTuple K) := by
  obtain ⟨C,h₀,h₁,hC,_⟩ := archFactor_scale μ
  refine ⟨C,h₀,h₁,hC,?_⟩
  intro t ht g D hD
  obtain ⟨C',_,_,hC',h⟩ := normalized_totalMeasure μ t ht _ (translate_det g)
  obtain ⟨hw,hw'⟩ := quarticArchSmallWindow_haar (K:=K)
  have he := congrArg (fun ν : Measure (QuarticArchGroup K)=>ν (quarticArchSmallWindow K))
    (hC'.symm.trans hC)
  simp only [Measure.smul_apply,smul_eq_mul] at he
  have hcc : C'=C := (ENNReal.mul_left_inj hw hw').mp he
  rw [windowSum_measure μ t ht g,←hcc]
  exact h D hD

theorem archWindow_pushforward_standard (t : ℝ) (ht : 0<t)
    (g : QuarticArchGroup K) (D : Set (ArchVector K 2)) (hD : MeasurableSet D) :
    (Measure.map archChart (archWeight μ) (quarticArchSmallWindow K))⁻¹ •
      Measure.map tuplePair (((archVectorHaar μ 5).withDensity (windowSum t g)).restrict
        (tuplePair ⁻¹' D))=
    ENNReal.ofReal ((1536:ℝ)^(Module.finrank ℚ K)) •
      (archVectorHaar μ 2).restrict (D ∩ regularTuple K) := by
  obtain ⟨C,h₀,h₁,hC,h⟩ := archWindow_pushforward μ
  rw [hC,Measure.smul_apply,smul_eq_mul,ENNReal.mul_inv (Or.inl h₀) (Or.inl h₁),mul_smul,
    h t ht g D hD,←mul_smul,mul_comm _ C,←mul_assoc,ENNReal.inv_mul_cancel h₀ h₁,one_mul]

end

end SelmerRank.QuarticArchChart
