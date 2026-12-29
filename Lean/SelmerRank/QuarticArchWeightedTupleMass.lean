import SelmerRank.QuarticArchTupleMass

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart
/- Sum the allowed orbit labels with reciprocal stabilizers, then partition by signature. -/
section


attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper
variable {K : Type} [Field K] [NumberField K]

local instance completionCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

def regularTuple (K : Type) [Field K] : Set (ArchVector K 2) :=
  {p | ∀ v,nonsingular (p v)}

def tupleLabel (p : ArchVector K 2) : ArchSectionLabels K :=
  fun v=>archCurveLabel v (shortCurve (p v))

omit [NumberField K] in
theorem tupleBase_iff (σ : ArchSectionLabels K) (p : ArchVector K 2) :
    p∈tupleBase σ ↔ p∈regularTuple K ∧ tupleLabel p=σ :=
  ⟨fun h=>⟨fun v=>(h v (Set.mem_univ v)).1,funext (fun v=>(h v (Set.mem_univ v)).2)⟩,
    fun h v _=>⟨h.1 v,congrFun h.2 v⟩⟩

omit [NumberField K] in
theorem tupleBase_disjoint : Pairwise (Function.onFun Disjoint (tupleBase (K:=K))) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hστ (((tupleBase_iff σ p).mp hp).2.symm.trans ((tupleBase_iff τ p).mp hq).2)

omit [NumberField K] in
theorem tupleBase_cover : (⋃ σ : ArchSectionLabels K,tupleBase σ)=regularTuple K := by
  ext p
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨σ,hσ⟩=>((tupleBase_iff σ p).mp hσ).1,
    fun hp=>⟨tupleLabel p,(tupleBase_iff _ _).mpr ⟨hp,rfl⟩⟩⟩

theorem tupleLabel_mass (σ : ArchSectionLabels K) (hs : (tupleBase σ).Nonempty) :
    (∑ _ : ArchSectionIndex σ,(archSignStabilizer σ:ℝ≥0∞)⁻¹)=
      ENNReal.ofReal (1/2^(Module.finrank ℚ K)) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨hn,hσ⟩ := (tupleBase_iff _ _).mp hp
  let W := fun v=>shortCurve (p v)
  let (v : InfinitePlace K) : (W v).IsElliptic := shortCurve_elliptic _ (hn v)
  have he : archSignVector W=σ := hσ
  have h := uniformArchTuple_mass W 1 zero_lt_one
  simp_rw [uniformArchTuple_stabilizer] at h
  rw [tsum_fintype,he] at h
  exact h

variable (μ : ∀ v : InfinitePlace K,Measure v.Completion) [∀ v,(μ v).IsAddHaarMeasure]

def tupleMeasure (μ : ∀ v : InfinitePlace K,Measure v.Completion)
    (σ : ArchSectionLabels K) (t : ℝ) (H : ArchMatrix K) :=
  ∑ b : ArchSectionIndex σ,(archSignStabilizer σ:ℝ≥0∞)⁻¹ •
    (archVectorHaar μ 5).restrict (tupleWindow σ (fun v=>(b v).val) t H)

def totalMeasure (μ : ∀ v : InfinitePlace K,Measure v.Completion) (t : ℝ) (H : ArchMatrix K) :=
  ∑ σ : ArchSectionLabels K,tupleMeasure μ σ t H

theorem tupleMeasure_map (σ : ArchSectionLabels K) (t : ℝ) (ht : 0<t)
    (H : ArchMatrix K) (hH : ∀ v,(H v).det≠0) :
    Measure.map tuplePair (tupleMeasure μ σ t H)=
      (ENNReal.ofReal (1/2^(Module.finrank ℚ K)) * archFactor μ) •
        (archVectorHaar μ 2).restrict (tupleBase σ) := by
  unfold tupleMeasure
  rw [←Measure.sum_fintype,Measure.map_sum tuplePair_measurable.aemeasurable,Measure.sum_fintype]
  simp_rw [Measure.map_smul _ tuplePair_measurable.aemeasurable,
    (fun b=>(tuple_map μ σ b t ht H hH).2)]
  rw [←Finset.sum_smul,mul_smul]
  by_cases h : (tupleBase σ).Nonempty
  · rw [tupleLabel_mass σ h]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

theorem totalMeasure_map (t : ℝ) (ht : 0<t) (H : ArchMatrix K) (hH : ∀ v,(H v).det≠0) :
    Measure.map tuplePair (totalMeasure μ t H)=
      (ENNReal.ofReal (1/2^(Module.finrank ℚ K)) * archFactor μ) •
        (archVectorHaar μ 2).restrict (regularTuple K) := by
  rw [totalMeasure,←Measure.sum_fintype,Measure.map_sum tuplePair_measurable.aemeasurable,Measure.sum_fintype]
  simp_rw [fun σ=>tupleMeasure_map μ σ t ht H hH]
  rw [←Finset.smul_sum,←Measure.sum_fintype,
    ←Measure.restrict_iUnion tupleBase_disjoint tupleBase_measurable,tupleBase_cover]

theorem totalMeasure_map_cut (t : ℝ) (ht : 0<t) (H : ArchMatrix K) (hH : ∀ v,(H v).det≠0)
    {D : Set (ArchVector K 2)} (hD : MeasurableSet D) :
    Measure.map tuplePair ((totalMeasure μ t H).restrict (tuplePair ⁻¹' D))=
      (ENNReal.ofReal (1/2^(Module.finrank ℚ K)) * archFactor μ) •
        (archVectorHaar μ 2).restrict (D ∩ regularTuple K) := by
  rw [←Measure.restrict_map tuplePair_measurable hD,totalMeasure_map μ t ht H hH,
    Measure.restrict_smul,Measure.restrict_restrict hD]

theorem archFactor_scale :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight μ)=C • quarticArchHaarMeasure K ∧
      archFactor μ=ENNReal.ofReal ((3072:ℝ)^(Module.finrank ℚ K)) *
        (C * quarticArchHaarMeasure K (quarticArchSmallWindow K)) := by
  obtain ⟨C,h₀,h₁,hC,_,hm⟩ := archWindow_haar μ
  refine ⟨C,h₀,h₁,hC,?_⟩
  unfold archFactor factor
  rw [Finset.prod_mul_distrib,hm,←ENNReal.ofReal_prod_of_nonneg (fun _ _=>by positivity),
    Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

theorem normalized_totalMeasure (t : ℝ) (ht : 0<t)
    (H : ArchMatrix K) (hH : ∀ v,(H v).det≠0) :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight μ)=C • quarticArchHaarMeasure K ∧
      ∀ D : Set (ArchVector K 2),MeasurableSet D →
        (quarticArchHaarMeasure K (quarticArchSmallWindow K))⁻¹ •
          Measure.map tuplePair ((totalMeasure μ t H).restrict (tuplePair ⁻¹' D))=
        (ENNReal.ofReal ((1536:ℝ)^(Module.finrank ℚ K)) * C) •
          (archVectorHaar μ 2).restrict (D ∩ regularTuple K) := by
  obtain ⟨C,h₀,h₁,hC,hf⟩ := archFactor_scale μ
  refine ⟨C,h₀,h₁,hC,?_⟩
  intro D hD
  obtain ⟨hw,hw'⟩ := quarticArchSmallWindow_haar (K:=K)
  rw [totalMeasure_map_cut μ t ht H hH hD,hf,←mul_smul]
  congr 1
  let n := Module.finrank ℚ K
  let w := quarticArchHaarMeasure K (quarticArchSmallWindow K)
  calc
    _ = (w⁻¹*w)*(ENNReal.ofReal (1/2^n)*ENNReal.ofReal ((3072:ℝ)^n))*C := by
      dsimp only [w,n]
      ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hw hw',one_mul,←ENNReal.ofReal_mul (by positivity)]
      dsimp only [n]
      congr 2
      rw [one_div,←inv_pow,←mul_pow]
      norm_num

end

end SelmerRank.QuarticArchChart
