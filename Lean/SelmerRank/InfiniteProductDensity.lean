import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace SelmerRank
variable {ι : Type} {X : ι→Type}

def infiniteProductDensity (w : ∀ i, X i→ℝ≥0∞) (x : ∀ i, X i) : ℝ≥0∞ :=
  ⨅ s : Finset ι,∏ i∈s,w i (x i)

theorem infiniteProductDensity_le_one (w : ∀ i, X i→ℝ≥0∞) (x : ∀ i, X i) :
    infiniteProductDensity w x≤1 :=
  (iInf_le _ ∅).trans_eq (Finset.prod_empty (f:=fun i=>w i (x i)))

theorem infiniteProductDensity_indicator (w : ∀ i, X i→ℝ≥0∞) (C : ∀ i, Set (X i))
    (x : ∀ i, X i) :
    (Set.univ.pi C).indicator (infiniteProductDensity w) x=
      infiniteProductDensity (fun i=>(C i).indicator (w i)) x := by
  by_cases hx : x∈Set.univ.pi C
  · rw [Set.indicator_of_mem hx]
    unfold infiniteProductDensity
    congr with s
    exact Finset.prod_congr rfl (fun i _=>(Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm)
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i,hi⟩ : ∃ i,x i∉C i := by simpa using hx
    apply le_antisymm bot_le
    simpa [infiniteProductDensity,hi] using
      (iInf_le (fun s : Finset ι=>∏ j∈s, (C j).indicator (w j) (x j)) {i})

theorem ennreal_tprod_mul_of_le_one (k m : ι→ℝ≥0∞)
    (hk : ∀ i,k i≤1) (hm : ∀ i,m i≤1) :
    (∏' i,k i*m i)=(∏' i,k i)*(∏' i,m i) := by
  have hf : ∀ i,k i*m i≤1 := fun i=>(mul_le_mul' (hk i) (hm i)).trans_eq (one_mul 1)
  have ht (f : ι→ℝ≥0∞) (h : ∀ i,f i≤1) : (∏' i,f i)≠⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tprod_le_one h)
  have hp : HasProd (fun i=>k i*m i) ((∏' i,k i)*(∏' i,m i)) := by
    have hk' := (ENNReal.multipliable_of_le_one hk).hasProd
    have hm' := (ENNReal.multipliable_of_le_one hm).hasProd
    exact (ENNReal.Tendsto.mul hk' (Or.inr (ht m hm)) hm' (Or.inr (ht k hk))).congr
      (fun s=>(Finset.prod_mul_distrib (s:=s)).symm)
  exact (ENNReal.multipliable_of_le_one hf).hasProd.unique hp

variable [Countable ι] [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem infiniteProductDensity_measurable (w : ∀ i, X i→ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) : Measurable (infiniteProductDensity w) := by
  unfold infiniteProductDensity
  exact Measurable.iInf fun s=>s.measurable_fun_prod (fun i _=>(hw i).comp (measurable_pi_apply i))

theorem lintegral_infiniteProductDensity (w : ∀ i, X i→ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) (h₁ : ∀ i x,w i x≤1) :
    (∫⁻ x,infiniteProductDensity w x ∂Measure.infinitePi μ)=
      ∏' i, ∫⁻ x,w i x ∂μ i := by
  let f (s : Finset ι) (x : ∀ i, X i) := ∏ i∈s,w i (x i)
  have hfm (s : Finset ι) : Measurable (f s) :=
    s.measurable_fun_prod (fun i _=>(hw i).comp (measurable_pi_apply i))
  have h₀ : ∀ s x,f s x≤1 := fun s x=>Finset.prod_le_one (fun i _=>h₁ i (x i))
  have hi (i : ι) : ∫⁻ x,w i x ∂μ i≤1 := (lintegral_mono (h₁ i)).trans_eq (by simp)
  have hdir : Directed (· ≥ ·) f := by
    intro s t
    refine ⟨s∪t,?_ ,?_⟩
    · exact fun x=>Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
        (fun i _ _=>h₁ i (x i))
    · exact fun x=>Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_right
        (fun i _ _=>h₁ i (x i))
  change (∫⁻ x,⨅ s, f s x ∂Measure.infinitePi μ)=_
  rw [lintegral_iInf_directed_of_measurable
    (Measure.measure_univ_ne_zero.mp (by rw [measure_univ]; exact one_ne_zero)) hfm (fun s=>ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono (h₀ s)).trans_eq (by simp))) hdir, ENNReal.tprod_eq_iInf_prod hi]
  congr with s
  unfold f
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi (P:=μ) hw)
    (fun i=>(hw i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [←lintegral_map (hw i) (measurable_pi_apply i),Measure.infinitePi_map_eval]

theorem setLIntegral_infiniteProductDensity (w : ∀ i, X i→ℝ≥0∞) (C : ∀ i, Set (X i))
    (hw : ∀ i, Measurable (w i)) (h₁ : ∀ i x,w i x≤1) (hC : ∀ i,MeasurableSet (C i)) :
    (∫⁻ x in Set.univ.pi C,infiniteProductDensity w x ∂Measure.infinitePi μ)=
      ∏' i, ∫⁻ x in C i,w i x ∂μ i := by
  rw [←lintegral_indicator (MeasurableSet.univ_pi hC)]
  simp_rw [infiniteProductDensity_indicator]
  rw [lintegral_infiniteProductDensity μ _ (fun i=>(hw i).indicator (hC i))]
  · simp_rw [lintegral_indicator (hC _)]
  · intro i x
    by_cases hx : x∈C i <;> simp [hx,h₁]

theorem measure_eq_of_pi_boxes (ν₁ ν₂ : Measure (∀ i, X i)) [IsFiniteMeasure ν₁]
    (h : ∀ C : ∀ i, Set (X i), (∀ i,MeasurableSet (C i)) →
      ν₁ (Set.univ.pi C)=ν₂ (Set.univ.pi C)) : ν₁=ν₂ := by
  let C : Set (Set (∀ i, X i)) :=
    Set.univ.pi '' Set.univ.pi (fun i=>{S : Set (X i) | MeasurableSet S})
  have hgen : (inferInstance : MeasurableSpace (∀ i, X i)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨i,D,hD,rfl⟩
      rw [←Set.univ_pi_update_univ]
      refine ⟨_,?_ ,rfl⟩
      intro j _
      simp only [Set.mem_ofPred_eq]
      by_cases h : j=i
      · subst j
        simpa only [Function.update_self] using hD
      · rw [Function.update_of_ne h]
        exact MeasurableSet.univ
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨D,hD,rfl⟩
      exact MeasurableSet.univ_pi (fun i=>hD i (Set.mem_univ i))
  refine ext_of_generate_finite C hgen isPiSystem_pi ?_ ?_
  · rintro _ ⟨D,hD,rfl⟩
    exact h D (fun i=>hD i (Set.mem_univ i))
  · rw [←Set.pi_univ (s:=Set.univ)]
    exact h _ (fun _=>MeasurableSet.univ)

end SelmerRank
