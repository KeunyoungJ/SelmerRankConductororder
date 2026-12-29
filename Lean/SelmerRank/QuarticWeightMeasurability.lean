import SelmerRank.QuarticActualRecordWeight
import SelmerRank.LocalVectorResidueMass

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField Topology BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localVectorResidue_fiber_open (n j : ℕ) (b : Fin n→LocalIntegers v⧸localResidueIdeal v j) :
    IsOpen (localVectorResidue v n j ⁻¹' {b}) := by
  have he : localVectorResidue v n j ⁻¹' {b}=Set.pi Set.univ
      (fun i=>Ideal.Quotient.mk (localResidueIdeal v j) ⁻¹' {b i}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,Set.mem_pi,mem_univ,true_implies]
    exact funext_iff
  rw [he]
  exact isOpen_set_pi Set.finite_univ (fun i _=>localResidue_fiber_open v j (b i))

theorem quarticVectorPlaceWeight_eventually_constant (a : IntegralContent K)
    (x : Fin 5→LocalIntegers v) (hx : quarticDeltaStarData.eval x≠0) :
    quarticVectorPlaceWeight v a =ᶠ[𝓝 x] fun _=>quarticVectorPlaceWeight v a x := by
  obtain ⟨C,hC,hprec⟩ := quarticVectorPlaceWeight_scaled_precision a
  let j := C*(1+localNatOrder v (quarticDeltaStarData.eval x))
  let S := localVectorResidue v 5 j ⁻¹' {localVectorResidue v 5 j x}
  have hS : S∈𝓝 x := (localVectorResidue_fiber_open v 5 j _).mem_nhds (by simp)
  filter_upwards [hS] with z hz
  have he : localVectorCongruent v x z j := by
    intro i
    exact Ideal.Quotient.eq.mp (congrFun (show localVectorResidue v 5 j z=localVectorResidue v 5 j x from hz) i).symm
  exact (hprec v x z hx j le_rfl he).2.2.symm

theorem quarticVectorPlaceWeight_continuousAt (a : IntegralContent K)
    (x : Fin 5→LocalIntegers v) (hx : quarticDeltaStarData.eval x≠0) :
    ContinuousAt (quarticVectorPlaceWeight v a) x :=
  (quarticVectorPlaceWeight_eventually_constant v a x hx).continuousAt

/-- A measurable representative for the actual place weight, with arbitrary
values fixed on the zero-discriminant locus of measure zero. -/
def quarticMeasurablePlaceWeight (a : IntegralContent K) (x : Fin 5→LocalIntegers v) : ℝ :=
    if quarticDeltaStarData.eval x≠0 then quarticVectorPlaceWeight v a x else 0

theorem quarticMeasurablePlaceWeight_measurable (a : IntegralContent K) :
    Measurable (quarticMeasurablePlaceWeight v a) := by
  let S : Set (Fin 5→LocalIntegers v) := {x | quarticDeltaStarData.eval x≠0}
  have hS : IsOpen S := isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval _)
  have hc : ContinuousOn (quarticVectorPlaceWeight v a) S :=
    fun x hx=>(quarticVectorPlaceWeight_continuousAt v a x hx).continuousWithinAt
  exact hc.measurable_piecewise continuous_const.continuousOn hS.measurableSet

theorem quarticMeasurablePlaceWeight_mem_Icc (a : IntegralContent K) (x : Fin 5→LocalIntegers v) :
    quarticMeasurablePlaceWeight v a x∈Set.Icc (0:ℝ) 1 := by
  unfold quarticMeasurablePlaceWeight
  split_ifs
  · exact quarticPlaceWeight_mem_Icc v _ _
  · exact ⟨le_rfl,zero_le_one⟩

omit v in
theorem quarticFullVectorWeight_ae_finset (a : IntegralContent K) :
    ∀ᵐ x ∂vectorLaw K 5, ∃ T : Finset (FinitePrime K),
      (∀ v∉T,quarticMeasurablePlaceWeight v a (x v)=1) ∧
      quarticFullVectorWeight a x=∏ v∈T,quarticMeasurablePlaceWeight v a (x v) := by
  let w (x : AdelicVectors K 5) (v : FinitePrime K) := quarticMeasurablePlaceWeight v a (x v)
  filter_upwards [quarticDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with x hx
  let T := quarticWeightExceptionalPlaces a∪quarticDeltaStarData.activePrimes (quarticWeightExceptionalPlaces a) x
  have hwt (v : FinitePrime K) : w x v=quarticRecordPlaceWeight a x v := by
    simp [w,quarticMeasurablePlaceWeight,hx.1 v,quarticRecordPlaceWeight]
  have hT : ∀ v∉T,w x v=1 := by
    intro v hv
    have hs : v∉quarticWeightExceptionalPlaces a := fun h=>hv (Finset.mem_union_left _ h)
    have hd : x v∉quarticDeltaStarData.deepRegion v 2 := fun h=>hv (Finset.mem_union_right _
      ((quarticDeltaStarData.activePrimes_mem _ x hx.2 v).mpr ⟨h,hs⟩))
    obtain ⟨hsmall,hcontent⟩ := quarticWeightExceptionalPlaces_outside a v hs
    have hν : localNatOrder v (quarticDeltaStarData.eval (x v))≤1 := by
      by_contra! h
      exact hd ((localResidueIdeal_iff v 2 _).mpr (.inr h))
    rw [hwt]
    exact quarticVectorPlaceWeight_good v a hsmall hcontent (x v) (hx.1 v) hν
  have hprod : quarticFullVectorWeight a x=∏ v∈T,w x v := by
    rw [quarticFullVectorWeight_eq_active a x hx.1 hx.2]
    exact Finset.prod_congr rfl (fun v _=>(hwt v).symm)
  exact ⟨T,hT,hprod⟩

omit v in
theorem quarticFullVectorWeight_aemeasurable (a : IntegralContent K) :
    AEMeasurable (quarticFullVectorWeight a) (vectorLaw K 5) := by
  let := finitePrime_countable (K:=K)
  let w (x : AdelicVectors K 5) (v : FinitePrime K) := quarticMeasurablePlaceWeight v a (x v)
  let F (x : AdelicVectors K 5) := ⨅ T : Finset (FinitePrime K),∏ v∈T,w x v
  have hF : Measurable F := by
    apply Measurable.iInf
    intro T
    exact T.measurable_fun_prod fun v _=>(quarticMeasurablePlaceWeight_measurable v a).comp (measurable_pi_apply v)
  apply hF.aemeasurable.congr
  filter_upwards [quarticFullVectorWeight_ae_finset a] with x hx
  obtain ⟨T,hT,hprod⟩ := hx
  rw [hprod]
  change (⨅ U : Finset (FinitePrime K),∏ v∈U,w x v)=_
  have hw (v : FinitePrime K) : w x v∈Set.Icc (0:ℝ) 1 := quarticMeasurablePlaceWeight_mem_Icc v a (x v)
  have hb : BddBelow (Set.range (fun U : Finset (FinitePrime K)=>∏ v∈U,w x v)) :=
    ⟨0,by rintro y ⟨U,rfl⟩; exact Finset.prod_nonneg fun i _=>(hw i).1⟩
  apply le_antisymm (ciInf_le hb T)
  apply le_ciInf
  intro U
  have hle : (∏ v∈U∪T,w x v)≤∏ v∈U,w x v :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_union_left) (fun i _=>(hw i).1) (fun i _ _=>(hw i).2)
  have he : (∏ v∈U∪T,w x v)=∏ v∈T,w x v := by
    exact Finset.prod_subset (Finset.subset_union_right) (fun v _ hv=>hT v hv) |>.symm
  rwa [he] at hle

end SelmerRank
