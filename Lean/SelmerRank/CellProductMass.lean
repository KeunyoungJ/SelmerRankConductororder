import SelmerRank.ActualTwistCells

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cellLocalEvent {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ)
    (v : FinitePrime K) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | p ∈ localGoodPair v ∧
    localRecordAt hC (twistSpecialPrimes H Γ) v p = recordValue a v ∧
    ∀ (d : Γ.val) (hv : v ∈ ramifiedPlaces H (squareClassRepresentative d.val)),
      localRootTestData R v (squareClassRepresentative d.val) p = b d ⟨v,hv⟩}

theorem cellLocalEvent_measurable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K)
    (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ) (v : FinitePrime K) :
    MeasurableSet (cellLocalEvent R H Γ a b v) := by
  let := Γ.property
  have he : cellLocalEvent R H Γ a b v =
      {p ∈ localGoodPair v | localRecordAt hC (twistSpecialPrimes H Γ) v p = recordValue a v} ∩
      ⋂ d : Γ.val, ⋂ hv : v ∈ ramifiedPlaces H (squareClassRepresentative d.val),
        {p ∈ localGoodPair v | localRootTestData R v (squareClassRepresentative d.val) p = b d ⟨v,hv⟩} := by
    ext p
    simp only [cellLocalEvent,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun ⟨hp,ha,hb⟩ => ⟨⟨hp,ha⟩,fun d hv => ⟨hp,hb d hv⟩⟩,
      fun ⟨⟨hp,ha⟩,hb⟩ => ⟨hp,ha,fun d hv => (hb d hv).2⟩⟩
  rw [he]
  exact (localRecordAt_fiber_measurable hC (localRootStability_conductor R hR) _ _ _).inter
    (MeasurableSet.iInter fun d => MeasurableSet.iInter fun hv =>
      localRootTest_fiber_measurable R H hR v (squareClassRepresentative d.val) (b d ⟨v,hv⟩))

theorem finiteCellEvent_pi {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K) (b : RamifiedTestRecord H Γ) :
    finiteRecordEvent hC H Γ a ∩ ramifiedRecordEvent R H Γ b =
      Set.univ.pi (cellLocalEvent R H Γ a b) := by
  ext x
  simp only [finiteRecordEvent,ramifiedRecordEvent,cellLocalEvent,mem_inter_iff,mem_ofPred_eq,
    Set.mem_pi,mem_univ,true_implies,funext_iff,← localRecordAt_eq]
  constructor
  · rintro ⟨⟨hg,ha⟩,hb⟩ v
    exact ⟨hg v,ha v,fun d hv => (hb d ⟨v,hv⟩).2⟩
  · intro h
    exact ⟨⟨fun v => (h v).1,fun v => (h v).2.1⟩,
      fun d v => ⟨(h v.val).1,(h v.val).2.2 d v.property⟩⟩

theorem limitCell_mass_product {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    twistLimitLaw hC (limitCell R H Γ i) =
      conductorCoordinateLaw (radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2) *
      weightedShapeLaw K {p | archSigns p = i.2.2.1} *
      (∏' v : FinitePrime K, localWeightedProbability hC (5/6) v (cellLocalEvent R H Γ i.1 i.2.1 v)) := by
  let := weightedShapeLaw_probability (K := K)
  let := finitePrime_countable (K := K)
  let hS := localRootStability_conductor R hR
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hS
    (s:=5/6) (by norm_num) (by norm_num) v
  let := finiteProductLaw_probability hC hS (s:=5/6) (by norm_num) (by norm_num)
  rw [twistLimitLaw,limitCell,Measure.prod_prod,Measure.prod_prod,finiteCellEvent_pi,
    finiteProductLaw,Measure.infinitePi_pi_univ _ (cellLocalEvent_measurable R H hR Γ _ _),mul_assoc]

theorem positive_cell_exists {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) :
    ∃ i : CellIndex H Γ, 0 < twistLimitLaw hC (limitCell R H Γ i) := by
  let P := actualTwistCells R H hR Γ
  by_contra! h
  have hz (i : CellIndex H Γ) : P.mass i = 0 := by
    change (twistLimitLaw hC).real (limitCell R H Γ i) = 0
    simp [Measure.real_def,le_antisymm (h i) bot_le]
  have hh := P.total
  change HasSum P.mass 1 at hh
  rw [funext hz] at hh
  exact one_ne_zero (hh.unique hasSum_zero)

theorem tprod_positive_replace {ι : Type} (f g : ι → ℝ≥0∞) (v : ι)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) (hpos : 0 < ∏' i, f i)
    (hv : 0 < g v) (he : ∀ i, i ≠ v → g i = f i) :
    0 < ∏' i, g i := by
  have h : g v*(∏' i, f i) ≤ ∏' i,g i := by
    rw [ENNReal.tprod_eq_iInf_prod hg]
    apply le_iInf
    intro S
    by_cases hS : v ∈ S
    · have he' : ∏ i ∈ S.erase v, g i = ∏ i ∈ S.erase v, f i := by
        apply Finset.prod_congr rfl
        intro i hi
        exact he i (Finset.ne_of_mem_erase hi)
      calc
        _ ≤ g v * ∏ i ∈ S.erase v, f i := by
          gcongr
          rw [ENNReal.tprod_eq_iInf_prod hf]
          exact iInf_le _ (S.erase v)
        _ = _ := by rw [← he',mul_comm,Finset.prod_erase_mul _ _ hS]
    · have he' : ∏ i ∈ S, g i = ∏ i ∈ S, f i := by
        apply Finset.prod_congr rfl
        intro i hi
        exact he i (fun h => hS (h ▸ hi))
      rw [he']
      exact (mul_le_of_le_one_left bot_le (hg v)).trans (by rw [ENNReal.tprod_eq_iInf_prod hf]; exact iInf_le _ S)
  exact (ENNReal.mul_pos hv.ne' hpos.ne').trans_le h

end SelmerRank
