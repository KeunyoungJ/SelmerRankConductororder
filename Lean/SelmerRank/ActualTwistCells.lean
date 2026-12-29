import SelmerRank.RecordEvents

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal Function

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
/-- A cell records local discriminant and conductor orders, ramified tests, real discriminant signs, a radial index and twist cutoff flags. -/
abbrev CellIndex (H : HilbertInput K) (Γ : FiniteTwistGroup K) :=
  DiscConductorRecord K × RamifiedTestRecord H Γ × (RealPlaces K → Bool) × ℕ × (Γ.val → Bool)

theorem cellIndex_countable (H : HilbertInput K) (Γ : FiniteTwistGroup K) :
    Countable (CellIndex H Γ) := by
  let := Γ.property
  let := discConductorRecord_countable (K := K)
  infer_instance

abbrev TwistLimitSpace (K : Type) [Field K] [NumberField K] :=
  ℝ × ArchPair K × FiniteLocalSpace K

def twistLimitLaw (hC : LocalConductorInput K) : Measure (TwistLimitSpace K) :=
  conductorCoordinateLaw.prod ((weightedShapeLaw K).prod (finiteProductLaw hC (5/6)))

theorem twistLimitLaw_probability (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    IsProbabilityMeasure (twistLimitLaw hC) := by
  let := weightedShapeLaw_probability (K := K)
  let := finiteProductLaw_probability hC hS (s:=5/6) (by norm_num) (by norm_num)
  unfold twistLimitLaw
  infer_instance

def limitCell {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) : Set (TwistLimitSpace K) :=
  radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 ×ˢ
    ({p | archSigns p = i.2.2.1} ×ˢ
     (finiteRecordEvent hC H Γ i.1 ∩ ramifiedRecordEvent R H Γ i.2.1))

theorem limitCell_measurable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    MeasurableSet (limitCell R H Γ i) :=
  (radialRecordEvent_measurable H Γ _ _ _).prod ((archSigns_measurable _).prod
    ((finiteRecordEvent_measurable hC (localRootStability_conductor R hR) H Γ _).inter
      (ramifiedRecordEvent_measurable R H hR Γ _)))

theorem limitCell_unique {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) {i j : CellIndex H Γ} {x : TwistLimitSpace K}
    (hi : x ∈ limitCell R H Γ i) (hj : x ∈ limitCell R H Γ j) : i = j := by
  have ha : i.1 = j.1 := recordValue_injective (hi.2.2.1.2.symm.trans hj.2.2.1.2)
  have hb : i.2.1 = j.2.1 := by
    funext d v
    exact (hi.2.2.2 d v).2.symm.trans (hj.2.2.2 d v).2
  have hs : i.2.2.1 = j.2.2.1 := hi.2.1.symm.trans hj.2.1
  have hjj : i.2.2.2.1 = j.2.2.2.1 := radialRecord_unique hi.1.1 hj.1.1
  have hf : i.2.2.2.2 = j.2.2.2.2 := by
    funext d
    rw [← hi.1.2 d,← hj.1.2 d,hb]
  exact Prod.ext ha (Prod.ext hb (Prod.ext hs (Prod.ext hjj hf)))

theorem limitCell_coverage {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) :
    ∀ᵐ x ∂twistLimitLaw hC, ∃ i : CellIndex H Γ, x ∈ limitCell R H Γ i := by
  let hS := localRootStability_conductor R hR
  let := finiteProductLaw_probability hC hS (s:=5/6) (by norm_num) (by norm_num)
  let := weightedShapeLaw_probability (K:=K)
  have hgood := finiteProductLaw_ae_primitive hC hS (s:=5/6) (by norm_num) (by norm_num)
  have hfinite := localRecord_ae_finite hC hS (s:=5/6) (by norm_num) (by norm_num) (twistSpecialPrimes H Γ)
  have htf : ∀ᵐ x ∂twistLimitLaw hC, 0 < x.1 ∧ x.1 < 1 :=
    (measurePreserving_fst (μ:=conductorCoordinateLaw)
      (ν:=(weightedShapeLaw K).prod (finiteProductLaw hC (5/6)))).quasiMeasurePreserving.ae conductorCoordinate_positive
  have hfg := (measurePreserving_snd (μ:=weightedShapeLaw K) (ν:=finiteProductLaw hC (5/6))).quasiMeasurePreserving.ae
    (hgood.and hfinite)
  have hdata := (measurePreserving_snd (μ:=conductorCoordinateLaw)
    (ν:=(weightedShapeLaw K).prod (finiteProductLaw hC (5/6)))).quasiMeasurePreserving.ae hfg
  filter_upwards [htf,hdata] with x htx hx
  obtain ⟨a,ha⟩ := recordValue_exists _ hx.2
  obtain ⟨j,hj⟩ := radialRecord_exists htx.1 htx.2
  let b := limitRamifiedRecord R H Γ x.2.2
  let i : CellIndex H Γ := (a,b,archSigns x.2.1,j,fun d => decide (x.1*recordCost H Γ b d < 1))
  refine ⟨i,⟨hj,fun _ => rfl⟩,rfl,⟨hx.1,ha.symm⟩,?_⟩
  intro d v
  exact ⟨hx.1 v.val,rfl⟩

def actualCellInside {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (X : ℝ) (E : IsoClass K) : Prop :=
  0 < X ∧ regularClass E = true ∧
    classArchSigns E = i.2.2.1 ∧
    ((actualConductorData hC).candidateNorm E:ℝ)/X ∈ radialRecordEvent H Γ i.2.1 i.2.2.2.1 i.2.2.2.2 ∧
    recordValue i.1 = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E) ∧
    classRamifiedRecord R H Γ E = i.2.1

theorem actualCellInside_unique {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) {i j : CellIndex H Γ} {X : ℝ} {E : IsoClass K}
    (hi : actualCellInside R H Γ i X E) (hj : actualCellInside R H Γ j X E) : i = j := by
  obtain ⟨_,_,hsi,hri,hai,hbi⟩ := hi
  obtain ⟨_,_,hsj,hrj,haj,hbj⟩ := hj
  have ha := recordValue_injective (hai.trans haj.symm)
  have hb := hbi.symm.trans hbj
  have hs := hsi.symm.trans hsj
  have hr := radialRecord_unique hri.1 hrj.1
  have hf : i.2.2.2.2 = j.2.2.2.2 := by
    funext d
    rw [← hri.2 d,← hrj.2 d,hb]
  exact Prod.ext ha (Prod.ext hb (Prod.ext hs (Prod.ext hr hf)))

def actualCellFlags (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ) (d : Γ.val) : Bool × Bool :=
  (i.2.2.2.2 d,decide (recordRatioBit H Γ i.1 i.2.1 i.2.2.1 d = 1))

theorem actualCellFlags_agrees {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (X : ℝ) (E : IsoClass K)
    (hi : actualCellInside R H Γ i X E) :
    regularClass E = true ∧ classTwistTest R H Γ X E = actualCellFlags H Γ i := by
  obtain ⟨_,hreg,hs,hr,ha,hb⟩ := hi
  refine ⟨hreg,?_⟩
  funext d
  apply Prod.ext
  · change decide (((actualConductorData hC).candidateNorm E:ℝ)/X*
      actualTwistCost (hC:=hC) H E (squareClassRepresentative d.val) < 1) = i.2.2.2.2 d
    rw [← recordCost_class R H Γ E d,hb]
    exact hr.2 d
  · change decide (classRootRatioBit R H E (squareClassRepresentative d.val) = 1) =
      decide (recordRatioBit H Γ i.1 i.2.1 i.2.2.1 d = 1)
    rw [← recordRatioBit_class R H Γ E i.1 ha d,hb,hs]

def actualTwistCells {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) :
    TwistCells R H Γ (CellIndex H Γ) where
  inside := actualCellInside R H Γ
  unique := actualCellInside_unique R H Γ
  mass := fun i => (twistLimitLaw hC).real (limitCell R H Γ i)
  nonneg := fun _ => measureReal_nonneg
  total := by
    let := twistLimitLaw_probability hC (localRootStability_conductor R hR)
    let := cellIndex_countable H Γ
    have hdisj : Pairwise (Disjoint on limitCell R H Γ) := fun i j hij =>
      Set.disjoint_left.mpr fun _ hi hj => hij (limitCell_unique R H Γ hi hj)
    have hm := measure_iUnion (μ := twistLimitLaw hC) hdisj (limitCell_measurable R H hR Γ)
    have hae := limitCell_coverage R H hR Γ
    have he : (twistLimitLaw hC) (⋃ i : CellIndex H Γ, limitCell R H Γ i) = 1 := by
      have hcongr : (⋃ i : CellIndex H Γ, limitCell R H Γ i) =ᵐ[twistLimitLaw hC] univ := by
        filter_upwards [hae] with x hx
        simp [hx]
      rw [measure_congr hcongr,measure_univ]
    rw [he] at hm
    have hne : (∑' i : CellIndex H Γ, twistLimitLaw hC (limitCell R H Γ i)) ≠ ∞ := by rw [← hm]; simp
    have ht := ENNReal.hasSum_toReal hne
    rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top (twistLimitLaw hC) (limitCell R H Γ i)),← hm,ENNReal.toReal_one] at ht
    exact ht
  flags := actualCellFlags H Γ
  agrees := fun i X _ E h => actualCellFlags_agrees R H Γ i X E h
  bounded := by
    intro i
    refine ⟨1/((i.2.2.2.1:ℝ)+2),by positivity,recordedAdditiveBound i.1,?_⟩
    intro X hX E hi
    exact ⟨hi.2.2.2.1.1.1,additiveProduct_record_bound hC H Γ E _ hi.2.2.2.2.1⟩

end SelmerRank
