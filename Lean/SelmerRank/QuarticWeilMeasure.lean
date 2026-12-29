import SelmerRank.QuarticWeilDomain

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open QuarticPGLChart QuarticArchChart
variable {K : Type} [Field K] [NumberField K]

instance quarticFiniteAdeles_measurableSpace : MeasurableSpace (QuarticFiniteAdeles K) := borel _
instance quarticFiniteAdeles_borelSpace : BorelSpace (QuarticFiniteAdeles K) := ⟨rfl⟩

def quarticWeilFiniteCompact (K : Type) [Field K] [NumberField K] :
    TopologicalSpace.PositiveCompacts (QuarticFiniteAdeles K) :=
  ⟨⟨(quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K)),quarticAdelicU_isCompact⟩,
    by rw [quarticAdelicU_isOpen.interior_eq]; exact ⟨1,quarticAdelicU.one_mem⟩⟩

def quarticWeilFiniteHaar (K : Type) [Field K] [NumberField K] : Measure (QuarticFiniteAdeles K) :=
  Measure.haarMeasure (quarticWeilFiniteCompact K)

instance quarticWeilFiniteHaar_isHaar : (quarticWeilFiniteHaar K).IsHaarMeasure := by
  unfold quarticWeilFiniteHaar
  infer_instance

theorem quarticWeilFiniteHaar_self :
    quarticWeilFiniteHaar K (quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K)) = 1 :=
  Measure.haarMeasure_self (K₀:=quarticWeilFiniteCompact K)

theorem quarticWeilFiniteSlice_volume (q : QuarticAdelicClass K) :
    quarticWeilFiniteHaar K (quarticWeilFiniteSlice q) = 1 := by
  rw [quarticWeilFiniteSlice,measure_preimage_mul,quarticWeilFiniteHaar_self]

theorem quarticWeilFiniteSlice_measurable (q : QuarticAdelicClass K) :
    MeasurableSet (quarticWeilFiniteSlice q) :=
  (quarticAdelicU_isOpen.preimage (continuous_const.mul continuous_id)).measurableSet

attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel

def quarticWeilArchMixed (K : Type) [Field K] [NumberField K] : Measure (QuarticArchGroup K) :=
  Measure.map archChart (archWeight (K:=K) mixedPlaceVolume)

instance quarticWeilArchMixed_sFinite : SFinite (quarticWeilArchMixed K) := by
  obtain ⟨C,_,_,h,_⟩ := archStandardMass_spec (K:=K)
  rw [quarticWeilArchMixed,h]
  infer_instance

/-- The finite Haar measure here gives the integral subgroup volume one.
At complex places this base measure uses ordinary plane area. -/
def quarticWeilBaseMeasure (K : Type) [Field K] [NumberField K] : Measure (QuarticWeilGroup K) :=
  (quarticWeilFiniteHaar K).prod (quarticWeilArchMixed K)

variable (F : QuarticAdelicClass K → Set (QuarticArchGroup K))

theorem quarticWeilDomain_measurable (hF : ∀ q, MeasurableSet (F q)) :
    MeasurableSet (quarticWeilDomain F) := by
  let := quarticAdelicClass_finite (K:=K)
  exact MeasurableSet.iUnion fun q => (quarticWeilFiniteSlice_measurable q).prod (hF q)

theorem quarticWeilDomain_measure (hF : ∀ q, MeasurableSet (F q)) :
    quarticWeilBaseMeasure K (quarticWeilDomain F) =
      ∑' q, quarticWeilArchMixed K (F q) := by
  let := quarticAdelicClass_finite (K:=K)
  have hd : Pairwise (Function.onFun Disjoint (fun q => quarticWeilFiniteSlice q ×ˢ F q)) := by
    intro q r hqr
    apply Set.disjoint_left.mpr
    intro z hz hw
    have hq : quarticAdelicDiagonal 1 * z.1 ∈ quarticWeilFiniteSlice q := by
      rw [map_one,one_mul]; exact hz.1
    have hr : quarticAdelicDiagonal 1 * z.1 ∈ quarticWeilFiniteSlice r := by
      rw [map_one,one_mul]; exact hw.1
    exact hqr (quarticWeilFiniteSlice_unique z.1 hq hr).1
  rw [quarticWeilDomain,measure_iUnion hd
    (fun q => (quarticWeilFiniteSlice_measurable q).prod (hF q))]
  apply tsum_congr
  intro q
  rw [quarticWeilBaseMeasure,Measure.prod_prod,quarticWeilFiniteSlice_volume,one_mul]

theorem quarticWeilDomain_of_fundamental
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) :
    ∃ D : Set (QuarticWeilGroup K), MeasurableSet D ∧ quarticWeilRepresentativeSet D ∧
      quarticWeilBaseMeasure K D = ∑' q, quarticWeilArchMixed K (F q) := by
  have h (q : QuarticAdelicClass K) : ∃ E : Set (QuarticArchGroup K), MeasurableSet E ∧
      (∀ x, ∃! t : quarticBetaArchGroup q, t.val*x ∈ E) ∧
      quarticArchHaarMeasure K E = quarticArchHaarMeasure K (F q) := by
    let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
    let := quarticBetaArchGroup_countable q
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (quarticBetaArchGroup q)
    have hm := subgroupFundamentalSet_measurable (quarticBetaArchGroup q) U hU
    have hu := subgroupFundamentalSet_existsUnique (quarticBetaArchGroup q) U hcov hsep
    refine ⟨_,hm,hu,IsFundamentalDomain.measure_eq ?_ (hF q)⟩
    exact IsFundamentalDomain.mk' hm.nullMeasurableSet hu
  choose E hm hu he using h
  refine ⟨quarticWeilDomain E,quarticWeilDomain_measurable E hm,
    quarticWeilDomain_exact E hu,(quarticWeilDomain_measure E hm).trans ?_⟩
  obtain ⟨C,_,_,hC,_⟩ := archStandardMass_spec (K:=K)
  apply tsum_congr
  intro q
  rw [quarticWeilArchMixed,hC,Measure.smul_apply,Measure.smul_apply,he]

end SelmerRank.QuarticPoint
