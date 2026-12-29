import SelmerRank.QuarticBodyPoints

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


abbrev QuarticRecordResidues (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ) :=
  TwistedResidueTuple (QuarticRecordPlaces S I) (quarticRecordOrders S I c) 5

def quarticRecordResidue (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ)
    (y : AdelicVectors K 5) : QuarticRecordResidues S I c :=
  fun v => localVectorResidue v.val 5 (quarticRecordOrders S I c v) (y v.val)

/-- The auxiliary weight and archimedean cut may use the whole tuple of
selected places, exact discriminant orders and coefficient residues jointly. -/
abbrev QuarticBodyLabels (K : Type) [Field K] [NumberField K] (c : ℕ) :=
  Σ J : Finset (FinitePrime K), ∀ v : J, Σ j : ℕ,
    Fin 5 → LocalIntegers v.val ⧸ localResidueIdeal v.val (c*(1+j))

def quarticBodyLabels (c : ℕ) (y : AdelicVectors K 5) (J : Finset (FinitePrime K)) :
    QuarticBodyLabels K c :=
  ⟨J,fun v => let j := localNatOrder v.val (quarticDeltaStarData.eval (y v.val))
             ⟨j,localVectorResidue v.val 5 (c*(1+j)) (y v.val)⟩⟩

def quarticBodyPrecision (a : IntegralContent K) : ℕ :=
  (quarticVectorPlaceWeight_scaled_precision a).choose

theorem quarticBodyPrecision_pos (a : IntegralContent K) : 0 < quarticBodyPrecision a :=
  (quarticVectorPlaceWeight_scaled_precision a).choose_spec.1

def quarticRecordGood (y : AdelicVectors K 5) : Prop :=
  (∀ v, quarticDeltaStarData.eval (y v) ≠ 0) ∧
    {v : FinitePrime K | y v ∈ quarticDeltaStarData.deepRegion v 2}.Finite

def quarticRecordSelected (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (y : AdelicVectors K 5) : Prop :=
  idealPrimeSupport I \ S ⊆ quarticDeltaStarData.activePrimes S y ∧
    quarticDeltaStarData.selectedIdeal S y (idealPrimeSupport I \ S) = I

theorem quarticRecordSelected_places (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) :
    (S ∪ (idealPrimeSupport I \ S)) = QuarticRecordPlaces S I := by
  ext v
  simp only [QuarticRecordPlaces,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem quarticRecordSelected_residue (a : IntegralContent K) (c : ℕ)
    (hc : quarticBodyPrecision a ≤ c)
    (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    {y z : AdelicVectors K 5} (hy : quarticRecordGood y) (hz : quarticRecordGood z)
    (hs : quarticRecordSelected S I y)
    (he : quarticRecordResidue S I c y = quarticRecordResidue S I c z) :
    quarticRecordSelected S I z ∧
      (∀ v ∈ QuarticRecordPlaces S I, quarticRecordPlaceWeight a y v = quarticRecordPlaceWeight a z v) ∧
      (∀ J ⊆ QuarticRecordPlaces S I, quarticBodyLabels c y J = quarticBodyLabels c z J) := by
  let D := quarticDeltaStarData
  let T := idealPrimeSupport I \ S
  have hv (v : FinitePrime K) (h : v ∈ QuarticRecordPlaces S I) :
      localVectorResidue v 5 (c*(1+localNatOrder v (D.eval (y v)))) (y v) =
        localVectorResidue v 5 (c*(1+localNatOrder v (D.eval (y v)))) (z v) := by
    have hh := congrFun he ⟨v,h⟩
    change localVectorResidue v 5 (recordPrecisionOrder S I c v) (y v) =
      localVectorResidue v 5 (recordPrecisionOrder S I c v) (z v) at hh
    have hj := D.selectedRecord_precision S T y c v (by rw [hs.2]; exact h)
    rw [show D.selectedIdeal S y T = I from hs.2] at hj
    rw [hj] at hh
    exact hh
  have hp (v : FinitePrime K) (h : v ∈ QuarticRecordPlaces S I) :
      localNatOrder v (D.eval (z v)) = localNatOrder v (D.eval (y v)) ∧
      quarticRecordPlaceWeight a y v = quarticRecordPlaceWeight a z v :=
    ((quarticVectorPlaceWeight_scaled_precision a).choose_spec.2 v (y v) (z v) (hy.1 v)
      _ (Nat.mul_le_mul_right _ hc) (fun i => Ideal.Quotient.eq.mp (congrFun (hv v h) i))).2
  refine ⟨⟨?_,?_⟩,fun v h => (hp v h).2,?_⟩
  · intro v h
    obtain ⟨hd,hn⟩ := (D.activePrimes_mem S y hy.2 v).mp (hs.1 h)
    have hj := ((localResidueIdeal_iff v 2 _).mp hd).resolve_left (hy.1 v)
    refine (D.activePrimes_mem S z hz.2 v).mpr ⟨(localResidueIdeal_iff v 2 _).mpr (.inr ?_),hn⟩
    exact hj.trans_eq (hp v (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)).1.symm
  · apply Eq.trans _ hs.2
    apply idealPrimeMultiplicity_injective
    funext v
    rw [quarticDeltaStarData.selectedMultiplicity,quarticDeltaStarData.selectedMultiplicity,
      selectedOrder,selectedOrder,quarticRecordSelected_places]
    split
    · exact (hp v (by assumption)).1
    · rfl
  · intro J hJ
    unfold quarticBodyLabels
    congr 1
    funext v
    dsimp only
    have hj := (hp v.val (hJ v.property)).1
    change localNatOrder v.val (quarticDeltaStarData.eval (z v.val)) =
      localNatOrder v.val (quarticDeltaStarData.eval (y v.val)) at hj
    rw [hj]
    exact congrArg (Sigma.mk _) (hv v.val (hJ v.property))

theorem quarticRecordSelected_indices (S : Finset (FinitePrime K)) (Y : ℝ)
    (y : AdelicVectors K 5) (hy : quarticRecordGood y) (f : Finset (FinitePrime K) → ℝ) :
    quarticDeltaStarData.truncatedWeight S Y (fun _ => f) y =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        if quarticRecordSelected S I y then recordDifference f (idealPrimeSupport I \ S) else 0 := by
  let D := quarticDeltaStarData
  rw [truncatedWeight,←Finset.sum_filter]
  refine Finset.sum_bij' (fun T _ => D.selectedIdeal S y T) (fun I _ => idealPrimeSupport I \ S)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT,hY⟩ := Finset.mem_filter.mp hT
    have h := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hY,?_⟩
    unfold quarticRecordSelected
    rw [D.selectedSupport_diff S y hy.1 hy.2 T h]
    exact ⟨h,rfl⟩
  · intro I hI
    obtain ⟨hY,hs⟩ := Finset.mem_filter.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1,?_⟩
    rw [hs.2]
    exact (Set.Finite.mem_toFinset _).mp hY
  · exact fun T hT => D.selectedSupport_diff S y hy.1 hy.2 T
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
  · exact fun I hI => (Finset.mem_filter.mp hI).2.2
  · intro T hT
    rw [D.selectedSupport_diff S y hy.1 hy.2 T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]

end SelmerRank.QuarticPoint
