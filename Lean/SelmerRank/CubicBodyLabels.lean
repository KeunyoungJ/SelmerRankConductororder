import SelmerRank.CubicBodyWeight
import SelmerRank.RecordModulusPrecision

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]


abbrev CubicRecordPlaces (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) :=
  S ∪ idealPrimeSupport I

def cubicRecordOrders (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ)
    (v : CubicRecordPlaces S I) : ℕ := recordPrecisionOrder S I c v.val

abbrev CubicRecordResidues (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ) :=
  TwistedResidueTuple (CubicRecordPlaces S I) (cubicRecordOrders S I c) 10

def cubicRecordResidue (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ)
    (y : AdelicVectors K 10) : CubicRecordResidues S I c :=
  fun v => localVectorResidue v.val 10 (cubicRecordOrders S I c v) (y v.val)

/-- The auxiliary weight and archimedean cut may use the whole tuple of
selected places, exact discriminant orders and coefficient residues jointly. -/
abbrev CubicBodyLabels (K : Type) [Field K] [NumberField K] (c : ℕ) :=
  Σ J : Finset (FinitePrime K), ∀ v : J, Σ j : ℕ,
    Fin 10 → LocalIntegers v.val ⧸ localResidueIdeal v.val (c*(1+j))

def cubicBodyLabels (c : ℕ) (y : AdelicVectors K 10) (J : Finset (FinitePrime K)) :
    CubicBodyLabels K c :=
  ⟨J,fun v => let j := localNatOrder v.val (ternaryCubicDeltaStarData.eval (y v.val))
             ⟨j,localVectorResidue v.val 10 (c*(1+j)) (y v.val)⟩⟩

def cubicRecordGood (y : AdelicVectors K 10) : Prop :=
  (∀ v, ternaryCubicDeltaStarData.eval (y v) ≠ 0) ∧
    {v : FinitePrime K | y v ∈ ternaryCubicDeltaStarData.deepRegion v 2}.Finite

def cubicRecordSelected (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (y : AdelicVectors K 10) : Prop :=
  idealPrimeSupport I \ S ⊆ ternaryCubicDeltaStarData.activePrimes S y ∧
    ternaryCubicDeltaStarData.selectedIdeal S y (idealPrimeSupport I \ S) = I

theorem cubicRecordSelected_places (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) :
    (S ∪ (idealPrimeSupport I \ S)) = CubicRecordPlaces S I := by
  ext v
  simp only [CubicRecordPlaces,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem cubicRecordSelected_residue (a : IntegralContent K) (c : ℕ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v) (hc : 6 ≤ c)
    (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    {y z : AdelicVectors K 10} (hy : cubicRecordGood y) (hz : cubicRecordGood z)
    (hs : cubicRecordSelected S I y)
    (he : cubicRecordResidue S I c y = cubicRecordResidue S I c z) :
    cubicRecordSelected S I z ∧
      (∀ v ∈ CubicRecordPlaces S I, cubicRecordPlaceWeight a y v = cubicRecordPlaceWeight a z v) ∧
      (∀ J ⊆ CubicRecordPlaces S I, cubicBodyLabels c y J = cubicBodyLabels c z J) := by
  let D := ternaryCubicDeltaStarData
  let T := idealPrimeSupport I \ S
  have hv (v : FinitePrime K) (h : v ∈ CubicRecordPlaces S I) :
      localVectorResidue v 10 (c*(1+localNatOrder v (D.eval (y v)))) (y v) =
        localVectorResidue v 10 (c*(1+localNatOrder v (D.eval (y v)))) (z v) := by
    have hh := congrFun he ⟨v,h⟩
    change localVectorResidue v 10 (recordPrecisionOrder S I c v) (y v) =
      localVectorResidue v 10 (recordPrecisionOrder S I c v) (z v) at hh
    have hj := D.selectedRecord_precision S T y c v (by rw [hs.2]; exact h)
    rw [show D.selectedIdeal S y T = I from hs.2] at hj
    rw [hj] at hh
    exact hh
  have hp (v : FinitePrime K) (h : v ∈ CubicRecordPlaces S I) :
      localNatOrder v (D.eval (z v)) = localNatOrder v (D.eval (y v)) ∧
      cubicRecordPlaceWeight a y v = cubicRecordPlaceWeight a z v :=
    (cubicVectorPlaceWeight_scaled_precision v (hInv v) a (y v) (z v) (hy.1 v)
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
    rw [ternaryCubicDeltaStarData.selectedMultiplicity,ternaryCubicDeltaStarData.selectedMultiplicity,
      selectedOrder,selectedOrder,cubicRecordSelected_places]
    split
    · exact (hp v (by assumption)).1
    · rfl
  · intro J hJ
    unfold cubicBodyLabels
    congr 1
    funext v
    dsimp only
    have hj := (hp v.val (hJ v.property)).1
    change localNatOrder v.val (ternaryCubicDeltaStarData.eval (z v.val)) =
      localNatOrder v.val (ternaryCubicDeltaStarData.eval (y v.val)) at hj
    rw [hj]
    exact congrArg (Sigma.mk _) (hv v.val (hJ v.property))

theorem cubicRecordSelected_indices (S : Finset (FinitePrime K)) (Y : ℝ)
    (y : AdelicVectors K 10) (hy : cubicRecordGood y) (f : Finset (FinitePrime K) → ℝ) :
    ternaryCubicDeltaStarData.truncatedWeight S Y (fun _ => f) y =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        if cubicRecordSelected S I y then recordDifference f (idealPrimeSupport I \ S) else 0 := by
  let D := ternaryCubicDeltaStarData
  rw [truncatedWeight,←Finset.sum_filter]
  refine Finset.sum_bij' (fun T _ => D.selectedIdeal S y T) (fun I _ => idealPrimeSupport I \ S)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT,hY⟩ := Finset.mem_filter.mp hT
    have h := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hY,?_⟩
    unfold cubicRecordSelected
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

end SelmerRank.CubicPoint
