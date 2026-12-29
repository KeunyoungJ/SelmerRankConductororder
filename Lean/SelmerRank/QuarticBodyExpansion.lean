import SelmerRank.QuarticBodyCoefficient

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable {P D : Type} (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
  (Ω : (P × ArchPair K) × D → Prop) (u : QuarticBodyLabels K c → ℝ)
  (t : QuarticBodyLabels K c → P) (p : ArchPair K)

def quarticRecordPointTerm (y : AdelicVectors K 5)
    (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) : ℝ :=
  if quarticRecordResidue S I c y = z.2 ∧ ∃ d, Ω ((quarticRecordParameter S I c t z,p),d)
  then quarticRecordCoefficient a S I c u z else 0

theorem quarticBodySum_prod {A B : Type} [Finite A] [Finite B] (f : A × B → ℝ)
    (r : B) (h : ∀ z, r ≠ z.2 → f z = 0) :
    (∑ᶠ z, f z) = ∑ᶠ i : A, f (i,r) := by
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_eq_single r
    (fun j _ hj => h (i,j) (Ne.symm hj)) (by simp))

theorem quarticBodySum_subsets (I : NonzeroIntegralIdeal K) (H : Prop)
    (f : Finset (FinitePrime K) → ℝ) (g : RecordSubset I → ℝ)
    (hg : ∀ J, g J = if H ∧ J.val ⊆ idealPrimeSupport I \ S then
      (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card * f J.val else 0) :
    (∑ᶠ J, g J) = if H then recordDifference f (idealPrimeSupport I \ S) else 0 := by
  let : Fintype (RecordSubset I) := Fintype.ofEquiv _ (recordSubsetEquiv I).symm
  rw [finsum_eq_sum_of_fintype]
  by_cases h : H
  · simp only [hg,h,true_and,ite_true,recordDifference]
    rw [←Finset.sum_filter]
    apply Finset.sum_bij (fun J _ => J.val)
    · exact fun J hJ => Finset.mem_powerset.mpr (Finset.mem_filter.mp hJ).2
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro J hJ
      have hh := Finset.mem_powerset.mp hJ
      exact ⟨⟨J,hh.trans Finset.sdiff_subset⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩
    · exact fun _ _ => rfl
  · simp [hg,h]

theorem quarticRecordPointTerm_sum (hc : quarticBodyPrecision a ≤ c)
    (y : AdelicVectors K 5) (hy : quarticRecordGood y) (I : NonzeroIntegralIdeal K) :
    (∑ᶠ z, quarticRecordPointTerm a S c Ω u t p y I z) =
      if quarticRecordSelected S I y then
        recordDifference (signedRecordWeight S (quarticRecordPlaceWeight a) (quarticBodyAux c Ω u t p) y)
          (idealPrimeSupport I \ S)
      else 0 := by
  let : Finite (RecordSubset I) := Finite.of_equiv _ (recordSubsetEquiv I).symm
  let : Finite (QuarticRecordResidues S I c) :=
    twistedResidueTuple_finite (QuarticRecordPlaces S I) (quarticRecordOrders S I c) 5
  let r := quarticRecordResidue S I c y
  refine (quarticBodySum_prod (A:=RecordSubset I) (B:=QuarticRecordResidues S I c)
    (quarticRecordPointTerm a S c Ω u t p y I) r ?_).trans ?_
  · intro z hz
    unfold quarticRecordPointTerm
    exact ite_eq_right (fun h => hz h.1)
  · apply quarticBodySum_subsets S I
    intro J
    refine Eq.trans ?_ (quarticRecordSummand_eq a S I c Ω u t p hc y hy J)
    simp only [quarticRecordPointTerm,quarticRecordSummand,r,true_and]

theorem quarticRecord_truncated_at (Y : ℝ) (y : AdelicVectors K 5)
    (f : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ) :
    quarticDeltaStarData.truncatedWeight S Y f y =
      quarticDeltaStarData.truncatedWeight S Y (fun _ => f y) y := by
  rw [truncatedWeight,truncatedWeight]

/-- The full signed truncation is a finite sum of genuine transformed
residue cylinder indicators. There is no post-truncation solubility test. -/
theorem quarticRecordPointTerm_expansion (hc : quarticBodyPrecision a ≤ c)
    (y : AdelicVectors K 5) (hy : quarticRecordGood y) (Y : ℝ) :
    quarticDeltaStarData.truncatedWeight S Y
      (signedRecordWeight S (quarticRecordPlaceWeight a) (quarticBodyAux c Ω u t p)) y =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z, quarticRecordPointTerm a S c Ω u t p y I z := by
  rw [quarticRecord_truncated_at,quarticRecordSelected_indices S Y y hy]
  exact Finset.sum_congr rfl (fun I _ => (quarticRecordPointTerm_sum a S c Ω u t p hc y hy I).symm)

def quarticBodyTruncated (Y : ℝ) (q : QuarticAdelicClass K) (x : QuarticBodyPoint q) : ℝ :=
  quarticDeltaStarData.truncatedWeight S Y
    (signedRecordWeight S (quarticRecordPlaceWeight a) (quarticBodyAux c Ω u t (quarticBodyPair x.val)))
    (quarticBodyVector q x)

theorem quarticBodyTruncated_sum (hc : quarticBodyPrecision a ≤ c) (Y : ℝ)
    (Z : ℝ) (hZ : 0 < Z) (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    quarticBodySum a Z hZ q g (quarticBodyTruncated a S c Ω u t Y q) =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z : QuarticRecordCylinders S I c,
        ∑ σ : ArchSectionLabels K, ∑ b : ArchSectionLabels K,
          quarticRecordCoefficient a S I c u z * (archSignStabilizer σ : ℝ)⁻¹ *
          (Nat.card (quarticResidueArchPointSet q (QuarticRecordPlaces S I)
            (quarticRecordOrders S I c) z.2
            (quarticShellWindow Ω σ b a Z hZ g (quarticRecordParameter S I c t z))) : ℝ) := by
  let L : ∀ I, Fintype (QuarticRecordCylinders S I c) :=
    fun I => @Fintype.ofFinite _ (quarticRecordCylinders_finite S I c)
  let R (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) (x : QuarticBodyPoint q) :=
    quarticRecordPointTerm a S c Ω u t (quarticBodyPair x.val) (quarticBodyVector q x) I z
  have he (x : QuarticBodyPoint q) (hx : x ∈ quarticBodyPoints a Z hZ q g) :
      quarticBodyTruncated a S c Ω u t Y q x =
        ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ z, R I z x := by
    rw [quarticBodyTruncated,quarticRecordPointTerm_expansion a S c Ω u t _ hc _
      (quarticBodyVector_record q x (quarticBodyPoints_regular a Z hZ q g x hx))]
    simp_rw [finsum_eq_sum_of_fintype]
    rfl
  unfold quarticBodySum
  rw [Finset.sum_congr rfl (fun x hx => congrArg (quarticBodyArchWeight a Z hZ g x.val * ·) (he x hx))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [finsum_eq_sum_of_fintype,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  exact quarticBodyResidue_sum a Z hZ q g Ω (quarticRecordParameter S I c t z)
    (QuarticRecordPlaces S I) (quarticRecordOrders S I c) z.2 (quarticRecordCoefficient a S I c u z)

end SelmerRank.QuarticPoint
