import SelmerRank.QuarticBodySigned

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable {P D : Type} (a : IntegralContent K) (c : ℕ)
  (Ω : (P × ArchPair K) × D → Prop) (u : QuarticBodyLabels K c → ℝ)
  (t : QuarticBodyLabels K c → P) (hC : LocalConductorInput K) (X : ℝ)
  (U : IsoClass K → ℝ) (Z : ℝ) (hZ : 0 < Z) (q : QuarticAdelicClass K) (g : QuarticArchGroup K)

def quarticBodyExceptional (f : BinaryQuartic K) : Prop :=
  f.projectiveRoots.Nonempty ∨ ∃ h : f.nonsingular,
    rationalTorsionException 2 (pairClass (quarticNormalizedPair f h))

/-- The remaining auxiliary identification only asks for the conductor and
bounded test on points in the genuine shell with nonzero finite weight and
neither of the two global exceptions. -/
def quarticBodyTestMatches
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : Prop :=
  ∀ x ∈ quarticBodyPoints a Z hZ q g,
    quarticFullVectorWeight a (quarticBodyVector q x) ≠ 0 →
    ¬ quarticBodyExceptional x.val →
    ∀ hn : x.val.nonsingular,
      let E := pairClass (quarticNormalizedPair x.val hn)
      quarticBodyFullAux a c Ω u t (quarticBodyVector q x) (quarticBodyPair x.val) primes =
        if ((actualConductorData hC).candidateNorm E : ℝ) < X then U E else 0

def quarticBodyExceptionMass : ℝ :=
  ∑ x ∈ (quarticBodyPoints a Z hZ q g).filter (fun x => quarticBodyExceptional x.val),
    quarticBodyArchWeight a Z hZ g x.val * quarticFullVectorWeight a (quarticBodyVector q x)

theorem quarticBodySigned_exception (primes : QuarticRecordPrimeSet a) (hu : ∀ l, |u l| ≤ 1)
    (hm : quarticBodyTestMatches a c Ω u t hC X U Z hZ q g primes) :
    |quarticBodySigned hC X a Z hZ U q g -
        quarticBodySum a Z hZ q g (fun x => quarticBodyFull a c Ω u t q x primes)| ≤
      quarticBodyExceptionMass a Z hZ q g := by
  rw [quarticBodySigned,quarticBodySum,quarticBodySum,←Finset.sum_sub_distrib,
    quarticBodyExceptionMass,Finset.sum_filter]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x hx
  have hn := quarticBodyPoints_regular a Z hZ q g x hx
  have ha := (quarticBodyArchWeight_mem a Z hZ g x.val).1
  have hv := (quarticBodyVector_weight_mem q x a hn).1
  rw [quarticBodyFull,←mul_sub,←mul_sub,abs_mul,abs_of_nonneg ha,abs_mul,abs_of_nonneg hv]
  by_cases he : quarticBodyExceptional x.val
  · have hz : quarticBodyFactor hC X U x.val = 0 := by
      rw [quarticBodyFactor,dite_eq_left hn]
      dsimp only
      apply ite_eq_right
      rintro ⟨_,ht,hr⟩
      exact he.elim hr (fun h => ht (by obtain ⟨_,hh⟩ := h; exact hh))
    rw [ite_eq_left he,hz,zero_sub,abs_neg]
    apply mul_le_mul_of_nonneg_left _ ha
    exact mul_le_of_le_one_right hv (quarticBodyAux_abs c Ω u hu t _ _ _)
  · rw [ite_eq_right he]
    by_cases hw : quarticFullVectorWeight a (quarticBodyVector q x) = 0
    · simp [hw]
    have ht : ¬ rationalTorsionException 2 (pairClass (quarticNormalizedPair x.val hn)) :=
      fun h => he (.inr ⟨hn,h⟩)
    have hr : ¬ x.val.projectiveRoots.Nonempty := fun h => he (.inl h)
    have h := hm x hx hw he hn
    dsimp only at h
    rw [h,quarticBodyFactor,dite_eq_left hn]
    simp [ht,hr]

variable [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

/-- The signed coefficient tally of arithmeticOrbitShell_signed differs from
the finite cylinder volume sum by precisely the two exception types, the
pointwise record tail and a uniform Barroero–Widmer error. -/
theorem quarticBodySigned_comparison (hBW : BarroeroWidmerProjectionInput)
    (hc : quarticBodyPrecision a ≤ c) (hΩ : RealExpRegion _ Ω) (B δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (g : QuarticArchGroup K) (ρ : ℝ), 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      quarticArchGrowth g B Z ρ →
      ∀ (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      quarticBodyTestMatches a c Ω u t hC X U Z (zero_lt_one.trans_le hZ) q g primes →
      ENNReal.ofReal |quarticBodySigned hC X a Z (zero_lt_one.trans_le hZ) U q g -
        quarticBodyCylinderMain a S c Ω u t (Z^δ) Z (zero_lt_one.trans_le hZ) q g| ≤
          ENNReal.ofReal (quarticBodyExceptionMass a Z (zero_lt_one.trans_le hZ) q g) +
            (∑ x ∈ quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
              quarticBodyPointError a c Ω u t (Z^δ) q x primes) + ENNReal.ofReal (C*Z^(5/6-quarticLatticeSaving K/2)) := by
  intro S
  obtain ⟨C,hC',h⟩ := quarticBodyTruncated_discrepancy a S c Ω hBW hc hΩ B δ hd hsmall
  refine ⟨C,hC',?_⟩
  intro q Z hZ g ρ hρ hs hg u t hu hm
  let hp := zero_lt_one.trans_le hZ
  let b := quarticBodySum a Z hp q g (quarticBodyTruncated a S c Ω u t (Z^δ) q)
  let f := quarticBodySum a Z hp q g (fun x => quarticBodyFull a c Ω u t q x primes)
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ b _)).trans
  apply ENNReal.ofReal_add_le.trans
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (h q Z hZ g ρ hρ hs hg u t hu))
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ f _)).trans
  apply ENNReal.ofReal_add_le.trans
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (quarticBodySigned_exception a c Ω u t hC X U Z hp q g primes hu hm))
      (quarticBodyTruncated_error_majorant a c Ω u t (Z^δ) Z hp q g primes)

end SelmerRank.QuarticPoint
