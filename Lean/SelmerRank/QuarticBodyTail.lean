import SelmerRank.QuarticBodyDiff

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

open Filter

variable {P D : Type} (a : IntegralContent K) (c : ℕ)
  (Ω : (P × ArchPair K) × D → Prop) (u : QuarticBodyLabels K c → ℝ)
  (t : QuarticBodyLabels K c → P)

def quarticBodyFullAux (y : AdelicVectors K 5) (p : ArchPair K)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ :=
  let S := primes.val
  quarticBodyAux c Ω u t p y (S ∪ quarticDeltaStarData.activePrimes S y)

def quarticBodyFull (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ :=
  quarticFullVectorWeight a (quarticBodyVector q x) *
    quarticBodyFullAux a c Ω u t (quarticBodyVector q x) (quarticBodyPair x.val) primes

def quarticBodyPointError (Y : ℝ) (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) : ℝ≥0∞ :=
  let S := primes.val
  quarticDeltaStarData.weightError S Y
    (signedRecordWeight S (quarticRecordPlaceWeight a) (quarticBodyAux c Ω u t (quarticBodyPair x.val)))
    (quarticBodyVector q x)

theorem quarticBodyPointError_eq (Y : ℝ) (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (hx : x.val.nonsingular)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    quarticBodyPointError a c Ω u t Y q x primes = ENNReal.ofReal |quarticBodyFull a c Ω u t q x primes -
      quarticBodyTruncated a primes.val c Ω u t Y q x| := by
  rw [quarticBodyPointError,weightError,quarticBodyFull,quarticBodyVector_weight]
  have he := quarticBodyVector_signed q x a hx (quarticBodyAux c Ω u t (quarticBodyPair x.val)) primes
  dsimp only at he
  rw [he]
  rfl

theorem quarticBodyPointError_small (Y : ℝ) (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let y := quarticBodyVector q x
    let A := quarticDeltaStarData.activePrimes S y
    ((quarticDeltaStarData.selectedIdeal S y A).val.absNorm : ℝ) ≤ Y →
      quarticBodyPointError a c Ω u t Y q x primes = 0 := by
  intro S y A h
  exact quarticDeltaStarData.weightError_of_small S Y _ y h

theorem quarticBodyTruncated_eventually (Z : ℝ) (hZ : 0 < Z) (q : QuarticAdelicClass K)
    (g : QuarticArchGroup K)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    ∀ᶠ Y : ℝ in atTop,
      quarticBodySum a Z hZ q g (quarticBodyTruncated a primes.val c Ω u t Y q) =
        quarticBodySum a Z hZ q g (fun x => quarticBodyFull a c Ω u t q x primes) := by
  let S := primes.val
  let T := quarticBodyPoints a Z hZ q g
  let N (x : QuarticBodyPoint q) : ℝ :=
    let y := quarticBodyVector q x
    (quarticDeltaStarData.selectedIdeal S y (quarticDeltaStarData.activePrimes S y)).val.absNorm
  filter_upwards [eventually_ge_atTop (∑ x ∈ T,N x)] with Y hY
  apply Finset.sum_congr rfl
  intro x hx
  have h : N x ≤ Y := (Finset.single_le_sum (f:=N)
    (fun _ _ => Nat.cast_nonneg _) (show x ∈ T from hx)).trans hY
  have he := quarticBodyVector_truncated_eq q x a (quarticBodyPoints_regular a Z hZ q g x hx)
    (quarticBodyAux c Ω u t (quarticBodyPair x.val)) Y primes h
  simp only [quarticBodyFull,quarticBodyVector_weight]
  exact congrArg (_ * ·) he

theorem quarticBodyTruncated_error_majorant (Y : ℝ) (Z : ℝ) (hZ : 0 < Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    ENNReal.ofReal |quarticBodySum a Z hZ q g (fun x => quarticBodyFull a c Ω u t q x primes) -
      quarticBodySum a Z hZ q g
        (quarticBodyTruncated a primes.val c Ω u t Y q)| ≤
        ∑ x ∈ quarticBodyPoints a Z hZ q g, quarticBodyPointError a c Ω u t Y q x primes := by
  rw [quarticBodySum,quarticBodySum,←Finset.sum_sub_distrib]
  apply (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply Finset.sum_le_sum
  intro x hx
  have h := quarticBodyArchWeight_mem a Z hZ g x.val
  rw [quarticBodyPointError_eq _ _ _ _ _ _ _ _ (quarticBodyPoints_regular a Z hZ q g x hx) primes,
    ←mul_sub,abs_mul,abs_of_nonneg h.1]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) h.2)

theorem quarticBodyAux_haar_tail (hu : ∀ l, |u l| ≤ 1) (p : ArchPair K)
    (q : QuarticAdelicClass K) (Y : ℝ) (hY : 0 < Y)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let β := quarticNormalizedVectorChange q
    let D' := quarticDeltaStarData
    (∫⁻ z, let y := (twistedVectorEquiv β).symm z
           ENNReal.ofReal |quarticFullVectorWeight a y * quarticBodyFullAux a c Ω u t y p primes -
             D'.truncatedWeight S Y
              (signedRecordWeight S (quarticRecordPlaceWeight a) (quarticBodyAux c Ω u t p)) y|
      ∂twistedVectorLaw β) ≤ ENNReal.ofReal ((∑' I, D'.weightedRecordMass S I) / Y^(1/24:ℝ)) :=
  quarticActualRecordWeight_twisted_tail a q Y hY _ (quarticBodyAux_abs c Ω u hu t p) primes

end SelmerRank.QuarticPoint
