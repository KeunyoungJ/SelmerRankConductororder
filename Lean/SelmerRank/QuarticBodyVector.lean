import SelmerRank.QuarticBodyWindow
import SelmerRank.RepresentationPointTail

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

local instance bodyVectorCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

abbrev QuarticBodyPoint (q : QuarticAdelicClass K) :=
  {f : BinaryQuartic K // quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f)}

variable (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)

def quarticBodyVector : AdelicVectors K 5 :=
  (twistedVectorEquiv (quarticNormalizedVectorChange q)).symm
    (twistedDiagonal (quarticNormalizedVectorChange q) (quarticNormalizedTwistedEquiv q x))

theorem quarticBodyVector_model (v : FinitePrime K) :
    quarticLocalVectorModel v (quarticBodyVector q x v) =
      quarticAdelicNormalizedBeta q v • quarticAdelicModel x.val v := by
  have he : ∀ g h : BinaryQuartic (LocalField v), g.coeffs=h.coeffs → g=h := by
    intro g h he
    rw [←BinaryQuartic.ofCoeffs_coeffs g,←BinaryQuartic.ofCoeffs_coeffs h,he]
  apply he
  change _ = ((quarticAdelicNormalizedBeta q • quarticAdelicModel x.val) v).coeffs
  rw [quarticLocalVectorModel,BinaryQuartic.coeffs_ofCoeffs,quarticNormalizedBeta_coeffs]
  rfl

theorem quarticBodyVector_delta (v : FinitePrime K) :
    ((quarticDeltaStarData.eval (quarticBodyVector q x v) : LocalIntegers v) : LocalField v) =
      algebraMap K (LocalField v) (314928*x.val.discInvariant) := by
  let y := quarticBodyVector q x v
  have h := quarticLocalVectorModel_integral v y
  rw [quarticLocalVectorModel_deltaStar v y h,Subring.coe_mul,
    BinaryQuartic.integralLift_discInvariant,quarticBodyVector_model,
    quarticProjective_discInvariant]
  change _ * (x.val.map (algebraMap K (LocalField v))).discInvariant = _
  rw [BinaryQuartic.map_discInvariant,map_mul,map_ofNat]
  norm_cast

theorem quarticBodyVector_record (hx : x.val.nonsingular) :
    (∀ v, quarticDeltaStarData.eval (quarticBodyVector q x v) ≠ 0) ∧
    {v : FinitePrime K | quarticBodyVector q x v ∈ quarticDeltaStarData.deepRegion v 2}.Finite := by
  have hn : (314928*x.val.discInvariant : K) ≠ 0 := mul_ne_zero (by norm_num) hx
  have h (v : FinitePrime K) : quarticDeltaStarData.eval (quarticBodyVector q x v) ≠ 0 := by
    intro hz
    have he := quarticBodyVector_delta q x v
    rw [hz,ZeroMemClass.coe_zero] at he
    exact (map_ne_zero _).mpr hn he.symm
  refine ⟨h,(eventually_cofinite.mp (coeffOrder_cofinite (314928*x.val.discInvariant))).subset ?_⟩
  intro v hv he
  have hle := ((localResidueIdeal_iff v 2 _).mp hv).resolve_left (h v)
  have hu := localNatOrder_val v _ (h v)
  rw [quarticBodyVector_delta,localValuation_algebraMap_exp v hn,he,residueThreshold,
    WithZero.exp_injective.eq_iff] at hu
  omega

variable (a : IntegralContent K)

theorem quarticBodyVector_weight :
    quarticFullVectorWeight a (quarticBodyVector q x) =
      quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val) :=
  quarticFullVectorWeight_normalized a q x

theorem quarticBodyVector_weight_mem (hx : x.val.nonsingular) :
    quarticFullVectorWeight a (quarticBodyVector q x) ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hn,hf⟩ := quarticBodyVector_record q x hx
  rw [quarticFullVectorWeight_eq_active a _ hn hf]
  have h (v : FinitePrime K) : quarticRecordPlaceWeight a (quarticBodyVector q x) v ∈ Icc (0:ℝ) 1 :=
    quarticPlaceWeight_mem_Icc v _ _
  exact ⟨Finset.prod_nonneg fun v _ => (h v).1,
    (Finset.prod_le_prod₀ (fun v _ => (h v).1) fun v _ => (h v).2).trans_eq (by simp)⟩

theorem quarticBodyVector_weight_ne_zero (hx : x.val.nonsingular)
    (hw : quarticFullVectorWeight a (quarticBodyVector q x) ≠ 0) :
    contentIdeal (quarticNormalizedPair x.val hx) = (a.val : NFFractionalIdeal K) ∧
    ∀ v : FinitePrime K, SolubleAt (algebraMap K (LocalField v)) x.val := by
  obtain ⟨hn,hf⟩ := quarticBodyVector_record q x hx
  let S := quarticWeightExceptionalPlaces a
  let T := S ∪ quarticDeltaStarData.activePrimes S (quarticBodyVector q x)
  rw [quarticFullVectorWeight_eq_active a _ hn hf] at hw
  have hw' (v : FinitePrime K) : quarticRecordPlaceWeight a (quarticBodyVector q x) v ≠ 0 := by
    by_cases hv : v ∈ T
    · exact fun hz => hw (Finset.prod_eq_zero hv hz)
    have hs : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    obtain ⟨hsmall,hcontent⟩ := quarticWeightExceptionalPlaces_outside a v hs
    have hν : localNatOrder v (quarticDeltaStarData.eval (quarticBodyVector q x v)) ≤ 1 := by
      by_contra! h
      exact hv (Finset.mem_union_right _
        ((quarticDeltaStarData.activePrimes_mem S _ hf v).mpr
          ⟨(localResidueIdeal_iff v 2 _).mpr (.inr h),hs⟩))
    exact (quarticVectorPlaceWeight_good v a hsmall hcontent _ (hn v) hν).trans_ne one_ne_zero
  let p := quarticNormalizedPair x.val hx
  let f : Fiber p := ⟨x.val,rfl,rfl,hx⟩
  have hlocal (v : FinitePrime K) :
      contentOrder v p = contentAt a v ∧ SolubleAt (algebraMap K (LocalField v)) x.val := by
    have hv := hw' v
    rw [quarticRecordPlaceWeight,quarticVectorPlaceWeight,quarticBodyVector_model,
      quarticPlaceWeight] at hv
    split at hv
    · rename_i h
      exact ⟨(local_arrival_content v p f _).symm.trans h.2.2.2.1,
        (quarticLocalSoluble_projective_iff v _ _).mp h.2.2.2.2⟩
    · contradiction
  refine ⟨fractionalIdeal_eq_of_counts (contentIdeal_ne_zero p)
    (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero a.property)) ?_,
    fun v => (hlocal v).2⟩
  intro v
  rw [contentIdeal_count]
  exact (hlocal v).1

theorem quarticBodyVector_signed (hx : x.val.nonsingular)
    (Ψ : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let y := quarticBodyVector q x
    let A := quarticDeltaStarData.activePrimes S y
    signedRecordWeight S (quarticRecordPlaceWeight a) Ψ y A =
      quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val) * Ψ y (S ∪ A) := by
  obtain ⟨hn,hf⟩ := quarticBodyVector_record q x hx
  dsimp only
  rw [quarticDeltaStarData.signedRecordWeight_full,←quarticBodyVector_weight,
    quarticFullVectorWeight_eq_active a _ hn hf primes]

theorem quarticBodyVector_truncated_eq (hx : x.val.nonsingular)
    (Ψ : AdelicVectors K 5 → Finset (FinitePrime K) → ℝ) (Y : ℝ)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let y := quarticBodyVector q x
    let A := quarticDeltaStarData.activePrimes S y
    ((quarticDeltaStarData.selectedIdeal S y A).val.absNorm : ℝ) ≤ Y →
    quarticDeltaStarData.truncatedWeight S Y (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ) y =
      quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val) * Ψ y (S ∪ A) := by
  intro S y A h
  rw [←quarticBodyVector_signed q x a hx Ψ primes]
  unfold truncatedWeight
  rw [←recordDifference_exact A (signedRecordWeight S (quarticRecordPlaceWeight a) Ψ y)]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro T hT
  exact (Nat.cast_le.mpr (quarticDeltaStarData.selectedIdeal_norm_mono S y
    (Finset.mem_powerset.mp hT))).trans h

end SelmerRank.QuarticPoint
