import SelmerRank.QuarticFinitePairNormalization
import SelmerRank.QuarticShellWindow
import SelmerRank.RawPairSieve
import SelmerRank.ActualPairHaarIntegral

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField Set MeasureTheory Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticPairCompletion (p : Pair K) : QuarticFinitePairSpace K :=
  fun v=>![algebraMap K (LocalField v) p.val.1,algebraMap K (LocalField v) p.val.2]

def quarticExactContentLocalPair (a : IntegralContent K) (p : Pair K)
    (ha : contentIdeal p=(a.val:NFFractionalIdeal K)) : FiniteLocalSpace K :=
  fun v=>prescribedLocalPair a 1 p v (by simpa using ha)

theorem quarticNormalizeFinitePair_rational (a : IntegralContent K) (p : Pair K)
    (ha : contentIdeal p=(a.val:NFFractionalIdeal K)) :
    quarticNormalizeFinitePair a (quarticPairCompletion p)=
      quarticFinitePairCast (quarticExactContentLocalPair a p ha) := by
  funext v
  let φ := algebraMap K (LocalField v)
  let c := contentAt a v
  let u := globalUniformizer v
  have ht : (localUniformizerPow v c.toNat)⁻¹=φ ((u^(-c):Kˣ):K) := by
    rw [localUniformizerPow,←map_inv₀,←Units.val_inv_eq_inv_val,←zpow_neg,
      Int.toNat_of_nonneg (contentAt_nonneg a v)]
  unfold quarticNormalizeFinitePair quarticPairCompletion quarticFinitePairCast
    quarticExactContentLocalPair prescribedLocalPair integralLocalPair
  rw [quarticPairDilation_apply,ht]
  funext i
  fin_cases i <;> simp [quarticIntegralPairCast,normalizedAt,twistPair,φ,c,u,←pow_mul]

theorem quarticExactContentLocalPair_stratum (hC : LocalConductorInput K)
    (a : IntegralContent K) (p : Pair K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (v : FinitePrime K) (j : ℕ) :
    quarticExactContentLocalPair a p ha v∈localQuotientStratum hC v j ↔
      quotientExponent hC (pairClass p) v=j := by
  change prescribedLocalPair a 1 p v _∈localQuotientStratum hC v j ↔ _
  rw [prescribedLocalPair_stratum]
  simp [contentAt,FractionalIdeal.count_one]

theorem quarticExactContentLocalPair_index (hC : LocalConductorInput K)
    (a : IntegralContent K) (p : Pair K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K)) :
    ∃ i : PositiveSieveIndex K,
      quarticExactContentLocalPair a p ha∈quotientIndexEvent hC i ∧
      (conductorQuotientIdeal hC (pairClass p)).absNorm=positiveQuotientNorm i := by
  let x := quarticExactContentLocalPair a p ha
  have hq (v : FinitePrime K) : localQuotientVector hC x v=quotientExponent hC (pairClass p) v :=
    ((quarticExactContentLocalPair_stratum hC a p ha v _).2 rfl).2.2
  have hfin : {v | localQuotientVector hC x v≠0}.Finite := by
    convert eventually_cofinite.mp (quotientExponent_cofinite hC (pairClass p)) using 1
    ext v
    simp only [Set.mem_ofPred_eq, hq]
  obtain ⟨i,hi⟩ := quotientVector_hasIndex hC x hfin
  have horders (v : FinitePrime K) : quotientExponent hC (pairClass p) v=signedPositiveOrder i.val v :=
    (hq v).symm.trans (congrFun hi v)
  refine ⟨i,?_ ,?_⟩
  · intro v _
    exact (quarticExactContentLocalPair_stratum hC a p ha v _).2 (horders v)
  · rw [positiveQuotientNorm_orderProduct,conductorQuotientIdeal,
      idealOfOrders_norm _ (quotientExponent_cofinite hC (pairClass p))]
    simp_rw [horders]

def quarticConductorCutGraph (z : (ℝ × ArchPair K) × ℝ) : Prop :=
  archPairHeight z.1.2*archRatio z.1.2 < z.1.1

theorem quarticConductorCutGraph_definable :
    RealExpRegion ((ℝ × ArchPair K) × ℝ) (quarticConductorCutGraph (K:=K)) := by
  let p : ((ℝ × ArchPair K) × ℝ) →ₗ[ℝ] ArchPair K :=
    (LinearMap.snd ℝ ℝ (ArchPair K)).comp (LinearMap.fst ℝ (ℝ × ArchPair K) ℝ)
  let T : ((ℝ × ArchPair K) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (ArchPair K)).comp (LinearMap.fst ℝ (ℝ × ArchPair K) ℝ)
  exact RealExpRegion.lt ((archHeight_definable.comp p).mul (archRatio_definable.comp p)) (.linear T)

theorem quarticConductorCutGraph_pair_iff (hC : LocalConductorInput K)
    (a : IntegralContent K) (p : Pair K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (i : PositiveSieveIndex K)
    (hi : (conductorQuotientIdeal hC (pairClass p)).absNorm=positiveQuotientNorm i) (X : ℝ) :
    (∃ w, quarticConductorCutGraph ((((excessNorm a)^12*(X*positiveQuotientNorm i)),
      archPairOf p),w)) ↔ ((actualConductorData hC).candidateNorm (pairClass p):ℝ)<X := by
  let E := pairClass p
  let N := (excessNorm a)^12
  have hN : 0<N := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) _
  have hp : archHeight p/N=correctedHeight E := by
    have hh := pairHeightAt_eq a 1 p (by simpa using ha)
    simpa [pairHeightAt,excessNorm,N,E,pairClass] using hh
  have hd : 0<positiveQuotientNorm i := by
    rw [←hi]
    exact_mod_cast conductorQuotient_norm_pos hC E
  have he : archHeight p*archDiscriminantRatio p=
      N*(((actualConductorData hC).candidateNorm E:ℝ)*positiveQuotientNorm i) := by
    calc
      _ = N*(correctedHeight E*classArchRatio E) := by
        rw [(div_eq_iff hN.ne').1 hp,show classArchRatio E=archDiscriminantRatio p from classArchRatio_eq p]
        ring
      _ = _ := by rw [←conductor_height_identity hC E,hi]
  simp only [quarticConductorCutGraph,archPairHeight_pair,archRatio_pair,exists_const]
  change archHeight p*archDiscriminantRatio p<N*(X*positiveQuotientNorm i) ↔ _
  rw [he,mul_lt_mul_iff_right₀ hN,mul_lt_mul_iff_left₀ hd]

end SelmerRank
