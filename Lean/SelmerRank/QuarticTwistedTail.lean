import SelmerRank.QuarticClearedRepresentatives

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField MatrixGroups Topology ENNReal Pointwise nonZeroDivisors


section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

/-- Averaged truncation of the actual twisted lattice records on the body.
All points in the signed expansion, including those with rational roots,
are allowed. A common exponent ρ/2 leaves room for the fixed denominator. -/
theorem quarticTwistedTail_powerSaving (Q : QuarticAdelicClass K) (A : IntegralContent K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ R : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8)
    (primes : QuarticRecordPrimeSet A := quarticDefaultRecordPrimeSet A) :
    ∃ m : ℕ, ∃ M Z₀ η : ℝ, 0 ≤ M ∧ 2 ≤ Z₀ ∧ 0 < η ∧ η < 5/6 ∧
      ∀ Z ≥ Z₀, ∀ (hZ : 0 < Z) (F : Set (QuarticArchGroup K)),
      IsFundamentalDomain (quarticBetaArchGroup Q) F (quarticArchHaarMeasure K) →
      ∀ (T : QuarticArchGroup K → Finset (QuarticTwistedPoint Q))
        (Ψ : QuarticArchGroup K → QuarticTwistedPoint Q → AdelicVectors K 5 → Finset (FinitePrime K) → ℝ),
      (∀ g f x J, |Ψ g f x J| ≤ 1) →
      (∀ g ∈ F, ∀ f ∈ T g, QuarticTailWindow A Z hZ g f.val) →
      (∀ g ∈ F, ∀ f ∈ T g, ∀ i, ‖quarticMixedCoeffs f.val i‖ ≤ R * Z^(quarticBoxExponent K (ρ/2))) →
      let μ := quarticArchHaarMeasure K
      (∫⁻ g in F, ∑ f ∈ T g, quarticTwistedWeightError A (Z^a) (Ψ g f) f primes ∂μ) ≤
        ENNReal.ofReal (M * Z^(5/6-η)) *
          (μ F + ((m:ℝ≥0∞)*(24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))) * μ (quarticArchSmallWindow K)⁻¹) := by
  obtain ⟨c⟩ := quarticRecordClearing_nonempty Q primes.val
  obtain ⟨B,c₁,c₂,hB,hc,hbounds⟩ := c.bounds A
  obtain ⟨m,M,Z₁,η,hM,hZ₁,hη,hη',htail⟩ := quarticBetaArchTail_average_powerSaving Q
    hBW hA hC hS hP negative h C hf a b ρ B c₁ c₂ ha ha' hb hba hb' hρ hρ' hsave hB hc
  obtain ⟨Z₂,hbox⟩ := c.large_box R ρ hρ
  obtain ⟨D,hD,hcost⟩ := c.weight_bound (primes := primes) (η/2) (by positivity)
  refine ⟨m,D*B^(η/2)*M,max Z₁ Z₂,η/2,by positivity,hZ₁.trans (le_max_left _ _),by positivity,by linarith,?_⟩
  intro Z hZ₀ hZ F hF T Ψ hΨ hw hb₀ μ
  let L := Z^(1/(Module.finrank ℚ K:ℝ))
  let E (g : QuarticArchGroup K) (f : QuarticTwistedPoint Q) := quarticTwistedWeightError A (Z^a) (Ψ g f) f primes
  let U (g : QuarticArchGroup K) := (T g).filter fun f => E g f ≠ 0
  let V (g : QuarticArchGroup K) := (U g).image c.point
  let W := quarticArchSmallWindow K
  let J := ((m:ℝ≥0∞)*(24:ℝ≥0∞)^(Fintype.card (InfinitePlace K)))
  obtain ⟨r,u,hr,hu,hrep⟩ := c.representatives A Z hZ a b B c₁ c₂ L
  have hcnt : (∫⁻ g in F, ((U g).card:ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (M*Z^(5/6-η)) * (μ F + J * μ W⁻¹) := by
    have he : ∀ g, (U g).card = (V g).card := fun g => (Finset.card_image_of_injective _ c.injective).symm
    simp_rw [he]
    refine htail Z ((le_max_left _ _).trans hZ₀) L (by unfold L; positivity) F W hF
      quarticArchSmallWindow_compact.measurableSet r hr u hu V ?_ ?_
    · intro g hg x hx hx'
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
      have hmem := (Finset.mem_filter.mp hf).1
      exact ⟨hbox Z ((le_max_right _ _).trans hZ₀) hZ f (hb₀ g hg f hmem),
        c.ne f (hw g hg f hmem).nonsingular,hx'⟩
    · intro g hg x hx hx'
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hmem,he'⟩ := Finset.mem_filter.mp hf
      have hwin := hw g hg f hmem
      have hs : quarticSmallBadTailCondition ⟨c.point f,c.ne f hwin.nonsingular⟩ Z a b B c₁ c₂ L :=
        ⟨hx',c.weight_support (primes := primes) f hwin.nonsingular _ _ he',hbounds Z hZ g f hwin⟩
      exact ⟨_,hs,hrep f g hwin hs⟩
  have hcost' : ∀ g ∈ F, ∀ f ∈ U g, E g f ≤ ENNReal.ofReal (D*B^(η/2)*Z^(η/2)) := by
    intro g hg f hfg
    have hwin := hw g hg f (Finset.mem_filter.mp hfg).1
    have he := hcost f hwin.nonsingular (B*Z) (Z^a) (hbounds Z hZ g f hwin).1 (Ψ g f) (hΨ g f)
    rw [Real.mul_rpow hB.le hZ.le,←mul_assoc] at he
    exact he
  have hwt := weightedTail_lintegral_bound_null μ F U E Z M (D*B^(η/2)) η (η/2) hZ hM
    (by positivity) (μ F + J * μ W⁻¹) hcnt hcost' hF.nullMeasurableSet
  rw [show (5/6:ℝ)-η+η/2=5/6-η/2 by ring] at hwt
  have he (g : QuarticArchGroup K) : ∑ f ∈ T g, E g f = ∑ f ∈ U g, E g f :=
    (Finset.sum_filter_of_ne (fun _ _ hn => hn)).symm
  change (∫⁻ g in F, ∑ f ∈ T g, E g f ∂μ) ≤ _
  simp_rw [he]
  exact hwt

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
variable {q : QuarticAdelicClass K} {S : Finset (FinitePrime K)}
open QuarticPoint NumberField.mixedEmbedding

/-- Clearing denominators changes each coefficient's congruence depth by
the order of the denominator plus the exponent of its coefficient ideal. -/
theorem QuarticRecordClearing.local_precision (c : QuarticRecordClearing q S)
    (f h : QuarticTwistedPoint q) (v : FinitePrime K) (j : ℕ) :
    localVectorCongruent v (quarticRecordVector f v) (quarticRecordVector h v) j ↔
      ∀ i : Fin 5, c.point f i = c.point h i ∨
        (j:ℤ) + coeffOrder v (c.d:K) + FractionalIdeal.count K v (quarticCoefficientIdeal q i).val ≤
          coeffOrder v ((c.point f i:K) - (c.point h i:K)) := by
  apply forall_congr'
  intro i
  let φ := algebraMap K (LocalField v)
  let t := quarticClassLocalDiagonal (quarticAdelicChosenClass q) v
  have he : (quarticRecordVector f v i : LocalField v) - (quarticRecordVector h v i : LocalField v) =
      φ (f.val.coeffs i - h.val.coeffs i) * (quarticDiagonalWeights t i : LocalField v) := by
    rw [map_sub,sub_mul]
    rfl
  change localValuation v ((quarticRecordVector f v i : LocalField v) - (quarticRecordVector h v i : LocalField v))
    ≤ residueThreshold j ↔ _
  have heq : c.point f i = c.point h i ↔ f.val.coeffs i = h.val.coeffs i := by
    rw [← RingOfIntegers.coe_injective.eq_iff]
    change (c.point f i:K) = (c.point h i:K) ↔ _
    rw [c.coeff,c.coeff,mul_right_inj' c.hd]
  rw [he,heq,c.coeff,c.coeff,←mul_sub]
  by_cases hfh : f.val.coeffs i = h.val.coeffs i
  · simp [hfh]
  have hd := sub_ne_zero.mpr hfh
  rw [or_iff_right hfh,map_mul,quarticNormalizedWeight_value,quarticCoefficientIdeal_count,
    localValuation_algebraMap_exp v hd,←WithZero.exp_add,residueThreshold,WithZero.exp_le_exp,
    coeffOrder_mul v c.hd hd]
  omega

theorem QuarticRecordClearing.twisted_precision (c : QuarticRecordClearing q S)
    (f h : QuarticTwistedPoint q) (T : Finset (FinitePrime K)) (n : T → ℕ) :
    twistedGlobalResidue (quarticNormalizedVectorChange q) T n (quarticNormalizedTwistedEquiv q f) =
      twistedGlobalResidue (quarticNormalizedVectorChange q) T n (quarticNormalizedTwistedEquiv q h) ↔
    ∀ v : T, ∀ i : Fin 5, c.point f i = c.point h i ∨
      (n v:ℤ) + coeffOrder v.val (c.d:K) + FractionalIdeal.count K v.val (quarticCoefficientIdeal q i).val ≤
        coeffOrder v.val ((c.point f i:K) - (c.point h i:K)) := by
  rw [funext_iff]
  apply forall_congr'
  intro v
  rw [←c.local_precision f h v.val (n v),funext_iff]
  apply forall_congr'
  intro i
  exact Ideal.Quotient.eq

theorem QuarticRecordClearing.record_order (c : QuarticRecordClearing q S)
    (f : QuarticTwistedPoint q) (hf : f.val.nonsingular) (T : Finset (FinitePrime K)) (k : ℕ)
    (v : QuarticRecordPlaces S (quarticDeltaStarData.selectedIdeal S (quarticRecordVector f) T)) :
    (quarticRecordOrders S (quarticDeltaStarData.selectedIdeal S (quarticRecordVector f) T) k v : ℤ) =
      (k:ℤ) * (1 + coeffOrder v.val (algebraMap (𝓞 K) K (quarticDeltaStarData.eval (c.point f))) -
        6 * coeffOrder v.val (c.d:K)) := by
  rw [quarticRecordOrders,quarticDeltaStarData.selectedRecord_precision S T _ k v.val v.property,c.order f hf]
  push_cast
  ring

end SelmerRank
end

section
namespace SelmerRank
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem QuarticTailWindow.support {a : IntegralContent K} {Z : ℝ} {hZ : 0 < Z}
    {g : QuarticArchGroup K} {f : BinaryQuartic K} (h : QuarticTailWindow a Z hZ g f) :
    QuarticArchWindowSupport (2*(excessNorm a)^12) Z g (quarticArchEmbedding f) := by
  obtain ⟨p,hp,σ,b,hh⟩ := h
  let H := 2*(excessNorm a)^12
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (excessNorm_one_le a))
  refine ⟨σ,b,H*Z,archPairHeight p * archRatio p + 1,Z,hZ,
    le_mul_of_one_le_left hZ.le hH,
    mul_le_mul_of_nonneg_right (le_max_right _ _) hZ.le,?_⟩
  apply (archWindowCut_iff _ _ _ _ _ (archQuarticScale_pos K hZ) _ _).mpr
  have hp' : p ∈ archConductorCut (H*Z) (archPairHeight p * archRatio p + 1) := by
    refine ⟨hp.1,hp.2.2.trans_eq ?_,by linarith⟩
    unfold H
    ring
  exact ⟨p,hp',hh⟩

end SelmerRank
end
