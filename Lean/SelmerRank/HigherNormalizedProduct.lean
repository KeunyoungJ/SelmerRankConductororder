import SelmerRank.HigherActiveProduct
import SelmerRank.CubicFiniteProduct

/-! After the local upper bound, normalization of the finite
invariants brings the measure to the primitive pair space. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherLocalComparison
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (a : IntegralContent K)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)

def normalized := quarticNormalizeFinitePair a ∘ pairMap p

def activeMeasure :=
  (vectorLaw K (n+1)).withDensity fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x))

def primitiveMeasure (K : Type) [Field K] [NumberField K] : Measure (QuarticFinitePairSpace K) :=
  Measure.map quarticFinitePairCast ((rawPairHaarLaw K).restrict (Set.univ.pi (fun v => localGoodPair v)))

theorem normalized_upper (hp : ∀ v, Measurable (p v))
    (h : infiniteProductDensity (fun v x => ENNReal.ofReal (w v x)) =ᵐ[vectorLaw K (n+1)]
      fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)))
    (c : ℝ≥0∞)
    (h₁ : Measure.map (pairMap p) ((vectorLaw K (n+1)).withDensity
      (infiniteProductDensity (fun v x => ENNReal.ofReal (w v x)))) ≤
      c • (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a)) :
    Measure.map (normalized a p) (activeMeasure D S w) ≤
      (c * ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) • primitiveMeasure K := by
  have hm : Measurable (pairMap p) :=
    Measurable.of_eval fun v => (hp v).comp (measurable_pi_apply v)
  have hN := quarticNormalizeFinitePair_measurable a
  rw [normalized,activeMeasure,←withDensity_congr_ae h,←Measure.map_map hN hm]
  refine (Measure.map_mono h₁ hN).trans_eq ?_
  rw [Measure.map_smul _ hN.aemeasurable,quarticNormalizeFinitePair_map a CubicLocalChange.igusa,
    smul_smul,←quarticFinitePairCast_map_primitive]
  rfl


theorem active_bound
    (hw : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (hw' : AEMeasurable (fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)))
      (vectorLaw K (n+1)))
    (hp : ∀ v, Measurable (p v))
    (c : ℝ≥0∞) (h : Measure.map (normalized a p) (activeMeasure D S w) ≤ c • primitiveMeasure K)
    (F : AdelicVectors K (n+1) → ℝ) (hF : ∀ x, 0 ≤ F x)
    (G : QuarticFinitePairSpace K → ℝ≥0∞) (hG : Measurable G)
    (hFG : ∀ᵐ x ∂vectorLaw K (n+1), localProduct S w x (D.activePrimes S x) ≠ 0 →
      ENNReal.ofReal (F x) ≤ G (normalized a p x)) :
    ENNReal.ofReal (∫ x, localProduct S w x (D.activePrimes S x) * F x ∂vectorLaw K (n+1)) ≤
      c * ∫⁻ z, G z ∂primitiveMeasure K := by
  let f := fun x => localProduct S w x (D.activePrimes S x) * F x
  by_cases hi : Integrable f (vectorLaw K (n+1))
  · have hm : Measurable (normalized a p) :=
      (quarticNormalizeFinitePair_measurable a).comp
        (Measurable.of_eval fun v => (hp v).comp (measurable_pi_apply v))
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x =>
      mul_nonneg (product_range S w hw x _).1 (hF x))]
    refine (lintegral_mono_ae (f:=fun x => ENNReal.ofReal (f x))
      (g:=fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)) * G (normalized a p x)) ?_).trans ?_
    · filter_upwards [hFG] with x hx
      dsimp only [f]
      rw [ENNReal.ofReal_mul (product_range S w hw x _).1]
      by_cases h₀ : localProduct S w x (D.activePrimes S x) = 0
      · simp [h₀]
      exact mul_le_mul_of_nonneg_left (hx h₀) zero_le
    · change (∫⁻ x, ((fun y => ENNReal.ofReal (localProduct S w y (D.activePrimes S y))) *
          (G ∘ normalized a p)) x ∂vectorLaw K (n+1)) ≤ _
      rw [← lintegral_withDensity_eq_lintegral_mul₀ hw' (hG.comp hm).aemeasurable]
      change (∫⁻ x, G (normalized a p x) ∂activeMeasure D S w) ≤ _
      rw [← lintegral_map hG hm]
      refine (lintegral_mono' h (le_refl G)).trans_eq ?_
      rw [lintegral_smul_measure,smul_eq_mul]
  · rw [integral_undef hi,ENNReal.ofReal_zero]
    exact zero_le

end SelmerRank.HigherRecord
