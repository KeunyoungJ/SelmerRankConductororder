import SelmerRank.HigherCellHaar
import SelmerRank.HigherCellLabel

/-! Nonnegative Haar tests on the joint finite labels. They agree
with the normalized pair tests wherever the active weight is nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant QuarticPoint QuarticArchChart
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hb : b ≠ 0)
    (a : IntegralContent K) (hC : LocalConductorInput K)
    (c : ℕ) (S : Finset (FinitePrime K)) (X Z : ℝ)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)
    (hw : ∀ v x, D.eval x ≠ 0 → localNatOrder v (D.eval x) ≤ 1 → v ∉ S → w v x = 1)
    (hw' : ∀ v x, w v x ≠ 0 → content I v (localNatOrder v b + (contentAt a v).toNat) x)
    (hA : ∀ v x, p v x 0 = I.evalA (HigherLocalComparison.castIntegral v _ x) / (b:LocalField v)^4)
    (hB : ∀ v x, p v x 1 = I.evalB (HigherLocalComparison.castIntegral v _ x) / (b:LocalField v)^6)

def unitVolume (l : Labels K (n+1) c) :=
  volume (shellBase quarticConductorCutGraph a Z (conductorParameter I b a hC c X l))

include hb hw hw' hA hB in
theorem unit_volume (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (hZ : 0 < Z) (y : AdelicVectors K (n+1)) (hy : RegularVector D y)
    (h : localProduct S w y (D.activePrimes S y) ≠ 0) :
    unitVolume I b a hC c X Z (labels D c y (S ∪ D.activePrimes S y)) =
      shellIntegrand a hC X Z (normalized a p y) := by
  obtain ⟨q,hq,he,hcast⟩ := primitive_witness I b hb a S w p hw hw' hA hB y hy h
  obtain ⟨i,hi⟩ := primitive_index I b hb a S hC hExc y hy q hq he
  rw [unitVolume,conductorParameter_index I b hb a hC hS hP c hc X S hExc y hy q i he hi,
    hcast,shell_value a hC X Z hZ q i hi]

variable (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def cellVolume (l : Labels K (n+1) c) :=
  ENNReal.ofReal (cellWeight I b R H Γ i a c l *
    volume.real (shellBase (quarticCellCutGraph H Γ i) a Z (quarticCellParameter H Γ i a X)))

include hb hw hw' hA hB in
theorem cell_volume (hR : LocalRootStability R)
    (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c) (hS : i.1.1 ⊆ S)
    (y : AdelicVectors K (n+1)) (hy : RegularVector D y)
    (h : localProduct S w y (D.activePrimes S y) ≠ 0) :
    cellVolume I b a hC c X Z R H Γ i (labels D c y (S ∪ D.activePrimes S y)) =
      cellIntegrand R H Γ i a X Z (normalized a p y) := by
  obtain ⟨q,hq,he,hcast⟩ := primitive_witness I b hb a S w p hw hw' hA hB y hy h
  rw [cellVolume,cellWeight_full I b hb R H Γ i hR a c hc S hS y hy q hq he,hcast]
  have hmem : quarticFinitePairCast q ∈ quarticCompletedCellEvent R H Γ i ↔ q ∈ cellFiniteEvent R H Γ i :=
    Set.ext_iff.mp (quarticCompletedCellEvent_preimage R H Γ i) q
  by_cases hx : q ∈ cellFiniteEvent R H Γ i
  · rw [cellIntegrand,indicator_of_mem (hmem.mpr hx)]
    simp [ind,hx]
  · rw [cellIntegrand,indicator_of_notMem (fun h => hx (hmem.mp h))]
    simp [ind,hx]


open CubicWeilUnfold QuarticComparison

theorem active_shell_bound
    (hw : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (hw' : AEMeasurable (fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)))
      (vectorLaw K (n+1)))
    (hp : ∀ v, Measurable (p v))
    (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (h : Measure.map (normalized a p) (activeMeasure D S w) ≤
      (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) *
        ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) • primitiveMeasure K)
    (hn : 0 < n) (he : 0 < e)
    (F : Labels K (n+1) c → ℝ) (hF : ∀ l, 0 ≤ F l)
    (G : QuarticFinitePairSpace K → ℝ≥0∞) (hG : Measurable G)
    (L : ℝ) (hL : (∫⁻ z, G z ∂primitiveMeasure K) =
      ENNReal.ofReal ((excessNorm a)^10 * baseCovolume K * L))
    (μ : ℝ≥0∞)
    (hFG : ∀ x, RegularVector D x → localProduct S w x (D.activePrimes S x) ≠ 0 →
      ENNReal.ofReal (F (labels D c x (S ∪ D.activePrimes S x))) ≤
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) * G (normalized a p x)) :
    (∫ x, localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x)) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) ≤
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * |L|) := by
  let R := μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K
  have hR : 0 ≤ R := by unfold R; positivity
  have h₁ := active_bound D S w a p hw hw' hp _ h
    (fun x => F (labels D c x (S ∪ D.activePrimes S x))) (fun _ => hF _)
    (fun z => ENNReal.ofReal R * G z) (measurable_const.mul hG) ((D.record_ae hn he).mono hFG)
  rw [lintegral_const_mul _ hG,hL] at h₁
  have hC₀ := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  have hA₀ : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have hL₀ := representationGoodFactor_product (K:=K) r
  have hP := HigherWeilLocalFactor.product K hJ hr
  have hQ : 0 < ∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v :=
    pos_of_mul_pos_right (hP.trans_gt hL₀.2) (by positivity)
  have h₂ := ENNReal.toReal_mono (by finiteness) h₁
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => mul_nonneg (product_range S w hw x _).1 (hF _))),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hQ.le,ENNReal.toReal_ofReal hR,ENNReal.toReal_ofReal (by positivity)] at h₂
  have h₃ : (ENNReal.ofReal ((excessNorm a)^10 * baseCovolume K * L)).toReal ≤
      (excessNorm a)^10 * baseCovolume K * |L| := by
    rw [ENNReal.toReal_ofReal']
    exact max_le (mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold baseCovolume; positivity))
      (by unfold baseCovolume; positivity)
  refine (div_le_div_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ hR) (by positivity))) (pow_nonneg hC₀.le _)).trans_eq ?_
  rw [localFactor,scalar,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal hL₀.2.le,
    ENNReal.toReal_ofReal (show 0 ≤ covol K from hC₀.le),←hP]
  change (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) * ((excessNorm a)^10)⁻¹ *
    (R * ((excessNorm a)^10 * baseCovolume K * |L|)) / _ = _
  unfold R baseCovolume covol
  rw [show n + 1 = n - 1 + 2 by omega, pow_add]
  field_simp


variable (hW : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (hm : AEMeasurable (fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)))
      (vectorLaw K (n+1)))
    (hp : ∀ v, Measurable (p v))
    (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (h : Measure.map (normalized a p) (activeMeasure D S w) ≤
      (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) *
        ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) • primitiveMeasure K)
    (hn : 0 < n) (he : 0 < e)
    (F : Labels K (n+1) c → ℝ) (hF : ∀ l, 0 ≤ F l) (μ : ℝ≥0∞)

include hb hw hw' hA hB hW hm hp hJ hr h hn he hF in
theorem active_unit_bound
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (hZ : 0 < Z)
    (hV : ∀ l, ENNReal.ofReal (F l) ≤
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
        unitVolume I b a hC c X Z l) :
    (∫ x, localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x)) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) ≤
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * |rawShellVolume hC X Z|) := by
  refine active_shell_bound a c S w p hW hm hp J r hJ hr h hn he F hF _
    (shell_measurable a hC hS X Z) _ (shell_integral a hC hS X Z hZ) μ (fun x hx hw₀ => ?_)
  rw [← unit_volume I b hb a hC c S X Z w p hw hw' hA hB hS hP hc hExc hZ x hx hw₀]
  exact hV _

include hb hw hw' hA hB hW hm hp hJ hr h hn he hF in
theorem active_cell_bound
    (hR : LocalRootStability R) (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c)
    (hS : i.1.1 ⊆ S) (hX : 0 < X) (hZ : 0 < Z)
    (hV : ∀ l, ENNReal.ofReal (F l) ≤
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
        cellVolume I b a hC c X Z R H Γ i l) :
    (∫ x, localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x)) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) ≤
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * |cellShellVolume R H Γ i X Z|) := by
  refine active_shell_bound a c S w p hW hm hp J r hJ hr h hn he F hF _
    (cell_measurable R H Γ i hR a X Z) _ (cell_integral R H Γ i hR a X Z hX hZ) μ (fun x hx hw₀ => ?_)
  rw [← cell_volume I b hb a hC c S X Z w p hw hw' hA hB R H Γ i hR hc hS x hx hw₀]
  exact hV _

end SelmerRank.HigherRecord
