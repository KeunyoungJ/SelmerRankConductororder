import SelmerRank.HigherShellEquality
import SelmerRank.HigherWindowWeighted

/-! Exact transfer of finite Haar integrals on the prescribed content
and the active joint labels of the two shell tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherLocalComparison QuarticPoint QuarticArchChart
open CubicWeilUnfold QuarticComparison
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (a : IntegralContent K)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)

theorem active_shell_equality
    (hw : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (hw' : AEMeasurable (fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)))
      (vectorLaw K (n+1)))
    (hp : ∀ v, Measurable (p v))
    (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (h : Measure.map (normalized a p) (activeMeasure D S w) =
      (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) *
        ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) • primitiveMeasure K)
    (hn : 0 < n) (he : 0 < e)
    (c : ℕ) (F : Labels K (n+1) c → ℝ) (hF : ∀ l, 0 ≤ F l)
    (hi : Integrable (fun x => localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x))) (vectorLaw K (n+1)))
    (G : QuarticFinitePairSpace K → ℝ≥0∞) (hG : Measurable G)
    (L : ℝ) (hL : (∫⁻ z, G z ∂primitiveMeasure K).toReal =
      (excessNorm a)^10 * baseCovolume K * L)
    (μ : ℝ≥0∞)
    (hFG : ∀ x, RegularVector D x → localProduct S w x (D.activePrimes S x) ≠ 0 →
      ENNReal.ofReal (F (labels D c x (S ∪ D.activePrimes S x))) =
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) * G (normalized a p x)) :
    (∫ x, localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x)) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) =
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * L) := by
  let R := μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K
  have hR : 0 ≤ R := by unfold R; positivity
  have h₁ := active_equality D S w a p hw hw' hp _ h
    (fun x => F (labels D c x (S ∪ D.activePrimes S x))) (fun _ => hF _) hi
    (fun z => ENNReal.ofReal R * G z) (measurable_const.mul hG) ((D.record_ae hn he).mono hFG)
  rw [lintegral_const_mul _ hG] at h₁
  have hC₀ := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  have hA₀ : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
  have hL₀ := representationGoodFactor_product (K:=K) r
  have hP := HigherWeilLocalFactor.product K hJ hr
  have hQ : 0 < ∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v :=
    pos_of_mul_pos_right (hP.trans_gt hL₀.2) (by positivity)
  have h₂ := congrArg ENNReal.toReal h₁
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => mul_nonneg (product_range S w hw x _).1 (hF _))),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hQ.le,ENNReal.toReal_ofReal hR,ENNReal.toReal_ofReal (by positivity),hL] at h₂
  rw [h₂]
  rw [localFactor,scalar,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal hL₀.2.le,
    ENNReal.toReal_ofReal (show 0 ≤ covol K from hC₀.le),←hP]
  change (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) * ((excessNorm a)^10)⁻¹ *
    (R * ((excessNorm a)^10 * baseCovolume K * L)) / _ = _
  unfold R baseCovolume covol
  rw [show n + 1 = n - 1 + 2 by omega, pow_add]
  field_simp


section Volumes
variable (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (X Z : ℝ)

variable (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ) (hR : LocalRootStability R)

include hR in
theorem cell_integral_real (hX : 0 < X) (hZ : 0 < Z) :
    (∫⁻ z, cellIntegrand R H Γ i a X Z z ∂primitiveMeasure K).toReal =
      (excessNorm a)^10 * baseCovolume K * cellShellVolume R H Γ i X Z := by
  let : IsProbabilityMeasure (rawPairHaarLaw K) := by unfold rawPairHaarLaw; infer_instance
  unfold cellIntegrand
  rw [lintegral_indicator (quarticCompletedCellEvent_measurable R H Γ i hR),
    lintegral_const,Measure.restrict_apply_univ,cell_mass R H Γ i hR]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal measureReal_nonneg]
  change volume.real (shellBase (quarticCellCutGraph H Γ i) a Z
    ((excessNorm a)^12*(X*recordQuotientNorm i.1))) * (rawPairHaarLaw K).real (cellFiniteEvent R H Γ i) = _
  rw [quarticCellArchShell_volume H Γ i a X Z hX hZ,cellShellVolume,
    cellPairVolume_product_measure R H hR Γ i X (2*Z) hX (by positivity),
    cellPairVolume_product_measure R H hR Γ i X Z hX hZ]
  simp only [Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
  have h := baseCovolume_pos (K:=K)
  field_simp


end Volumes


section Tests
variable {I : IntegralInvariantDiscriminant D} (b : ℕ) (hb : b ≠ 0)
    (hC : LocalConductorInput K) (c : ℕ) (X Z : ℝ)
    (hw : ∀ v x, D.eval x ≠ 0 → localNatOrder v (D.eval x) ≤ 1 → v ∉ S → w v x = 1)
    (hw' : ∀ v x, w v x ≠ 0 → content I v (localNatOrder v b + (contentAt a v).toNat) x)
    (hA : ∀ v x, p v x 0 = I.evalA (HigherLocalComparison.castIntegral v _ x) / (b:LocalField v)^4)
    (hB : ∀ v x, p v x 1 = I.evalB (HigherLocalComparison.castIntegral v _ x) / (b:LocalField v)^6)
    (hW : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (hm : AEMeasurable (fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)))
      (vectorLaw K (n+1)))
    (hp : ∀ v, Measurable (p v))
    (J : ℚ) (r : ℕ) (hJ : J ≠ 0) (hr : r ≠ 0)
    (h : Measure.map (normalized a p) (activeMeasure D S w) =
      (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) *
        ENNReal.ofReal (((a.val.absNorm:ℝ)^10)⁻¹)) • primitiveMeasure K)
    (hn : 0 < n) (he : 0 < e)
    (F : Labels K (n+1) c → ℝ) (hF : ∀ l, 0 ≤ F l)
    (hi : Integrable (fun x => localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x))) (vectorLaw K (n+1))) (μ : ℝ≥0∞)

include hb hw hw' hA hB hW hm hp hJ hr h hn he hF hi in
theorem active_unit_equality
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (hZ : 0 < Z)
    (hV : ∀ l, ENNReal.ofReal (F l) =
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
        unitVolume I b a hC c X Z l) :
    (∫ x, localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x)) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) =
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * rawShellVolume hC X Z) := by
  refine active_shell_equality D S w a p hW hm hp J r hJ hr h hn he c F hF hi _
    (shell_measurable a hC hS X Z) _ (shell_integral_real a hC hS X Z hZ) μ (fun x hx hw₀ => ?_)
  rw [← unit_volume I b hb a hC c S X Z w p hw hw' hA hB hS hP hc hExc hZ x hx hw₀]
  exact hV _




variable (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

include hb hw hw' hA hB hW hm hp hJ hr h hn he hF hi in
theorem active_cell_equality
    (hR : LocalRootStability R) (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c)
    (hS : i.1.1 ⊆ S) (hX : 0 < X) (hZ : 0 < Z)
    (hV : ∀ l, ENNReal.ofReal (F l) =
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
        cellVolume I b a hC c X Z R H Γ i l) :
    (∫ x, localProduct S w x (D.activePrimes S x) *
      F (labels D c x (S ∪ D.activePrimes S x)) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) =
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * cellShellVolume R H Γ i X Z) := by
  refine active_shell_equality D S w a p hW hm hp J r hJ hr h hn he c F hF hi _
    (cell_measurable R H Γ i hR a X Z) _ (cell_integral_real a hC X Z R H Γ i hR hX hZ) μ (fun x hx hw₀ => ?_)
  rw [← cell_volume I b hb a hC c S X Z w p hw hw' hA hB R H Γ i hR hc hS x hx hw₀]
  exact hV _

end Tests


section Windows
open HigherWeilLattice CubicWeilFinite
variable {J : Type} [Fintype J] (c : ℕ) (t : Data (n+1) K)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ))

include t in
theorem window_integrable (hn : 0 < n) (he : 0 < e) (hc : 0 < c)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (hA : ∀ j l, A j l ⊆ B j) (hB : ∀ j, volume (B j) ≠ ⊤) (a : J → ℝ) :
    Integrable (fun x => localProduct S w x (D.activePrimes S x) *
      (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x))))) (vectorLaw K (n+1)) := by
  let f := fun j x => labelWeight S w (fun y T =>
    volumeRatio c (A j) (B j) (labels D c y (S ∪ T))) x (D.activePrimes S x)
  let g := fun j x => (a j * volume.real (B j)) * f j x
  have hi (j) : Integrable (g j) (vectorLaw K (n+1)) :=
    (active_integrable D S c t hn he hc w hw hp (volumeRatio c (A j) (B j)) (fun l =>
      ⟨(ratio_range c _ _ (hB j) (hA j) l).1,(ratio_range c _ _ (hB j) (hA j) l).2.1⟩)).const_mul _
  have h : (fun x => localProduct S w x (D.activePrimes S x) *
      (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x))))) =
      fun x => ∑ j, g j x := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g,f,labelWeight]
    rw [← (ratio_range c _ _ (hB j) (hA j) (labels D c x (S ∪ D.activePrimes S x))).2.2]
    ring
  rw [h]
  exact integrable_finsetSum _ (fun j _ => hi j)

end Windows

end SelmerRank.HigherRecord
