import SelmerRank.HigherShellTests
import SelmerRank.HigherBetaUpper

/-! The active upper term in the beta estimate follows from an
archimedean window-volume inequality on the two tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant QuarticPoint QuarticComparison CubicWeilUnfold
open HigherLocalComparison HigherWeilNormalized HigherLocalModels WeilPairAction HigherWeilLattice
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ)
    (a : IntegralContent K) (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)
    (J : ℚ) (r : ℕ)

structure LocalShellData : Prop where
  hb : b ≠ 0
  hw : ∀ v x, D.eval x ≠ 0 → localNatOrder v (D.eval x) ≤ 1 → v ∉ S → w v x = 1
  hc : ∀ v x, w v x ≠ 0 → content I v (localNatOrder v b + (contentAt a v).toNat) x
  hA : ∀ v x, p v x 0 = I.evalA (castIntegral v _ x) / (b:LocalField v)^4
  hB : ∀ v x, p v x 1 = I.evalB (castIntegral v _ x) / (b:LocalField v)^6
  hW : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1
  hm : ∀ v, Measurable (fun x => ENNReal.ofReal (w v x))
  hp : ∀ v, Measurable (p v)
  hJ : J ≠ 0
  hr : r ≠ 0
  hn : 0 < n
  he : 0 < e
  h : Measure.map (pairMap p) ((vectorLaw K (n+1)).withDensity
      (infiniteProductDensity (fun v x => ENNReal.ofReal (w v x)))) ≤
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase a)


variable (h : LocalShellData I b a S w p J r)
    (hC : LocalConductorInput K) (X Z : ℝ) (c : ℕ)
    {A : Type} [Fintype A] (coeff : A → ℝ) (ha : ∀ j, 0 ≤ coeff j)
    {P V : Type}
    (G : (P × (Index (n+1) K → ℝ)) × V → Prop)
    (u : A → Labels K (n+1) c → P) (μ : ℝ≥0∞)

include h in
theorem local_density_ae :
    infiniteProductDensity (fun v x => ENNReal.ofReal (w v x)) =ᵐ[vectorLaw K (n+1)]
      fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)) :=
  active_density D S w h.hn h.he h.hW (fun v hv x hx ho => h.hw v x hx ho hv)

include h ha in
theorem window_unit_bound
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c) (hExc : wildPlaces K ⊆ S)
    (hZ : 0 < Z)
    (hV : ∀ l, ENNReal.ofReal (∑ j, coeff j * volume.real (region G (u j l))) ≤
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
        unitVolume I b a hC c X Z l) :
    windowIntegral S coeff c G D w u ≤
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * |rawShellVolume hC X Z|) := by
  have he := local_density_ae I b a S w p J r h
  let := finitePrime_countable (K:=K)
  have hm := (infiniteProductDensity_measurable _ h.hm).aemeasurable.congr he
  exact active_unit_bound I b h.hb a hC c S X Z w p h.hw h.hc h.hA h.hB h.hW hm h.hp
    J r h.hJ h.hr (normalized_upper D S w a p h.hp he _ h.h) h.hn h.he (fun l => ∑ j, coeff j * volume.real (region G (u j l)))
    (fun _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha j) measureReal_nonneg)
    μ hS hP hc hExc hZ hV

include h ha in
theorem window_cell_bound
    (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R)
    (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ c) (hS : i.1.1 ⊆ S)
    (hX : 0 < X) (hZ : 0 < Z)
    (hV : ∀ l, ENNReal.ofReal (∑ j, coeff j * volume.real (region G (u j l))) ≤
      ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
        cellVolume I b a hC c X Z R H Γ i l) :
    windowIntegral S coeff c G D w u ≤
      μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * |cellShellVolume R H Γ i X Z|) := by
  have he := local_density_ae I b a S w p J r h
  let := finitePrime_countable (K:=K)
  have hm := (infiniteProductDensity_measurable _ h.hm).aemeasurable.congr he
  exact active_cell_bound I b h.hb a hC c S X Z w p h.hw h.hc h.hA h.hB R H Γ i h.hW hm h.hp
    J r h.hJ h.hr (normalized_upper D S w a p h.hp he _ h.h) h.hn h.he (fun l => ∑ j, coeff j * volume.real (region G (u j l)))
    (fun _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha j) measureReal_nonneg)
    μ hR hc hS hX hZ hV

section Four
open QuadricWeilCalibration
local instance shellChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem local_shell_four (hM : MattuckInput K) (hL : LowFour K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S)
    (hg : ∀ (v : FinitePrime K), ∀ x ∈ saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat,
      ∃ (g : QuadricWeilGroup.GroupFour (AlgebraicClosure (LocalField v)))
        (z : Fin 2 → AlgebraicClosure (LocalField v)),
        (four _).act g (sectionFour z) = algebraMap (LocalField v) _ ∘ x)
    (hc : ∀ v, Bound v (four (LocalField v)) invFour
      (saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat) 4
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    LocalShellData quadricDeltaStarInvariantPair 24 a S (fun v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) sectionJacobian 4 := by
  refine ⟨by decide,fun v x hx ho hv => good_four v hL a S hS hC hv x hx ho,
    fun v x h => ?_,fun v x => ?_,fun v x => ?_,fun _ _ => placeWeight_range _ _ _ _ _ _,
    measurable_four a,fun v => ?_,sectionJacobian_ne,by decide,by decide,by decide,product_four a hM hg hc⟩
  · rw [localFour,placeWeight] at h
    split at h
    · rename_i hs
      exact hs.2.1
    · exact (h rfl).elim
  · norm_num [invFour]
  · norm_num [invFour]
  · exact (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair 331776 191102976).measurable.comp
      (cast_open v 20).continuous.measurable

end Four
section Five
open PfaffianWeilSection
local instance shellCharFive (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem local_shell_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hM : MattuckInput K) (hL : LowFive K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S)
    (hg : ∀ (v : FinitePrime K), ∀ x ∈ saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat,
      ∃ (g : PfaffianWeilGroup.GroupFive (AlgebraicClosure (LocalField v)))
        (z : Fin 2 → AlgebraicClosure (LocalField v)),
        (five _).act g (sectionFive z) = algebraMap (LocalField v) _ ∘ x)
    (hc : ∀ v, Bound v (five (LocalField v)) (invFive hD N₀)
      (saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat) 5
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    LocalShellData (pfaffianActualInvariantPair hD N₀) 6 a S (fun v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) sectionJacobian 5 := by
  refine ⟨by decide,fun v x hx ho hv => good_five v hInv hD N₀ hL a S hS hC hv x hx ho,
    fun v x h => ?_,fun v x => ?_,fun v x => ?_,fun _ _ => placeWeight_range _ _ _ _ _ _,
    measurable_five a hInv hD N₀,fun v => ?_,sectionJacobian_ne,by decide,by decide,by decide,product_five a hInv hD N₀ hM hg hc⟩
  · rw [localFive,placeWeight] at h
    split at h
    · rename_i hs
      exact hs.2.1
    · exact (h rfl).elim
  · norm_num [invFive]
  · norm_num [invFive]
  · exact (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀) 1296 46656).measurable.comp
      (cast_open v 50).continuous.measurable

end Five
end SelmerRank.HigherRecord
