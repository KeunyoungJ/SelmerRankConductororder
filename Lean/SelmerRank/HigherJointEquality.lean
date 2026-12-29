import SelmerRank.HigherArchShellTest
import SelmerRank.HigherSignedWindow
import SelmerRank.HigherLocalEquality
import SelmerRank.HigherQuadricLocalBound

/-! Joint shell tests with exact finite-place transfer and a common integrable envelope. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HomogeneousDiscriminant
open QuarticComparison CubicWeilUnfold CubicWeilFinite HigherLocalComparison
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hC : LocalConductorInput K)
    (S : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (w : IntegralContent K → ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)
    (J : ℚ) (r : ℕ) (k : ℕ)

def JointShellEquality (f : ClassGroup (𝓞 K) → ℝ → Labels K (n+1) k → ArchPair K → ℝ)
    (L : ℝ → ℝ → ℝ) : Prop :=
  JointShellTest (D:=D) S w J r k f L ∧
  ∀ (A : Type) [Fintype A] (coeff : A → ℝ), (∀ j, 0 ≤ coeff j) →
    ∀ (m q : ℕ) (G : (((Fin m → ℝ) × (Index (n+1) K → ℝ)) × (Fin q → ℝ)) → Prop)
      (μ : ℝ≥0∞) (c : ClassGroup (𝓞 K)) (X Z : ℝ), 0 < X → 0 < Z →
      ∀ u : A → Labels K (n+1) k → Fin m → ℝ,
      ∀ (_t : Data (n+1) K) (B : A → Set (Index (n+1) K → ℝ)),
      (∀ j l, region G (u j l) ⊆ B j) → (∀ j, volume (B j) ≠ ⊤) →
      (∀ l, ENNReal.ofReal (∑ j, coeff j * volume.real (region G (u j l))) =
        ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
          volume (cutDomain (chosenContent c) Z (f c X) (some l))) →
      windowIntegral (S c) coeff k G D (w (chosenContent c)) u =
        μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * L X Z)

variable (h : ∀ c, LocalShellData I b (chosenContent c) (S c) (w (chosenContent c)) p J r)

variable (hk : 0 < k)
    (hprod : ∀ c, Measure.map (pairMap p) ((vectorLaw K (n+1)).withDensity
      (infiniteProductDensity (fun v x => ENNReal.ofReal (w (chosenContent c) v x)))) =
        ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v) •
          (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase (chosenContent c)))
    (hp : ∀ c (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S c ∪ idealPrimeSupport (D.selectedIdeal (S c) x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder (S c) (D.selectedIdeal (S c) x T) k v) →
      w (chosenContent c) v (x v) = w (chosenContent c) v (y v))


include h hprod hp hk in
theorem joint_equality_unit (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ k) (hExc : ∀ c, wildPlaces K ⊆ S c) :
    JointShellEquality (D:=D) S w J r k
      (fun c X => conductorTest I b (chosenContent c) hC k X) (rawShellVolume hC) := by
  refine ⟨joint_unit I b hC S w p J r k h hS hP hc hExc,?_⟩
  intro A _ a ha m q G μ c X Z _ hZ u t B hA hB hV
  let d := h c
  have he := local_density_ae I b (chosenContent c) (S c) _ p J r d
  let := finitePrime_countable (K:=K)
  have hm := (infiniteProductDensity_measurable _ d.hm).aemeasurable.congr he
  have hi := window_integrable D (S c) _ k t (fun j l => region G (u j l)) B
    d.hn d.he hk d.hW (hp c) hA hB a
  have hn := normalized_equality D (S c) (w (chosenContent c)) (chosenContent c) p d.hp he
    (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v)) (hprod c)
  refine active_unit_equality D (S c) (w (chosenContent c)) (chosenContent c) p (I:=I) b d.hb hC k X Z d.hw d.hc d.hA d.hB
    d.hW hm d.hp J r d.hJ d.hr hn d.hn d.he (fun l => ∑ j, a j * volume.real (region G (u j l)))
    (fun _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha j) measureReal_nonneg)
    hi μ hS hP hc (hExc c) hZ (fun l => ?_)
  rw [←unit_domain_volume I b hC k (chosenContent c) X Z l]
  exact hV l

include h hprod hp hk in
theorem joint_equality_cell (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ k)
    (hS : ∀ c, i.1.1 ⊆ S c) :
    JointShellEquality (D:=D) S w J r k
      (fun c X => cellTest I b R H Γ i (chosenContent c) k X) (cellShellVolume R H Γ i) := by
  refine ⟨joint_cell I b hC S w p J r k h R H Γ i hR hc hS,?_⟩
  intro A _ a ha m q G μ c X Z hX hZ u t B hA hB hV
  let d := h c
  have he := local_density_ae I b (chosenContent c) (S c) _ p J r d
  let := finitePrime_countable (K:=K)
  have hm := (infiniteProductDensity_measurable _ d.hm).aemeasurable.congr he
  have hi := window_integrable D (S c) _ k t (fun j l => region G (u j l)) B
    d.hn d.he hk d.hW (hp c) hA hB a
  have hn := normalized_equality D (S c) (w (chosenContent c)) (chosenContent c) p d.hp he
    (ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite J r v)) (hprod c)
  refine active_cell_equality D (S c) (w (chosenContent c)) (chosenContent c) p (I:=I) b d.hb hC k X Z d.hw d.hc d.hA d.hB
    d.hW hm d.hp J r d.hJ d.hr hn d.hn d.he (fun l => ∑ j, a j * volume.real (region G (u j l)))
    (fun _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha j) measureReal_nonneg)
    hi μ R H Γ i hR hc (hS c) hX hZ (fun l => ?_)
  rw [←cell_domain_volume I b hC k R H Γ i (chosenContent c) X Z hZ l]
  exact hV l


section Marked
open HigherWeilNormalized HigherLocalModels
variable {T : ClassGroup (𝓞 K) → Finset (FinitePrime K)}
    (hM : MattuckInput K)
    (hExc : ∀ c, wildPlaces K ⊆ T c)
    (hC₀ : ∀ c, contentSupport (chosenContent c) ⊆ T c)

include hM hExc hC₀ in
theorem marked_shell_four (hL : LowFour K) :
    ∀ c, LocalShellData quadricDeltaStarInvariantPair 24 (chosenContent c) (T c)
      (fun v => localFour v (chosenContent c))
      (fun v => invFour ∘ castIntegral v 20) QuadricWeilCalibration.sectionJacobian 4 ∧
    Measure.map (pairMap (fun v => invFour ∘ castIntegral v 20))
        ((vectorLaw K 20).withDensity (infiniteProductDensity
          (fun v x => ENNReal.ofReal (localFour v (chosenContent c) x)))) =
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite
        QuadricWeilCalibration.sectionJacobian 4 v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase (chosenContent c)) :=
  fun c => ⟨quadric_local_shell _ _ hM hL (hExc c) (hC₀ c), marked_four_product _ hM⟩

include hM hExc hC₀ in
theorem marked_shell_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hB : BhargavaHoPfaffianOrbit) (hL : LowFive K) :
    ∀ c, LocalShellData (pfaffianActualInvariantPair hD N₀) 6 (chosenContent c) (T c)
      (fun v => localFive v hD N₀ (chosenContent c))
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 ∧
    Measure.map (pairMap (fun v => (invFive hD N₀) ∘ castIntegral v 50))
        ((vectorLaw K 50).withDensity (infiniteProductDensity
          (fun v x => ENNReal.ofReal (localFive v hD N₀ (chosenContent c) x)))) =
      ENNReal.ofReal (∏' v : FinitePrime K, HigherWeilLocalFactor.finite
        PfaffianWeilSection.sectionJacobian 5 v) •
        (quarticCompletedPairLaw K).restrict (quarticFiniteContentBase (chosenContent c)) :=
  fun c => ⟨pfaffian_local_shell _ _ hInv hD N₀ hB hM hL (hExc c) (hC₀ c),
    marked_five_product _ hInv hD N₀ hB hM⟩

end Marked

end SelmerRank.HigherRecord
