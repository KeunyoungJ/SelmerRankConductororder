import SelmerRank.HigherArchParameter
import SelmerRank.HigherWindowHaar

/-! The test enters the upper estimate only through the joint graph,
the selected test, and the active integral comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart HomogeneousDiscriminant
open QuarticComparison CubicWeilUnfold
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hC : LocalConductorInput K)
    (S : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (w : IntegralContent K → ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)
    (J : ℚ) (r : ℕ) (k : ℕ)

def JointShellTest (f : ClassGroup (𝓞 K) → ℝ → Labels K (n+1) k → ArchPair K → ℝ)
    (L : ℝ → ℝ → ℝ) : Prop :=
  UniformRegion (fun z : (ClassGroup (𝓞 K) × ℝ × ℝ) × Option (Labels K (n+1) k) =>
    cutDomain (chosenContent z.1.1) z.1.2.2 (f z.1.1 z.1.2.1) z.2) ∧
  ∀ (A : Type) [Fintype A] (coeff : A → ℝ), (∀ j, 0 ≤ coeff j) →
    ∀ (m q : ℕ) (G : (((Fin m → ℝ) × (Index (n+1) K → ℝ)) × (Fin q → ℝ)) → Prop)
      (μ : ℝ≥0∞) (c : ClassGroup (𝓞 K)) (X Z : ℝ), 0 < X → 0 < Z →
      ∀ u : A → Labels K (n+1) k → Fin m → ℝ,
      (∀ l, ENNReal.ofReal (∑ j, coeff j * volume.real (region G (u j l))) ≤
        ENNReal.ofReal (μ.toReal * ‖HigherWeilLocalFactor.scalar J r‖ ^ Module.finrank ℚ K) *
          volume (cutDomain (chosenContent c) Z (f c X) (some l))) →
      windowIntegral (S c) coeff k G D (w (chosenContent c)) u ≤
        μ.toReal * ((localFactor K r / scalar K ^ (n-1)).toReal * |L X Z|)

variable (h : ∀ c, LocalShellData I b (chosenContent c) (S c) (w (chosenContent c)) p J r)

include h in
theorem joint_unit (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ k) (hExc : ∀ c, wildPlaces K ⊆ S c) :
    JointShellTest (D:=D) S w J r k
      (fun c X => conductorTest I b (chosenContent c) hC k X) (rawShellVolume hC) := by
  refine ⟨unit_domain (T:=ClassGroup (𝓞 K) × ℝ × ℝ) I b hC k (fun z => chosenContent z.1) (fun z => z.2.1) (fun z => z.2.2),?_⟩
  intro A _ a ha m q G μ c X Z _ hZ u hV
  refine window_unit_bound I b (chosenContent c) (S c) _ p J r (h c) hC X Z k a ha G u μ
    hS hP hc (hExc c) hZ (fun l => ?_)
  rw [←unit_domain_volume I b hC k (chosenContent c) X Z l]
  exact hV l

include h in
theorem joint_cell (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (hc : CubicPoint.cubicCellPrecision R H Γ i hR ≤ k)
    (hS : ∀ c, i.1.1 ⊆ S c) :
    JointShellTest (D:=D) S w J r k
      (fun c X => cellTest I b R H Γ i (chosenContent c) k X) (cellShellVolume R H Γ i) := by
  refine ⟨cell_domain (T:=ClassGroup (𝓞 K) × ℝ × ℝ) I b hC k (fun z => chosenContent z.1) (fun z => z.2.1) (fun z => z.2.2) R H Γ i,?_⟩
  intro A _ a ha m q G μ c X Z hX hZ u hV
  refine window_cell_bound I b (chosenContent c) (S c) _ p J r (h c) hC X Z k a ha G u μ
    R H Γ i hR hc (hS c) hX hZ (fun l => ?_)
  rw [←cell_domain_volume I b hC k R H Γ i (chosenContent c) X Z hZ l]
  exact hV l

end SelmerRank.HigherRecord
