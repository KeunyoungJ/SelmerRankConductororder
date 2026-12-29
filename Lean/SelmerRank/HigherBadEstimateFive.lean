import SelmerRank.HigherRetainedHTFive
import SelmerRank.HigherActiveOmitted

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open CubicWeilFinite HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticArchChart.completionCharZero QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 5000] archActionFive
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))



local instance badFiveAction : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K

def BadEstimateFive (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (D : ∀ q : Class K, CoverFive q) (b ε : ℝ) (k : ℕ)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ) : Prop :=
  ∀ (h : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K)
    (F : Class K → Set (PfaffianWeilBeta.Arch K)),
    (∃ H : ℝ, 0 < H ∧ ∀ c Z, 0 < Z → ∀ p, quarticShellSlice (chosenContent c) Z p →
        ∀ v i, ‖(h c Z • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60)) →
    (∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) →
    ∃ a C Z₀ : ℝ, 0 < a ∧ a < 5/6 ∧ 0 ≤ C ∧ 2 ≤ Z₀ ∧
      ∀ (c : ClassGroup (𝓞 K)) (q : Class K) (X Z : ℝ), 0 < X → Z₀ ≤ Z →
        ∀ (x : Retained hC 5 U c (T c) b X Z → Fin 50 → K),
          (∀ i, ∃ t : GroupFive (AlgebraicClosure K), Transporter (actualTranslationFive (shortCurve i.1.val))
            (retainedCocycle 5 hC U c (T c) b X Z i) (x i) t) →
        ∀ t : Data 50 K, (∀ v (u : Fin 50 → LocalField v), beta q v • u = twist t v u) →
        ∀ P : Finset (GlobalTwistedVectors (twist t)),
        let A := fun (g : PfaffianWeilBeta.Arch K) (j : LayerFive K) l => windowFive (h c Z) g (pivotFive K)
          (cutDomain (chosenContent c) Z (f c X) (some l)) j
        let B := fun (g : PfaffianWeilBeta.Arch K) (j : LayerFive K) => windowFive (h c Z) g (pivotFive K)
          (cutDomain (chosenContent c) Z (f c X) none) j
        ∃ E : PfaffianWeilBeta.Arch K → ℝ≥0∞,
          (∀ g ∈ F q ∩ bodyCoreFive D Z ε q,
            ENNReal.ofReal (badCount (n:=49) (e:=60) (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) (T c) k t
              (fun v => localFive v hD N₀ (chosenContent c)) (fun _ : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹) (A g) (B g)
              (Z^b) x P) ≤ E g) ∧
          (∫⁻ g in F q ∩ bodyCoreFive D Z ε q,E g ∂gauge K) ≤ ENNReal.ofReal (C*Z^a)

end SelmerRank.HigherRecord
