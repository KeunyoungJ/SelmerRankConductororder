import SelmerRank.HigherRetainedHTFour
import SelmerRank.HigherActiveOmitted

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open CubicWeilFinite HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))



local instance badFourAction : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K

def BadEstimateFour
    (D : ∀ q : Class K, CoverFour q) (b ε : ℝ) (k : ℕ)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 20 k → ArchPair K → ℝ) : Prop :=
  ∀ (h : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K)
    (F : Class K → Set (QuadricWeilBeta.Arch K)),
    (∃ H : ℝ, 0 < H ∧ ∀ c Z, 0 < Z → ∀ s p, quarticShellSlice (chosenContent c) Z p →
        mixedPair p ∈ tupleBase s.1 → ∀ v i,
          ‖(h c Z s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24)) →
    (∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K)) →
    ∃ a C Z₀ : ℝ, 0 < a ∧ a < 5/6 ∧ 0 ≤ C ∧ 2 ≤ Z₀ ∧
      ∀ (c : ClassGroup (𝓞 K)) (q : Class K) (X Z : ℝ), 0 < X → Z₀ ≤ Z →
        ∀ (x : Retained hC 4 U c (T c) b X Z → Fin 20 → K),
          (∀ i, ∃ t : GroupFour (AlgebraicClosure K), Transporter (actualTranslationFour (shortCurve i.1.val))
            (retainedCocycle 4 hC U c (T c) b X Z i) (x i) t) →
        ∀ t : Data 20 K, (∀ v (u : Fin 20 → LocalField v), beta q v • u = twist t v u) →
        ∀ P : Finset (GlobalTwistedVectors (twist t)),
        let A := fun (g : QuadricWeilBeta.Arch K) (j : LayerFour K) l => windowFour (h c Z) g (pivotFour K)
          (cutDomain (chosenContent c) Z (f c X) (some l)) j
        let B := fun (g : QuadricWeilBeta.Arch K) (j : LayerFour K) => windowFour (h c Z) g (pivotFour K)
          (cutDomain (chosenContent c) Z (f c X) none) j
        ∃ E : QuadricWeilBeta.Arch K → ℝ≥0∞,
          (∀ g ∈ F q ∩ bodyCoreFour D Z ε q,
            ENNReal.ofReal (badCount (n:=19) (e:=24) (R:=GroupFour K) quadricDeltaStarData (T c) k t
              (fun v => localFour v (chosenContent c)) (fun j : LayerFour K => (branchCount j.1.1:ℝ)⁻¹) (A g) (B g)
              (Z^b) x P) ≤ E g) ∧
          (∫⁻ g in F q ∩ bodyCoreFour D Z ε q,E g ∂gauge K) ≤ ENNReal.ofReal (C*Z^a)

end SelmerRank.HigherRecord
