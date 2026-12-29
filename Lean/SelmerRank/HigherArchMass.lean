import SelmerRank.HigherArchFixed
import SelmerRank.HigherArchTransfer
import SelmerRank.QuadricAdelicMass
import SelmerRank.PfaffianAdelicSection

/-! Actual beta weight and the archimedean multiplicity of a single
rational orbit. The local mass cancels the sum of integral stabilizers. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
noncomputable section
open NumberField Set MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
open WeilPairAdmissible
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K]

section Four
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

theorem massFour (hW : WeilPGL2Input K) [Fintype (Class K)]
    (F : Class K → Set (QuadricWeilBeta.Arch K)) (hF : ∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K))
    (W : Set (QuadricWeilBeta.Arch K)) (hW' : MeasurableSet W)
    (r : Vectors K 20) [Finite (stabilizer (QuadricWeilBeta.Arch K) r)]
    (x : Fin 20 → K) (u : QuadricWeilBeta.Arch K) (hu : u • r = embed x)
    (hd : quadricDiscriminant x ≠ 0)
    (hl : ∀ v : FinitePrime K, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model x v)) :
    ENNReal.ofReal (localWeight x) * (∑ q, ∫⁻ g in F q,
      ∑' y : IntegralOrbitPoint (G:=GroupFour K) x (integralFour q),
        weightOf r (embed y.val) g W ∂gauge K) =
      gauge K W⁻¹ * (Nat.card (stabilizer (GroupFour K) x):ℝ≥0∞)⁻¹ := by
  let := gauge_haar hW
  let : Finite (stabilizer (GroupFour K) x) := (stabilizer_bound x hd).1
  obtain ⟨hf,hm⟩ := orbitMass_eq x hd hl
  let : Finite (Orbits x) := hf
  let : ∀ q : Class K, Countable ((betaSubgroup (phi K) (quotientU K) (beta q)).map
      (WeilBeta.arch (δGroup K))) := fun (q : Class K) =>
    show Countable (gammaFour q) from by
      let := gamma_discrete (K:=K) (beta q)
      exact countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  have hw : 0 ≤ localWeight x := finprod_nonneg (fun _ => by positivity)
  have h := class_integral (WeilBeta.arch (δGroup K)) (arch_injective (K:=K)) embed embed_injective
    embed_smulFour (gauge K) r x u hu W hW' (phi K) (quotientU K) beta model integral F hF
    (fun q g y => (integralFour_smul q g y).mpr) (ENNReal.ofReal (localWeight x))
  rw [h]
  congr 1
  exact mass_cast x (phi K) (quotientU K) beta model integral (localWeight x) hw hm

end Four

section Five
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

theorem massFive (hW : WeilPGL2Input K) [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (F : Class K → Set (PfaffianWeilBeta.Arch K)) (hF : ∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K))
    (W : Set (PfaffianWeilBeta.Arch K)) (hW' : MeasurableSet W)
    (r : Vectors K 50) [Finite (stabilizer (PfaffianWeilBeta.Arch K) r)]
    (x : Fin 50 → K) (u : PfaffianWeilBeta.Arch K) (hu : u • r = embed x)
    (hd : pfaffianDiscriminant x ≠ 0)
    (hl : ∀ v : FinitePrime K, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model x v))
    [Finite (stabilizer (GroupFive K) x)] :
    ENNReal.ofReal (localWeight x) * (∑ q, ∫⁻ g in F q,
      ∑' y : IntegralOrbitPoint (G:=GroupFive K) x (integralFive q),
        weightOf r (embed y.val) g W ∂gauge K) =
      gauge K W⁻¹ * (Nat.card (stabilizer (GroupFive K) x):ℝ≥0∞)⁻¹ := by
  let := gauge_haar hW
  obtain ⟨hf,hm⟩ := orbitMass_eq hInv x hd hl
  let : Finite (Orbits x) := hf
  let : ∀ q : Class K, Countable ((betaSubgroup (phi K) (quotientU K) (beta q)).map
      (WeilBeta.arch (δGroup K))) := fun (q : Class K) =>
    show Countable (gammaFive q) from by
      let := gamma_discrete (K:=K) (beta q)
      exact countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  have hw : 0 ≤ localWeight x := finprod_nonneg (fun _ => by positivity)
  have h := class_integral (WeilBeta.arch (δGroup K)) (arch_injective (K:=K)) embed embed_injective
    embed_smulFive (gauge K) r x u hu W hW' (phi K) (quotientU K) beta model integral F hF
    (fun q g y => (integralFive_smul q g y).mpr) (ENNReal.ofReal (localWeight x))
  rw [h]
  congr 1
  exact mass_cast x (phi K) (quotientU K) beta model integral (localWeight x) hw hm

end Five

end SelmerRank.HigherSiegel
