import SelmerRank.HigherPfaffianKummer
import SelmerRank.HigherLocalTransportBound
import SelmerRank.HigherWindowHaar

/-! The geometric orbit and the Kummer injection for the level-five
local mass at a finite place. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalComparison HigherWeilNormalized HigherLocalModels WeilPairAction
open PfaffianWeilSection
attribute [local instance] PfaffianAdelicAction.action
variable {K : Type} [Field K] [NumberField K] (a : IntegralContent K)
    (S : Finset (FinitePrime K))
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
local instance pfaffianLocalChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hB in
theorem pfaffian_local (v : FinitePrime K) (x : Fin 50 → LocalField v)
    (hx : x ∈ saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat) :
    ∃ (g : PfaffianWeilGroup.GroupFive (AlgebraicClosure (LocalField v)))
      (z : Fin 2 → AlgebraicClosure (LocalField v)),
      (five _).act g (sectionFive z) = algebraMap (LocalField v) _ ∘ x := by
  apply pfaffian_geometric hB
  rw [show _ ∘ x = (fun i => algebraMap (LocalField v) (AlgebraicClosure (LocalField v)) (x i)) from rfl,
    ←pfaffianDiscriminant_map]
  exact (map_ne_zero _).mpr (discr_five hD N₀ x hx.1.2)

include hInv hB in
theorem pfaffian_local_bound (v : FinitePrime K) :
    Bound v (five (LocalField v)) (invFive hD N₀)
      (saturated v (five (LocalField v)) (invFive hD N₀) solubleFive (contentAt a v).toNat) 5
      (quarticLocalInvariantBase v (contentAt a v).toNat) := by
  let C := five (LocalField v)
  let U := saturated v C (invFive hD N₀) solubleFive (contentAt a v).toNat
  refine local_bound_of_hom v C (invFive hD N₀) U 5 _ (fun _ hz => hz.2) ?_
  intro z hz
  let := quarticLocalShortCurve_elliptic v z hz.2
  let W := quarticLocalShortCurve v z
  refine local_hom_of_transport v C (invFive hD N₀) U 5 z (actualTranslationFive W)
    (fun _ _ => rfl) translation_base_injective
    (translation_five_fixed _ (pfaffianTranslations W)) ?_
  intro x
  exact pfaffian_kummer_invariants W hInv hD N₀ hB x.val x.property.1.2.1
    (congrFun x.property.2 0) (congrFun x.property.2 1)

include hInv hB in
theorem pfaffian_local_shell (hM : MattuckInput K) (hL : LowFive K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S) :
    LocalShellData (pfaffianActualInvariantPair hD N₀) 6 a S (fun v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) sectionJacobian 5 :=
  local_shell_five a S hInv hD N₀ hM hL hS hC
    (pfaffian_local a hD N₀ hB) (pfaffian_local_bound a hInv hD N₀ hB)

end SelmerRank.HigherRecord
