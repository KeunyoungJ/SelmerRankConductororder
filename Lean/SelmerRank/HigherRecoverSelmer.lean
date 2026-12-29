import SelmerRank.HigherInverseTransport
import SelmerRank.HigherRecordLower

/-! Local solubility at every completion recovers a Selmer class.
An exact class over a kept pair already occurs among the chosen models. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K] (p : Pair K)

local instance recoverFinite (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

local instance recoverInfinite (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action

theorem recover_selmer_four (y : Fin 20 → K) (hy : invFour y 0 = p.val.1 ∧ invFour y 1 = p.val.2)
    (hs : ∀ v, solubleFour (model y v)) (ha : ∀ v, solubleFour (embed y v)) :
    ∃ a : SelmerClasses (shortCurve p) 4, ∃ r : TorsionCocycle (shortCurve p) 4,
      cocycleClass r = a.val ∧ ∃ t : GroupFour (AlgebraicClosure K),
        Transporter (actualTranslationFour (shortCurve p)) r y t := by
  obtain ⟨r,t,ht⟩ := quadric_inverse_invariants (shortCurve p) y hy.1 hy.2
  let a : SelmerClasses (shortCurve p) 4 := ⟨cocycleClass r,fun v =>
    quadric_inverse_local _ (finitePlaceEmbedding v) r y t ht (hs v),fun v =>
    quadric_inverse_local _ (infinitePlaceEmbedding v) r y t ht (ha v)⟩
  exact ⟨a,r,rfl,t,ht⟩

end Four

section Five
open PfaffianWeilGroup PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action

theorem recover_selmer_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (y : Fin 50 → K) (hy : invFive hD N₀ y 0 = p.val.1 ∧ invFive hD N₀ y 1 = p.val.2)
    (hs : ∀ v, solubleFive (model y v)) (ha : ∀ v, solubleFive (embed y v)) :
    ∃ a : SelmerClasses (shortCurve p) 5, ∃ r : TorsionCocycle (shortCurve p) 5,
      cocycleClass r = a.val ∧ ∃ t : GroupFive (AlgebraicClosure K),
        Transporter (actualTranslationFive (shortCurve p)) r y t := by
  obtain ⟨r,t,ht⟩ := pfaffian_inverse_invariants (shortCurve p) hInv hD N₀ hB y hy.1 hy.2
  let a : SelmerClasses (shortCurve p) 5 := ⟨cocycleClass r,fun v =>
    pfaffian_inverse_local _ (finitePlaceEmbedding v) r y t ht (hs v),fun v =>
    pfaffian_inverse_local _ (infinitePlaceEmbedding v) r y t ht (ha v)⟩
  exact ⟨a,r,rfl,t,ht⟩

end Five

end SelmerRank.HigherRecord
