import SelmerRank.HigherPencilDiagonal
import SelmerRank.HigherWindowHaar

/-! Regularity of the invariant pair is enough for the geometric
orbit used in the local pushforward for level four. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalComparison HigherWeilNormalized HigherLocalModels WeilPairAction
open QuadricWeilCalibration
variable {K : Type} [Field K] [NumberField K] (a : IntegralContent K)
    (S : Finset (FinitePrime K))
local instance pencilLocalChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem pencil_local (v : FinitePrime K)
    (x : Fin 20 → LocalField v)
    (hx : x ∈ saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat) :
    ∃ (g : QuadricWeilGroup.GroupFour (AlgebraicClosure (LocalField v)))
      (z : Fin 2 → AlgebraicClosure (LocalField v)),
      (four _).act g (sectionFour z) = algebraMap (LocalField v) _ ∘ x :=
  pencil_geometric_over _ _ (discr_four x hx.1.2)

theorem pencil_local_shell (hM : MattuckInput K) (hL : LowFour K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S)
    (hc : ∀ v, Bound v (four (LocalField v)) invFour
      (saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat) 4
      (quarticLocalInvariantBase v (contentAt a v).toNat)) :
    LocalShellData quadricDeltaStarInvariantPair 24 a S (fun v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) sectionJacobian 4 :=
  local_shell_four a S hM hL hS hC (pencil_local a) hc

end SelmerRank.HigherRecord
