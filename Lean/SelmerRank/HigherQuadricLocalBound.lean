import SelmerRank.HigherQuadricKummer
import SelmerRank.HigherLocalTransportBound
import SelmerRank.HigherPencilLocal

/-! Local division classes bound the count of soluble orbits, and
their torsion gives the size of each stabilizer. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalComparison HigherWeilNormalized HigherLocalModels WeilPairAction
open QuadricWeilCalibration
attribute [local instance] QuadricAdelicAction.action
variable {K : Type} [Field K] [NumberField K] (a : IntegralContent K)
    (S : Finset (FinitePrime K))
local instance quadricLocalChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem quadric_local_bound (v : FinitePrime K) :
    Bound v (four (LocalField v)) invFour
      (saturated v (four (LocalField v)) invFour solubleFour (contentAt a v).toNat) 4
      (quarticLocalInvariantBase v (contentAt a v).toNat) := by
  let C := four (LocalField v)
  let U := saturated v C invFour solubleFour (contentAt a v).toNat
  refine local_bound_of_hom v C invFour U 4 _ (fun _ hz => hz.2) ?_
  intro z hz
  let := quarticLocalShortCurve_elliptic v z hz.2
  let W := quarticLocalShortCurve v z
  refine local_hom_of_transport v C invFour U 4 z (actualTranslationFour W)
    (fun _ _ => rfl) translation_base_injective
    (translation_four_fixed _ (quadricTranslations W)) ?_
  intro x
  exact quadric_kummer_invariants W x.val x.property.1.2.1
    (congrFun x.property.2 0) (congrFun x.property.2 1)

theorem quadric_local_shell (hM : MattuckInput K) (hL : LowFour K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S) :
    LocalShellData quadricDeltaStarInvariantPair 24 a S (fun v => localFour v a)
      (fun v => invFour ∘ castIntegral v 20) sectionJacobian 4 :=
  pencil_local_shell a S hM hL hS hC (quadric_local_bound a)

end SelmerRank.HigherRecord
