import SelmerRank.HigherShaComparison

/-! Comparison with a localization kernel built from a global coefficient
module and the modules over each completion. The global comparison must
be bijective. The local comparisons need only be homomorphisms. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

structure PointComparison (W : WeierstrassCurve K) where
  base : PointCoefficient K W
  bijective : Function.Bijective base.points
  fin : ∀ v : FinitePrime K, PointCoefficient (v.adicCompletion K) (W⁄(v.adicCompletion K))
  arch : ∀ v : InfinitePlace K, PointCoefficient v.Completion (W⁄v.Completion)
  finMap : ∀ v, PointCoefficientMap W (finitePlaceEmbedding v) base (fin v)
  archMap : ∀ v, PointCoefficientMap W (infinitePlaceEmbedding v) base (arch v)

variable (D : PointComparison W)

def comparisonLocalization : D.base.h1 →+
    ((∀ v, (D.fin v).h1) × ∀ v, (D.arch v).h1) :=
  (AddMonoidHom.pi (fun v => (D.finMap v).restrict W (finitePlaceEmbedding v) D.base (D.fin v))).prod
    (AddMonoidHom.pi (fun v => (D.archMap v).restrict W (infinitePlaceEmbedding v) D.base (D.arch v)))

theorem comparison_localization (z : pointH1 W) (hz : z ∈ (pointLocalization W).ker) :
    D.base.compare W z ∈ (comparisonLocalization W D).ker := by
  rw [AddMonoidHom.mem_ker,Prod.ext_iff,funext_iff,funext_iff]
  have he := AddMonoidHom.mem_ker.mp hz
  constructor
  · intro v
    change (D.finMap v).restrict W _ _ _ (D.base.compare W z) = 0
    rw [←point_compare_restrict]
    have h : pointRestriction W (finitePlaceEmbedding v) z = 0 := congrFun (congrArg Prod.fst he) v
    rw [h,map_zero]
  · intro v
    change (D.archMap v).restrict W _ _ _ (D.base.compare W z) = 0
    rw [←point_compare_restrict]
    have h : pointRestriction W (infinitePlaceEmbedding v) z = 0 := congrFun (congrArg Prod.snd he) v
    rw [h,map_zero]

def shaComparison : PointSha W → (comparisonLocalization W D).ker :=
  fun a => ⟨D.base.compare W (pointShaEquiv W a).val,
    comparison_localization W D _ (pointShaEquiv W a).property⟩

theorem sha_comparison_injective : Function.Injective (shaComparison W D) := by
  intro a b h
  apply (pointShaEquiv W).injective
  apply Subtype.ext
  exact point_compare_injective W D.base D.bijective (congrArg Subtype.val h)

theorem sha_finite_of_comparison (h : Finite (comparisonLocalization W D).ker) :
    Finite (PointSha W) :=
  Finite.of_injective _ (sha_comparison_injective W D)

end SelmerRank.HigherRecord
