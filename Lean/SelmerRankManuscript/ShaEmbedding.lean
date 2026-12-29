import SelmerRank.HigherShaCohomology
import SelmerRank.KummerLocalComparison

/-! A locally trivial class stays trivial under any choice of the lifts
to algebraic closures used for the finite and infinite completions. -/
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-- The kernel of restriction on point cohomology is independent of the
lift. The level-zero Kummer comparison identifies the two zero conditions. -/
theorem point_restriction_zero_iff {L : Type} [Field L] [Algebra K L]
    (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (z : pointH1 W) :
    pointRestriction W i z = 0 ↔ pointRestriction W j z = 0 := by
  obtain ⟨a, rfl⟩ := (pointH1Equiv W).surjective z
  rw [← local_zero_iff W i a, ← local_zero_iff W j a]
  exact localKummerImage_independent W i j a

/-- Either kind of place accepts an arbitrary lift of the given embedding
of the base field into its completion. -/
theorem point_localization_zero_of_embedding (z : pointH1 W)
    (hz : z ∈ (pointLocalization W).ker) :
    (∀ (v : FinitePrime K) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)),
      pointRestriction W i z = 0) ∧
    (∀ (v : NumberField.InfinitePlace K) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion),
      pointRestriction W i z = 0) := by
  have h := AddMonoidHom.mem_ker.mp hz
  constructor
  · intro v i
    apply (point_restriction_zero_iff W (finitePlaceEmbedding v) i z).mp
    exact congrFun (congrArg Prod.fst h) v
  · intro v i
    apply (point_restriction_zero_iff W (infinitePlaceEmbedding v) i z).mp
    exact congrFun (congrArg Prod.snd h) v

end SelmerRank.HigherRecord
