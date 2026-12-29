import OAI.NumberTheory.ShaAV.Statement.Finiteness
import SelmerRank.HigherCrossedTransport
import SelmerRankManuscript.ShaEmbedding

/-! Comparison of crossed cohomology with the localization used by
SAV.Theorem1_2, at OpenAI/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] (A : SAV.AbVar K)

/-- The action on geometric points used by both cohomology constructions.
For this action, crossed cocycles, boundaries and the quotient are
definitionally the SAV constructions `A.Z`, `A.d` and `A.H1`. -/
def savAction (L : Type) [Field L] [Algebra K L] :
    GaloisAut L →* AddMonoid.End (A.Point (AlgebraicClosure L)) where
  toFun := A.act
  map_one' := AddMonoidHom.ext A.act_one
  map_mul' σ τ := AddMonoidHom.ext (A.act_mul σ τ)

variable (W : WeierstrassCurve K)

def savPointH1 (f : GeometricPoints W →+ A.Point (AlgebraicClosure K))
    (h : ∀ g x, f (galoisPointMap W g x) = A.act g (f x)) :
    pointH1 W →+ A.H1 K :=
  crossedH1Map (τ := savAction A K) (galoisEndAction_locallyConstant W) A.continuous_action
    (MonoidHom.id _) continuous_id f h

theorem sav_point_h1_injective (e : GeometricPoints W ≃+ A.Point (AlgebraicClosure K))
    (h : ∀ g x, e (galoisPointMap W g x) = A.act g (e x)) :
    Function.Injective (savPointH1 A W e.toAddMonoidHom h) :=
  crossed_h1_map_injective (τ := savAction A K) (galoisEndAction_locallyConstant W)
    A.continuous_action e h

variable [NumberField K]

def savEmbedding (v : SAV.Place K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion :=
  (v.lift K).top

theorem sav_restriction (v : SAV.Place K) :
    (v.lift K).res = restriction (savEmbedding v) := by
  ext σ x
  apply (savEmbedding v).injective
  exact ((v.lift K).res_spec σ x).trans (restriction_commutes (savEmbedding v) σ x).symm

theorem sav_local_zero (v : SAV.Place K) (z : pointH1 W) (hz : z ∈ (pointLocalization W).ker) :
    pointRestriction W (savEmbedding v) z = 0 := by
  have h := point_localization_zero_of_embedding W z hz
  cases v with
  | finite v => exact h.1 v _
  | infinite v => exact h.2 v _

/-- The coefficient map on a completion has to respect its Galois action
and the actual map of points under the chosen lift. -/
theorem sav_restrict_zero (v : SAV.Place K)
    (f : GeometricPoints W →+ A.Point (AlgebraicClosure K))
    (h : ∀ g x, f (galoisPointMap W g x) = A.act g (f x))
    (q : GeometricPoints (W⁄v.Completion) →+ A.Point (AlgebraicClosure v.Completion))
    (hq : ∀ g x, q (galoisPointMap (W⁄v.Completion) g x) = A.act g (q x))
    (hn : ∀ x, q (restrictionPointMap W (savEmbedding v) x) = A.map (v.lift K).top (f x))
    (z : pointH1 W) (hz : z ∈ (pointLocalization W).ker) :
    A.res (v.lift K) (savPointH1 A W f h z) = 0 := by
  have hloc := sav_local_zero W v z hz
  induction z using Quotient.inductionOn with
  | _ c =>
    change crossedClass _ (galoisEndAction_locallyConstant _) (pointRestrictCrossed W (savEmbedding v) c) = 0 at hloc
    obtain ⟨P, hP⟩ := (crossed_zero _ _ _).mp hloc
    change A.mkClass _ (A.resZ (v.lift K)
      (crossedMap (ρ := galoisEndAction W) (τ := savAction A K)
        (MonoidHom.id _) continuous_id f h c)) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨q P, Subtype.ext (funext fun g => ?_)⟩
    change A.act g (q P) - q P = A.map (v.lift K).top (f (c.val ((v.lift K).res g)))
    rw [← hq, ← map_sub, sav_restriction]
    exact (congrArg q (hP g)).trans (hn _)

section Comparison
variable (e : GeometricPoints W ≃+ A.Point (AlgebraicClosure K))
    (he : ∀ g x, e (galoisPointMap W g x) = A.act g (e x))
    (q : ∀ v : SAV.Place K,
      GeometricPoints (W⁄v.Completion) →+ A.Point (AlgebraicClosure v.Completion))
    (hq : ∀ (v : SAV.Place K) g x, q v (galoisPointMap (W⁄v.Completion) g x) = A.act g (q v x))
    (hn : ∀ (v : SAV.Place K) x,
      q v (restrictionPointMap W (savEmbedding v) x) = A.map (v.lift K).top (e x))

/-- Map a locally trivial class to the kernel in `SAV.Theorem1_2`.
The coefficient equivalence is global, and the maps `q` verify local
triviality separately at each completion. -/
def savShaMap : PointSha W → A.Sha K := fun a =>
  ⟨savPointH1 A W e.toAddMonoidHom he (pointShaEquiv W a).val,
    AddMonoidHom.mem_ker.mpr (funext fun v => sav_restrict_zero A W v e.toAddMonoidHom he
      (q v) (hq v) (hn v) _ (pointShaEquiv W a).property)⟩

theorem sav_sha_injective : Function.Injective (savShaMap A W e he q hq hn) := by
  intro a b h
  apply (pointShaEquiv W).injective
  apply Subtype.ext
  exact sav_point_h1_injective A W e he (congrArg Subtype.val h)

include A e he q hq hn in
/-- Finiteness transfer after the geometric comparisons have been supplied. -/
theorem sav_sha_finite_of_points (hfin : SAV.Theorem1_2) : Finite (PointSha W) := by
  let : Finite (A.Sha K) := hfin K A
  exact Finite.of_injective _ (sav_sha_injective A W e he q hq hn)

end Comparison
end SelmerRank.HigherRecord
