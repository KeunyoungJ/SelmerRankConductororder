import SelmerRank.HigherCrossedTransport

/-! A comparison on geometric points induces an injection of the
locally trivial point classes into the target kernel. The target
coefficients are abstract until the geometric model is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] (W : WeierstrassCurve K)

structure PointCoefficient (K : Type) [Field K] (W : WeierstrassCurve K) where
  M : Type
  [group : AddCommGroup M]
  action : GaloisAut K →* AddMonoid.End M
  lc : ∀ x : M, IsLocallyConstant (fun g => action g x)
  points : GeometricPoints W →+ M
  equivariant : ∀ g x, points (galoisPointMap W g x) = action g (points x)

attribute [instance] PointCoefficient.group

def PointCoefficient.h1 (A : PointCoefficient K W) := crossedH1 A.action A.lc

instance PointCoefficient.h1Group (A : PointCoefficient K W) : AddCommGroup A.h1 :=
  inferInstanceAs (AddCommGroup (crossedH1 A.action A.lc))

def PointCoefficient.compare (A : PointCoefficient K W) : pointH1 W →+ A.h1 :=
  crossedH1Map (galoisEndAction_locallyConstant W) A.lc (MonoidHom.id _) continuous_id
    A.points A.equivariant

theorem point_compare_injective (A : PointCoefficient K W)
    (h : Function.Bijective A.points) : Function.Injective A.compare :=
  crossed_h1_map_injective (galoisEndAction_locallyConstant W) A.lc
    (AddEquiv.ofBijective A.points h) A.equivariant

section Restriction
variable {L : Type} [Field L] [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (A : PointCoefficient K W) (B : PointCoefficient L (W⁄L))

structure PointCoefficientMap (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (A : PointCoefficient K W) (B : PointCoefficient L (W⁄L)) where
  coeff : A.M →+ B.M
  equivariant : ∀ g x, coeff (A.action (restriction i g) x) = B.action g (coeff x)
  natural : ∀ x, B.points (restrictionPointMap W i x) = coeff (A.points x)

def PointCoefficientMap.restrict (D : PointCoefficientMap W i A B) : A.h1 →+ B.h1 :=
  crossedH1Map A.lc B.lc (restriction i) (restriction_continuous i) D.coeff D.equivariant

theorem point_compare_restrict (D : PointCoefficientMap W i A B) (z : pointH1 W) :
    B.compare (W⁄L) (pointRestriction W i z) = D.restrict W i A B (A.compare W z) := by
  exact crossed_h1_square (galoisEndAction_locallyConstant W)
    (galoisEndAction_locallyConstant (W⁄L)) (restriction i) (restriction_continuous i)
    (restrictionPointMap W i) (restrictionPointMap_equivariant W i)
    A.lc B.lc D.coeff D.equivariant A.points A.equivariant B.points B.equivariant D.natural z

end Restriction

end SelmerRank.HigherRecord
