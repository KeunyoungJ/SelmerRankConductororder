import SelmerRank.HigherRayPrincipal

/-! Signed ray labels and representatives for the inverse classes. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry CubicRayClass CubicIdealSeries CubicDivisor Filter
variable {K : Type} [Field K] [NumberField K]

variable (R : Finset (FinitePrime K)) (B : IntegralContent K)

abbrev SignedRay := rayIdeals R ⧸ rayPrincipal R B

def signedLabel (I : IntegralContent K) : SignedRay R B :=
  if h : Away R I then QuotientGroup.mk' _ (rayIntegral R I h) else 1

theorem signed_label_eq (I : IntegralContent K) (h : Away R I) :
    signedLabel R B I = QuotientGroup.mk' _ (rayIntegral R I h) := dite_eq_left h

theorem signed_label_one : signedLabel R B 1 = 1 := by
  rw [signed_label_eq R B 1 (away_one R),show rayIntegral R 1 (away_one R) = 1 from
    Subtype.ext (map_one (FractionalIdeal.mk0 K)),map_one]

theorem signed_label_mul (I J : IntegralContent K) (hI : Away R I) (hJ : Away R J) :
    signedLabel R B (I*J) = signedLabel R B I * signedLabel R B J := by
  have h : Away R (I*J) := fun v hv hd => (v.prime.dvd_or_dvd hd).elim (hI v hv) (hJ v hv)
  rw [signed_label_eq R B _ h, signed_label_eq R B _ hI, signed_label_eq R B _ hJ,
    show rayIntegral R (I*J) h = rayIntegral R I hI * rayIntegral R J hJ from
      Subtype.ext (map_mul (FractionalIdeal.mk0 K) I J),map_mul]

theorem signed_inverse (hB : ∀ I : IntegralContent K, Away R I ↔ IsCoprime I.val B.val)
    (i : SignedRay R B) : ∃ J : IntegralContent K, Away R J ∧ signedLabel R B J * i = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ i
  obtain ⟨a,J,h₀,hq,hp,hJ,he⟩ := ray_clear_positive R B hB x⁻¹
  refine ⟨J,hJ,?_⟩
  rw [signed_label_eq R B J hJ,← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨a,1,⟨h₀,hq,hp⟩,⟨one_ne_zero,map_one _,fun v => ?_⟩,?_⟩
  · change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K 1)).1 v
    rw [map_one,map_one]
    exact zero_lt_one
  · rw [Ideal.span_singleton_one,FractionalIdeal.coeIdeal_top,one_mul,FractionalIdeal.coeIdeal_span_singleton]
    change _ = (ideal J).val * x.val.val
    rw [he,mul_assoc]
    change _ = _ * (x.val⁻¹*x.val).val
    rw [inv_mul_cancel,Units.val_one,mul_one]

end SelmerRank.HigherRecord

