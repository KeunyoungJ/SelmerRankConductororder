import SelmerRank.QuarticBodyAverage
import SelmerRank.QuarticFinitePairNormalization
import SelmerRank.SievePrecision

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

variable (a : IntegralContent K) (v : FinitePrime K)

local instance quotientCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

/-- Equality with the primitive pair after removing the prescribed content. -/
def quarticConductorPair (x : Fin 5 → LocalIntegers v) (p : LocalIntegers v × LocalIntegers v) : Prop :=
  quarticPairDilation v (localUniformizerPow v (contentAt a v).toNat)⁻¹ (quarticLocalVectorPair v x) =
    quarticIntegralPairCast v p

theorem quarticConductorPair_iff (x : Fin 5 → LocalIntegers v) (p : LocalIntegers v × LocalIntegers v) :
    quarticConductorPair a v x p ↔
      quarticLocalVectorPair v x = quarticPairDilation v (localUniformizerPow v (contentAt a v).toNat)
        (quarticIntegralPairCast v p) := by
  let z := localUniformizerPow v (contentAt a v).toNat
  have hz : z ≠ 0 := localUniformizerPow_nonzero v _
  have h := quarticPairDilation_leftInverse v z hz
  have h' := quarticPairDilation_leftInverse v z⁻¹ (inv_ne_zero hz)
  rw [inv_inv] at h'
  constructor
  · intro he
    exact (h' _).symm.trans (congrArg (quarticPairDilation v z) he)
  · intro he
    rw [quarticConductorPair,he]
    exact h _

theorem quarticConductorPair_exists (x : Fin 5 → LocalIntegers v)
    (hx : quarticDeltaStarData.eval x ≠ 0) (hw : quarticVectorPlaceWeight v a x ≠ 0) :
    ∃ p ∈ localGoodPair v, quarticConductorPair a v x p := by
  let d := (contentAt a v).toNat
  let y := quarticPairDilation v (localUniformizerPow v d)⁻¹ (quarticLocalVectorPair v x)
  have he : quarticLocalVectorPair v x ∈ quarticLocalInvariantBase v d := by
    apply (quarticNormalizedPair_mem_base v d _).mpr
    have hd : (d:ℤ) = contentAt a v := Int.toNat_of_nonneg (contentAt_nonneg a v)
    rw [quarticVectorPlaceWeight,quarticPlaceWeight] at hw
    split at hw
    · rename_i h
      exact ⟨quarticLocalVectorModel_disc_ne_zero v x hx,h.2.1,h.2.2.1,h.2.2.2.1.trans hd.symm⟩
    · contradiction
  have hy : y ∈ quarticLocalInvariantBase v 0 := by
    apply (quarticPairDilation_mem_base v d y).mp
    have h := quarticPairDilation_leftInverse v _ (inv_ne_zero (localUniformizerPow_nonzero v d))
    rw [inv_inv] at h
    rwa [show quarticPairDilation v (localUniformizerPow v d) y = _ from h _]
  have h₀ : y 0 ∈ LocalIntegers v := by
    change localValuation v (y 0) ≤ 1
    simpa [residueThreshold] using hy.1.1.1
  have h₁ : y 1 ∈ LocalIntegers v := by
    change localValuation v (y 1) ≤ 1
    simpa [residueThreshold] using hy.1.1.2
  let p : LocalIntegers v × LocalIntegers v := (⟨_,h₀⟩,⟨_,h₁⟩)
  have hp : y = quarticIntegralPairCast v p := by funext i; fin_cases i <;> rfl
  refine ⟨p,?_,hp⟩
  have hh : p ∈ quarticIntegralPairCast v ⁻¹' quarticLocalInvariantBase v 0 := by
    rw [Set.mem_preimage,←hp]; exact hy
  rw [quarticIntegralPairCast_preimage_base] at hh
  exact ⟨not_and_or.mp hh.1.2,hh.2⟩

theorem quarticConductorPair_delta {x : Fin 5 → LocalIntegers v}
    {p : LocalIntegers v × LocalIntegers v} (h : quarticConductorPair a v x p) :
    ((quarticDeltaStarData.eval x : LocalIntegers v) : LocalField v) =
      (6 * localUniformizerPow v (contentAt a v).toNat)^12 * (localDiscriminant v p : LocalField v) := by
  have he := (quarticConductorPair_iff a v x p).mp h
  have hp : quarticLocalPairDiscriminant v (quarticIntegralPairCast v p) =
      (localForm v p : LocalField v) := by
    change 4*(p.1:LocalField v)^3+27*(p.2:LocalField v)^2 =
      (LocalIntegers v).subtype (4*p.1^3+27*p.2^2)
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rfl
  have hi := quarticLocalVectorModel_integral v x
  rw [quarticLocalVectorModel_deltaStar v x hi,Subring.coe_mul,BinaryQuartic.integralLift_discInvariant,
    quarticNormalizedPair_discriminant,←show quarticLocalVectorPair v x =
      quarticNormalizedInvariantPair (quarticLocalVectorModel v x) from rfl,he,
    quarticPairDilation_discriminant,hp,localDiscriminant]
  have nat (n : ℕ) : ((n:LocalIntegers v):LocalField v) = n := map_natCast (LocalIntegers v).subtype n
  rw [Subring.coe_mul,Subring.coe_neg,show ((314928:LocalIntegers v) : LocalField v) = 314928 from nat 314928,
    show ((16:LocalIntegers v) : LocalField v) = 16 from nat 16]
  ring

theorem quarticConductorPair_order {x : Fin 5 → LocalIntegers v}
    {p : LocalIntegers v × LocalIntegers v} (h : quarticConductorPair a v x p)
    (hx : quarticDeltaStarData.eval x ≠ 0) (hp : p ∈ localGoodPair v) :
    localNatOrder v (quarticDeltaStarData.eval x) =
      12 * (localNatOrder v 6 + (contentAt a v).toNat) + localNatOrder v (localDiscriminant v p) := by
  apply residueThreshold_injective
  rw [←localNatOrder_val v _ hx,quarticConductorPair_delta a v h,map_mul,map_pow,map_mul,
    localUniformizerPow_value,localNatOrder_val v _ (localDisc_nonzero v p hp.2),
    show localValuation v (6:LocalField v) = residueThreshold (localNatOrder v 6) from
      localNatOrder_natCast_val v 6 (by decide),residueThreshold_mul,residueThreshold_pow,
      residueThreshold_mul]

theorem quarticConductorPair_low (hC : LocalConductorInput K)
    {x : Fin 5 → LocalIntegers v} {p : LocalIntegers v × LocalIntegers v}
    (h : quarticConductorPair a v x p) (hx : quarticDeltaStarData.eval x ≠ 0)
    (hp : p ∈ localGoodPair v) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hν : localNatOrder v (quarticDeltaStarData.eval x) ≤ 1) :
    localQuotientOrder hC v p = 0 := by
  have he := quarticConductorPair_order a v h hx hp
  have hd : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
    obtain ⟨_,_,h16⟩ := tameInvariant_unit v hv
    apply residueThreshold_injective
    rw [←localNatOrder_val v _ hp.2,←localNatOrder_val v _ (localDisc_nonzero v p hp.2)]
    change localValuation v (-(16:LocalField v) * (localForm v p:LocalField v)) = _
    rw [map_mul,h16,one_mul]
  rw [localQuotientOrder,localConductor_tame_primitive hC v p hv hp.1 hp.2,localResidueIdeal_iff]
  split_ifs <;> omega

end SelmerRank.QuarticPoint
