import SelmerRank.QuarticLocalPlaceWeight
import SelmerRank.QuarticNormalizedAdelicMass

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open MulAction NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The actual local weight on the completed coefficient vectors,
including integral invariants, exact chosen content and local solubility. -/
def quarticAdelicPlaceWeight (a : IntegralContent K) (f : QuarticLocalModels K) : ℝ :=
  ∏ᶠ v : FinitePrime K,quarticPlaceWeight v (contentAt a v) (f v)

namespace QuarticDescent

theorem quarticAdelicPlaceWeight_arrival (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (g : QuarticFiniteAdeles K) (hg : quarticAdelicIntegral (g • quarticAdelicModel f.val)) :
    quarticAdelicPlaceWeight a (g • quarticAdelicModel f.val)=quarticAdelicLocalWeight f.val := by
  unfold quarticAdelicPlaceWeight quarticAdelicLocalWeight
  apply finprod_congr
  intro v
  have hc : contentOrder v p=contentAt a v := by
    rw [←contentIdeal_count,ha]
    rfl
  rw [←hc]
  exact local_arrivalWeight v p f hs (hc ▸ contentAt_nonneg a v) (g v) (hg v)

theorem normalizedIntegralOrbit_placeWeight (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K))
    (q : QuarticNormalizedIntegralOrbits f.val) :
    quarticAdelicPlaceWeight a
      (quarticAdelicNormalizedBeta q.1 • quarticAdelicModel q.2.out.val)=quarticAdelicLocalWeight f.val := by
  let Γ := betaSubgroup (quarticAdelicDiagonal (K:=K)) quarticAdelicU (quarticAdelicNormalizedBeta q.1)
  let P : BinaryQuartic K→Prop := fun x=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q.1 • quarticAdelicModel x)
  let r := integralOrbitRepresentative Γ f.val P q.2
  have hr : r • f.val=q.2.out.val := integralOrbitRepresentative_spec Γ f.val P q.2
  have he : quarticAdelicNormalizedBeta q.1 • quarticAdelicModel q.2.out.val=
      (quarticAdelicNormalizedBeta q.1*quarticAdelicDiagonal r) • quarticAdelicModel f.val := by
    rw [←hr,quarticAdelicModel_smul,mul_smul]
  rw [he]
  apply quarticAdelicPlaceWeight_arrival p f hs a ha
  rw [←he]
  exact q.2.out.property.2

/-- In the normalized finite adelic decomposition, the reciprocal
coset weight can be evaluated on each actual integral arrival. -/
theorem quarticNormalizedOrbitMass_placeWeight (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (a : IntegralContent K) (ha : contentIdeal p=(a.val:NFFractionalIdeal K)) :
    quarticNormalizedOrbitMass f.val=
      ∑ᶠ q : QuarticNormalizedIntegralOrbits f.val,
        quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q.1 • quarticAdelicModel q.2.out.val)/
          Nat.card (stabilizer (betaSubgroup (quarticAdelicDiagonal (K:=K)) quarticAdelicU
            (quarticAdelicNormalizedBeta q.1)) q.2.out.val) := by
  have hp (v : FinitePrime K) : 0≤contentOrder v p := by
    rw [←contentIdeal_count,ha]
    exact contentAt_nonneg a v
  let : Finite (QuarticNormalizedIntegralOrbits f.val) := (quarticNormalizedOrbitMass_eq p f hs hp).1
  let : Fintype (QuarticNormalizedIntegralOrbits f.val) := Fintype.ofFinite _
  unfold quarticNormalizedOrbitMass
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [normalizedIntegralOrbit_placeWeight p f hs a ha q]
  ring

end QuarticDescent
end SelmerRank
