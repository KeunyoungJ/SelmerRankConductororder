import SelmerRank.QuarticAdelicClassFinite
import SelmerRank.QuarticArithmeticShell

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix NumberField MulAction WeierstrassCurve
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticNormalizedIntegralOrbits (f : BinaryQuartic K) :=
  BetaIntegralOrbits (quarticAdelicDiagonal (K:=K)) quarticAdelicU f quarticAdelicModel
    quarticAdelicIntegral quarticAdelicNormalizedBeta

def quarticNormalizedOrbitMass (f : BinaryQuartic K) : ℝ :=
  quarticAdelicLocalWeight f *
    (∑ᶠ q : QuarticNormalizedIntegralOrbits f,
      (1:ℝ)/Nat.card (stabilizer (betaSubgroup (quarticAdelicDiagonal (K:=K)) quarticAdelicU
        (quarticAdelicNormalizedBeta q.1)) q.2.out.val))

theorem quarticNormalizedOrbitMass_eq (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : ∀ v,0≤contentOrder v p) :
    Finite (QuarticNormalizedIntegralOrbits f.val) ∧
      quarticNormalizedOrbitMass f.val=1/(Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}:ℝ) := by
  obtain ⟨hfin,hne,_⟩ := actual_admissible_finite_card p f hs hp
  let : Finite (QuarticAdelicAdmissible f.val) := hfin
  let : Nonempty (QuarticAdelicAdmissible f.val) := hne
  have hm := quartic_adelicMass p f (quarticAdelicDiagonal (K:=K)) quarticAdelicU quarticAdelicModel
    quarticAdelicIntegral quarticAdelicIntegral_smul_iff quarticAdelicModel_smul quarticAdelicNormalizedBeta
      quarticAdelicNormalizedBeta_cover quarticAdelicNormalizedBeta_unique
  obtain ⟨hfo,he⟩ := hm
  refine ⟨hfo,?_⟩
  let : Finite (QuarticNormalizedIntegralOrbits f.val) := hfo
  let : Fintype (QuarticNormalizedIntegralOrbits f.val) := Fintype.ofFinite _
  rw [quarticNormalizedOrbitMass,quarticAdelicLocalWeight_eq p f hs hp,finsum_eq_sum_of_fintype]
  exact he

theorem quarticNormalizedOrbitMass_eq_actual (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : ∀ v,0≤contentOrder v p) :
    quarticNormalizedOrbitMass f.val=quarticActualOrbitMass f.val :=
  (quarticNormalizedOrbitMass_eq p f hs hp).2.trans (quarticActualOrbitMass_eq p f hs hp).2.symm

/-- Canonical diagonal double-class representatives can be used in the
actual arithmetic shell for every rational orbit, independently of
the two height cutoffs. -/
theorem arithmeticOrbitCount_normalized (p : Pair K) (hp : ∀ v,0≤contentOrder v p) :
    arithmeticOrbitCount p=
      ∑ᶠ o : SolubleOrbits p,quarticNormalizedOrbitMass o.out.val.val := by
  unfold arithmeticOrbitCount
  apply finsum_congr
  intro o
  exact (quarticNormalizedOrbitMass_eq_actual p o.out.val o.out.property.1 hp).symm

end SelmerRank.QuarticDescent
