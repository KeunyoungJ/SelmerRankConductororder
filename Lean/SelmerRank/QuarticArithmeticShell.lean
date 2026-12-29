import SelmerRank.QuarticActualAdelicMass
import SelmerRank.QuarticCenteredMean

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix NumberField WeierstrassCurve
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem torsion_card_one_of_no_exception (p : Pair K)
    (h : ¬rationalTorsionException 2 (pairClass p)) :
    Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}=1 := by
  obtain ⟨e⟩ := pointEquiv_of_scale K pointChangeInput_of_stoll
    (Quotient.exact (Quotient.out_eq (pairClass p)))
  have hz (P : (shortCurve p).toAffine.Point) (hp : 2 • P=0) : P=0 := by
    have hP : 2 • e.symm P=0 := by rw [←map_nsmul,hp,map_zero]
    have hzero : e.symm P=0 := by
      by_contra hne
      exact h ⟨e.symm P,hne,hP⟩
    exact e.symm.injective (hzero.trans (map_zero e.symm).symm)
  let : Unique {P : (shortCurve p).toAffine.Point // 2 • P=0} :=
    ⟨⟨0,by simp⟩,fun P=>Subtype.ext (hz P.val P.property)⟩
  exact Nat.card_unique

/-- Arithmetic integral-orbit sum, one weight per rational Selmer orbit. -/
def arithmeticOrbitCount (p : Pair K) : ℝ :=
  ∑ᶠ o : SolubleOrbits p,quarticActualOrbitMass o.out.val.val

theorem arithmeticOrbitCount_eq (p : Pair K) [Finite (SolubleOrbits p)]
    (hp : ∀ v,0≤contentOrder v p) (ht : ¬rationalTorsionException 2 (pairClass p)) :
    arithmeticOrbitCount p=(Nat.card (SolubleOrbits p):ℝ) := by
  let : Fintype (SolubleOrbits p) := Fintype.ofFinite _
  have he (o : SolubleOrbits p) : quarticActualOrbitMass o.out.val.val=1 := by
    rw [(quarticActualOrbitMass_eq p o.out.val o.out.property.1 hp).2,
      torsion_card_one_of_no_exception p ht]
    norm_num
  rw [arithmeticOrbitCount,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  simp_rw [he]
  simp

theorem rawSample_content_nonnegative (hC : LocalConductorInput K) (a : IntegralContent K)
    (X Z : ℝ) (p : Pair K) (hm : p∈exactRawSample hC a X Z) :
    ∀ v,0≤contentOrder v p := by
  have hc := (exactRawSample_mem hC a X Z p).mp hm |>.2.2.2.1
  intro v
  rw [←contentIdeal_count,hc]
  exact contentAt_nonneg a v

def arithmeticOrbitShell (hC : LocalConductorInput K) (U : ℝ→IsoClass K→ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) : ℝ :=
  let A := fun t=>∑ q ∈ exactRawSample hC (chosenContent c) X t,
    if rationalTorsionException 2 (pairClass q) then 0
    else U X (pairClass q)*arithmeticOrbitCount q
  A (2*Z)-A Z

/-- The original raw pair shell now has the actual finite adelic arithmetic
integral-orbit representation, with the same exception and weights. -/
theorem arithmeticOrbitShell_eq (hC : LocalConductorInput K)
    (hm : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K,Finite (SelmerClasses (shortCurve E.out) 2))
    (U : ℝ→IsoClass K→ℝ) (c : ClassGroup (𝓞 K)) (X Z : ℝ) :
    arithmeticOrbitShell hC U c X Z=orbitShell hC U c X Z := by
  have he (t : ℝ) :
      (∑ q ∈ exactRawSample hC (chosenContent c) X t,
        if rationalTorsionException 2 (pairClass q) then 0
        else U X (pairClass q)*arithmeticOrbitCount q)=
      ∑ q ∈ exactRawSample hC (chosenContent c) X t,
        if rationalTorsionException 2 (pairClass q) then 0
        else U X (pairClass q)*(Nat.card (SolubleOrbits q):ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    by_cases ht : rationalTorsionException 2 (pairClass q)
    · simp [ht]
    · let : Finite (SelmerClasses (shortCurve (pairClass q).out) 2) := hfin (pairClass q)
      let : Finite (SolubleOrbits q) := (orbitCount_eq q hm).1
      rw [ite_eq_right ht,ite_eq_right ht,arithmeticOrbitCount_eq q
        (rawSample_content_nonnegative hC _ X t q hq) ht]
  simp only [arithmeticOrbitShell,orbitShell,he]

end SelmerRank.QuarticDescent

namespace SelmerRank.QuarticComparison
open ContentShell QuarticDescent
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)

def arithmeticDifference (r : ℝ) (U : ℝ→IsoClass K→ℝ) (X Z : ℝ) : ℝ :=
  letI : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  let A := fun c t=>∑ q ∈ exactRawSample hC (chosenContent c) X t,U X (pairClass q)
  ∑ c,(arithmeticOrbitShell hC U c X Z-r*(A c (2*Z)-A c Z))

theorem arithmeticDifference_eq (hm : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K,Finite (SelmerClasses (shortCurve E.out) 2))
    (r : ℝ) (U : ℝ→IsoClass K→ℝ) (X Z : ℝ) :
    arithmeticDifference hC r U X Z=difference hC r U X Z := by
  simp only [arithmeticDifference,difference,arithmeticOrbitShell_eq hC hm hfin]

theorem mean_of_arithmetic (negative : IsoClass K→Bool) (hBW : BarroeroWidmerInput)
    (hA : ClosedPointSupportBound K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (r : ℕ→ℝ) (hHM : HasseMinkowskiTernaryInput K)
    (hq : ∃ b D Z₀ : ℝ, 0<b ∧ b<5/6 ∧ 0≤D ∧ 2≤Z₀ ∧
      ∀ X Z : ℝ,0<X → Z₀≤Z → |arithmeticDifference hC (r 2) (fun _ _=>1) X Z|≤D*Z^b)
    (ho : ∀ m,3≤m → m≤5 → Centered.UnitComparison hC m (r m))
    (ht : ∀ m,2≤m → m≤5 → Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m (r m)) :
    MeanGoal ((actualConductorData hC).family negative) := by
  apply mean hC negative hBW hA hS hP hred hI C hf r hHM _ ho ht
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨b,D,Z₀,hb,hb',hd,hz,he⟩ := hq
  refine ⟨b,D,Z₀,hb,hb',hd,hz,fun X Z hx hZ=>?_⟩
  rw [←arithmeticDifference_eq hC hHM (hfin 2 (by decide) (by decide))]
  exact he X Z hx hZ

end SelmerRank.QuarticComparison
