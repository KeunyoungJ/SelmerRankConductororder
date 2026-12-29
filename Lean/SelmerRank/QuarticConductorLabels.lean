import SelmerRank.QuarticConductorPrecision
import SelmerRank.ActualPairHaarIntegral

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


abbrev QuarticConductorLabel (v : FinitePrime K) (c : ℕ) :=
  Σ j : ℕ, Fin 5 → LocalIntegers v ⧸ localResidueIdeal v (c*(1+j))

def quarticConductorLabel (v : FinitePrime K) (c : ℕ) (x : Fin 5 → LocalIntegers v) :
    QuarticConductorLabel v c :=
  let j := localNatOrder v (quarticDeltaStarData.eval x)
  ⟨j,localVectorResidue v 5 (c*(1+j)) x⟩

variable (a : IntegralContent K) (hC : LocalConductorInput K) (v : FinitePrime K) (c : ℕ)

/-- A label describes only the selected place. It carries a discriminant
order and the corresponding finite coefficient residues. -/
def quarticConductorLabelRealizes (l : QuarticConductorLabel v c) (j : ℕ) : Prop :=
  ∃ (x : Fin 5 → LocalIntegers v) (p : LocalIntegers v × LocalIntegers v),
    quarticDeltaStarData.eval x ≠ 0 ∧ quarticConductorPair a v x p ∧
    localVectorResidue v 5 (c*(1+l.1)) x = l.2 ∧
    localNatOrder v (quarticDeltaStarData.eval x) = l.1 ∧ p ∈ localQuotientStratum hC v j

def quarticConductorOrder (l : QuarticConductorLabel v c) : ℕ :=
  if h : ∃ j, quarticConductorLabelRealizes a hC v c l j then h.choose else 0

def quarticConductorNorm (l : QuarticBodyLabels K c) : ℝ :=
  ∏ w : l.1, primeNorm w.val ^ quarticConductorOrder a hC w.val c (l.2 w)

def quarticConductorParameter (X : ℝ) (l : QuarticBodyLabels K c) : ℝ :=
  (excessNorm a)^12 * (X * quarticConductorNorm a hC c l)

variable (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hc : quarticConductorPrecision a hC hS hP ≤ c)
include hc

theorem quarticConductorOrder_eq {x : Fin 5 → LocalIntegers v}
    {p : LocalIntegers v × LocalIntegers v} (hx : quarticDeltaStarData.eval x ≠ 0)
    (hp : p ∈ localGoodPair v) (he : quarticConductorPair a v x p) :
    quarticConductorOrder a hC v c (quarticConductorLabel v c x) = localQuotientOrder hC v p := by
  have h : ∃ j, quarticConductorLabelRealizes a hC v c (quarticConductorLabel v c x) j :=
    ⟨_,x,p,hx,he,rfl,rfl,hp.1,hp.2,rfl⟩
  rw [quarticConductorOrder,dite_eq_left h]
  obtain ⟨y,q,_,hy,hr,_,hq⟩ := h.choose_spec
  have hxy : localVectorCongruent v x y (c*(1+localNatOrder v (quarticDeltaStarData.eval x))) :=
    fun i => Ideal.Quotient.eq.mp (congrFun hr.symm i)
  exact hq.2.2.symm.trans
    (quarticConductorPair_stratum a v hC hS hP c hc he hy hp hx hxy).2.2

theorem quarticConductorNorm_selected (y : AdelicVectors K 5) (J : Finset (FinitePrime K))
    (p : FiniteLocalSpace K)
    (h : ∀ v ∈ J, quarticDeltaStarData.eval (y v) ≠ 0 ∧ p v ∈ localGoodPair v ∧
      quarticConductorPair a v (y v) (p v)) :
    quarticConductorNorm a hC c (quarticBodyLabels c y J) =
      ∏ v ∈ J, primeNorm v ^ localQuotientOrder hC v (p v) := by
  rw [←Finset.prod_attach J (fun v => primeNorm v ^ localQuotientOrder hC v (p v))]
  change (∏ v : J, primeNorm v.val ^ quarticConductorOrder a hC v.val c
    (quarticConductorLabel v.val c (y v.val))) = _
  apply Finset.prod_congr rfl
  intro v _
  obtain ⟨hn,hp,he⟩ := h v.val v.property
  rw [quarticConductorOrder_eq a hC v.val c hS hP hc hn hp he]

theorem quarticConductorNorm_full (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p) :
    let S := quarticWeightExceptionalPlaces a
    let A := quarticDeltaStarData.activePrimes S y
    quarticConductorNorm a hC c (quarticBodyLabels c y (S ∪ A)) =
      orderProduct (fun v => (localQuotientVector hC p v : ℤ)) := by
  intro S A
  have h (v : FinitePrime K) : quarticConductorPair a v (y v) (p v) := congrFun he v
  have hzero (v : FinitePrime K) (hv : v ∉ S ∪ A) : localQuotientVector hC p v = 0 := by
    have hs : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
    have h6 : (6:𝓞 K) ∉ v.asIdeal := fun ht =>
      (quarticWeightExceptionalPlaces_outside a v hs).1 (.inl ht)
    apply quarticConductorPair_low a v hC (h v) (hy.1 v) (hp v) h6
    by_contra! hν
    exact hv (Finset.mem_union_right _ ((quarticDeltaStarData.activePrimes_mem S y hy.2 v).mpr
      ⟨(localResidueIdeal_iff v 2 _).mpr (.inr hν),hs⟩))
  rw [quarticConductorNorm_selected a hC c hS hP hc y (S ∪ A) p (fun v _ => ⟨hy.1 v,hp v,h v⟩),
    orderProduct_eq_prod _ (S ∪ A) (fun v hv => by rw [hzero v hv,Int.ofNat_zero])]
  simp only [zpow_natCast,localQuotientVector]

end SelmerRank.QuarticPoint
