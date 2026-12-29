import SelmerRank.QuarticConductorLabels
import SelmerRank.CellHaarIntegral

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

theorem quarticCellLocalEvent_uniform (hR : LocalRootStability R)
    (hi : twistSpecialPrimes H Γ ⊆ i.1.1) :
    ∃ n : ℕ, ∀ (v : FinitePrime K) (p q : LocalIntegers v × LocalIntegers v),
      localPairCongruent v n p q →
        (p ∈ cellLocalEvent R H Γ i.1 i.2.1 v ↔ q ∈ cellLocalEvent R H Γ i.1 i.2.1 v) := by
  choose n hn using cellLocalEvent_uniform R H hR Γ i.1 i.2.1
  refine ⟨max 2 (i.1.1.sup n), ?_⟩
  intro v p q he
  by_cases hv : v ∈ i.1.1
  · exact hn v p q (localPairCongruent_mono
      ((Finset.le_sup hv).trans (le_max_right _ _)) he)
  · rw [cellLocalEvent_outside R H Γ i hi v hv]
    exact not_congr (localResidueIdeal_congruent le_rfl
      (localDiscriminant_congruent (localPairCongruent_mono (le_max_left _ _) he)))

/-- A finite coefficient record can test the primitive local pair condition of
a fixed cell, including the local root-number conditions at ramified primes. -/
def quarticCellLabelAccept (a : IntegralContent K) (v : FinitePrime K) (c : ℕ)
    (l : QuarticConductorLabel v c) : Prop :=
  ∃ (x : Fin 5 → LocalIntegers v) (p : LocalIntegers v × LocalIntegers v),
    quarticDeltaStarData.eval x ≠ 0 ∧ quarticConductorPair a v x p ∧
      localNatOrder v (quarticDeltaStarData.eval x) = l.1 ∧
      localVectorResidue v 5 (c*(1+l.1)) x = l.2 ∧ p ∈ cellLocalEvent R H Γ i.1 i.2.1 v

def quarticCellLabelsAccept (a : IntegralContent K) (c : ℕ) (l : QuarticBodyLabels K c) : Prop :=
  ∀ v : l.1, quarticCellLabelAccept R H Γ i a v.val c (l.2 v)

theorem quarticCellLabelAccept_iff (a : IntegralContent K) (v : FinitePrime K) (c n : ℕ)
    (hc : n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ c)
    (hcong : ∀ p q : LocalIntegers v × LocalIntegers v, localPairCongruent v n p q →
      (p ∈ cellLocalEvent R H Γ i.1 i.2.1 v ↔ q ∈ cellLocalEvent R H Γ i.1 i.2.1 v))
    {x : Fin 5 → LocalIntegers v} {p : LocalIntegers v × LocalIntegers v}
    (hx : quarticDeltaStarData.eval x ≠ 0) (hp : quarticConductorPair a v x p) :
    quarticCellLabelAccept R H Γ i a v c (quarticConductorLabel v c x) ↔
      p ∈ cellLocalEvent R H Γ i.1 i.2.1 v := by
  refine ⟨?_, fun h => ⟨x,p,hx,hp,rfl,rfl,h⟩⟩
  rintro ⟨y,q,_,hq,_,hr,h⟩
  have hxy : localVectorCongruent v x y (c*(1+localNatOrder v (quarticDeltaStarData.eval x))) :=
    fun j => Ideal.Quotient.eq.mp (congrFun hr.symm j)
  have hm : c ≤ c*(1+localNatOrder v (quarticDeltaStarData.eval x)) := by
    simpa only [mul_one] using Nat.mul_le_mul_left c
      (Nat.le_add_right 1 (localNatOrder v (quarticDeltaStarData.eval x)))
  exact (hcong p q (quarticConductorPair_congruent a v hp hq _ n (hc.trans hm) hxy)).mpr h

theorem quarticCellLabels_precision (a : IntegralContent K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hi : twistSpecialPrimes H Γ ⊆ i.1.1) :
    ∃ c n : ℕ, quarticBodyPrecision a ≤ c ∧
      (∀ v : FinitePrime K,
        n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ c) ∧
      ∀ (v : FinitePrime K) (p q : LocalIntegers v × LocalIntegers v),
        localPairCongruent v n p q →
          (p ∈ cellLocalEvent R H Γ i.1 i.2.1 v ↔ q ∈ cellLocalEvent R H Γ i.1 i.2.1 v) := by
  obtain ⟨n, hn⟩ := quarticCellLocalEvent_uniform R H Γ i hR hi
  obtain ⟨M, hM⟩ := quarticConductorLoss_bounded a hC (localRootStability_conductor R hR) hP
  refine ⟨max (quarticBodyPrecision a) (n+M), n, le_max_left _ _, ?_, hn⟩
  intro v
  have hv := hM v
  unfold quarticConductorLoss at hv
  exact (show n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ n+M by
    omega).trans (le_max_right _ _)

theorem quarticCellLabelsAccept_full (a : IntegralContent K) (c n : ℕ)
    (hc : ∀ v : FinitePrime K,
      n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ c)
    (hcong : ∀ (v : FinitePrime K) (p q : LocalIntegers v × LocalIntegers v),
      localPairCongruent v n p q →
        (p ∈ cellLocalEvent R H Γ i.1 i.2.1 v ↔ q ∈ cellLocalEvent R H Γ i.1 i.2.1 v))
    (hi : twistSpecialPrimes H Γ ⊆ i.1.1) (S : Finset (FinitePrime K)) (hS : i.1.1 ⊆ S)
    (y : AdelicVectors K 5) (hy : quarticRecordGood y) (p : FiniteLocalSpace K)
    (hp : ∀ v, p v ∈ localGoodPair v)
    (he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p) :
    quarticCellLabelsAccept R H Γ i a c
      (quarticBodyLabels c y (S ∪ quarticDeltaStarData.activePrimes S y)) ↔
        p ∈ cellFiniteEvent R H Γ i := by
  have hpv (v : FinitePrime K) : quarticConductorPair a v (y v) (p v) := congrFun he v
  have hselected (v : (S ∪ quarticDeltaStarData.activePrimes S y : Finset (FinitePrime K))) :=
    quarticCellLabelAccept_iff R H Γ i a v.val c n (hc v.val) (hcong v.val) (hy.1 v.val) (hpv v.val)
  constructor
  · intro h v _
    by_cases hv : v ∈ S ∪ quarticDeltaStarData.activePrimes S y
    · exact (hselected ⟨v,hv⟩).mp (h ⟨v,hv⟩)
    have hS' : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
    have hdisc : localNatOrder v (quarticDeltaStarData.eval (y v)) < 2 := by
      by_contra! h
      exact hv (Finset.mem_union_right _ ((quarticDeltaStarData.activePrimes_mem S y hy.2 v).mpr
        ⟨(localResidueIdeal_iff v 2 _).mpr (.inr h),hS'⟩))
    have hν := quarticConductorPair_order a v (hpv v) (hy.1 v) (hp v)
    rw [cellLocalEvent_outside R H Γ i hi v (fun ht => hS' (hS ht))]
    change localDiscriminant v (p v) ∉ localResidueIdeal v 2
    rw [localResidueIdeal_iff,not_or,not_le]
    exact ⟨localDisc_nonzero v (p v) (hp v).2, by omega⟩
  · intro h v
    exact (hselected v).mpr (h v.val (mem_univ _))

end SelmerRank.QuarticPoint
