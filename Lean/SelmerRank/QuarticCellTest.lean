import SelmerRank.QuarticCellRational
import SelmerRank.QuarticBodyHaarMain

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (a : IntegralContent K)

def quarticCellPrimeSet : QuarticRecordPrimeSet a :=
  ⟨quarticWeightExceptionalPlaces a ∪ i.1.1, Finset.subset_union_left⟩

def quarticCellWeight (c : ℕ) (l : QuarticBodyLabels K c) : ℝ :=
  ind (quarticCellLabelsAccept R H Γ i a c l)

theorem quarticCellWeight_abs (c : ℕ) (l : QuarticBodyLabels K c) :
    |quarticCellWeight R H Γ i a c l| ≤ 1 := by
  unfold quarticCellWeight ind
  split <;> norm_num

variable (c n : ℕ)
    (hc : ∀ v : FinitePrime K,
      n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ c)
    (hcong : ∀ (v : FinitePrime K) (p q : LocalIntegers v × LocalIntegers v),
      localPairCongruent v n p q →
        (p ∈ cellLocalEvent R H Γ i.1 i.2.1 v ↔ q ∈ cellLocalEvent R H Γ i.1 i.2.1 v))
    (hi : twistSpecialPrimes H Γ ⊆ i.1.1)

include hc hcong hi
theorem quarticCellWeight_normalized (y : AdelicVectors K 5) (hy : quarticRecordGood y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast p) :
    quarticCellWeight R H Γ i a c (bodyFullLabel a c y (quarticCellPrimeSet H Γ i a)) =
      ind (p ∈ cellFiniteEvent R H Γ i) := by
  simp only [quarticCellWeight,bodyFullLabel,quarticCellPrimeSet]
  rw [quarticCellLabelsAccept_full R H Γ i a c n hc hcong hi
    (quarticWeightExceptionalPlaces a ∪ i.1.1) Finset.subset_union_right y hy p hp he]

theorem quarticBodyTestMatches_cell (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    quarticBodyTestMatches a c (quarticCellCutGraph H Γ i) (quarticCellWeight R H Γ i a c)
      (fun _ => quarticCellParameter H Γ i a X) hC X (fun E => ind (actualCellInside R H Γ i X E))
      Z hZ q g (quarticCellPrimeSet H Γ i a) := by
  intro x hx hw _ hn
  let p := quarticNormalizedPair x.val hn
  let y := quarticBodyVector q x
  have hct := (quarticBodyVector_weight_ne_zero q x a hn hw).1
  let r := quarticExactContentLocalPair a p hct
  have he : quarticNormalizeFinitePair a (quarticFinitePairMap y) = quarticFinitePairCast r := by
    rw [show quarticFinitePairMap y = quarticPairCompletion p from
      funext (quarticConductorPair_finiteMap q x hn)]
    exact quarticNormalizeFinitePair_rational a p hct
  have hp (v : FinitePrime K) : r v ∈ localGoodPair v := by
    have hs := (quarticExactContentLocalPair_stratum hC a p hct v _).mpr rfl
    exact ⟨hs.1,hs.2.1⟩
  obtain ⟨σ,b,hs⟩ := (quarticBodyPoints_mem a Z hZ q g x).mp hx
  have hpair : quarticBodyPair x.val = archPairOf p := rfl
  have hareg := ((quarticBodyLabel_iff σ b a Z hZ g x.val).mp hs).choose.1.1
  rw [hpair] at hareg
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hreg : regularClass (pairClass p) = true := by
    refine pair_regular p ?_ ?_
    · intro hz
      have h := (hareg v).1
      simp [archPairOf,hz] at h
    · intro hz
      have h := (hareg v).2.1
      simp [archPairOf,hz] at h
  have h := quarticCellWeight_normalized R H Γ i a c n hc hcong hi y
    (quarticBodyVector_record q x hn) r hp he
  change (if ∃ w, quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,quarticBodyPair x.val),w)
    then quarticCellWeight R H Γ i a c (bodyFullLabel a c y (quarticCellPrimeSet H Γ i a))
    else 0) = _
  rw [h, hpair]
  have hproj : (∃ w, quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),w)) ↔
      quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0) := by
    simp only [quarticCellCutGraph, exists_const]
  rw [hproj]
  have hinside := quarticCellCutGraph_rational R H Γ i a p hct hreg X hX
  by_cases hE : actualCellInside R H Γ i X (pairClass p)
  · obtain ⟨hf,hg⟩ := hinside.mpr hE
    have hcut : ((actualConductorData hC).candidateNorm (pairClass p):ℝ) < X := by
      have hd := hE.2.2.2.1
      rw [(cellRadialEndpoints_spec H Γ i).2.2.2] at hd
      apply (div_lt_one hX).mp
      exact hd.2.trans_le (cellRadialEndpoints_spec H Γ i).2.2.1
    have hf' : r ∈ cellFiniteEvent R H Γ i := hf
    simp [ind,hf',hg,hE,hcut,p]
  · by_cases hf : r ∈ cellFiniteEvent R H Γ i
    · have hg : ¬ quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0) :=
        fun h => hE (hinside.mp ⟨hf,h⟩)
      simp [ind,hg,hE,p]
    · simp [ind,hf,hE,p]

end SelmerRank.QuarticPoint
