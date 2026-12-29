import SelmerRank.RootTestPrecision
import SelmerRank.PairResidueTuple

set_option autoImplicit false
noncomputable section
open NumberField WeierstrassCurve MeasureTheory Set
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def localGoodPair (v : FinitePrime K) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ localForm v p ≠ 0}

theorem localDiscBoundRegion_iff (v : FinitePrime K) (L : ℕ)
    (p : LocalIntegers v × LocalIntegers v) :
    p ∈ localDiscBoundRegion v L ↔ p ∈ localGoodPair v ∧ localNatOrder v (localDiscriminant v p) ≤ L := by
  constructor
  · intro hp
    have hh := (localResidueIdeal_iff v _ _).not.mp hp.2
    refine ⟨⟨hp.1,localDiscBoundRegion_nonsingular v L p hp⟩,?_⟩
    omega
  · rintro ⟨hp,hl⟩
    refine ⟨hp.1,?_⟩
    rw [localResidueIdeal_iff]
    push Not
    exact ⟨localDisc_nonzero v p hp.2,by omega⟩

theorem localGoodPair_eq_iUnion (v : FinitePrime K) :
    localGoodPair v = ⋃ L : ℕ, localDiscBoundRegion v L := by
  ext p
  simp only [mem_iUnion,localDiscBoundRegion_iff]
  exact ⟨fun h => ⟨_,h,le_rfl⟩,fun ⟨_,h,_⟩ => h⟩

theorem localGoodPair_measurable (v : FinitePrime K) : MeasurableSet (localGoodPair v) := by
  rw [localGoodPair_eq_iUnion]
  exact MeasurableSet.iUnion (fun L => (localDiscBoundRegion_compact v L).measurableSet)

theorem localDiscOrder_uniform (v : FinitePrime K) (L : ℕ)
    (p q : LocalIntegers v × LocalIntegers v) (hp : p ∈ localDiscBoundRegion v L)
    (h : localPairCongruent v (L+1) p q) :
    localNatOrder v (localDiscriminant v p) = localNatOrder v (localDiscriminant v q) := by
  have hp' := (localDiscBoundRegion_iff v L p).mp hp
  let d := localNatOrder v (localDiscriminant v p)
  have hdp : localDiscriminant v p ∈ localOrderLevel v d :=
    (localOrderLevel_mem v d _).mpr ⟨localDisc_nonzero v p hp'.1.2,rfl⟩
  exact ((localOrderLevel_mem v d _).mp ((localOrderLevel_congruent
    (Nat.succ_le_succ hp'.2) (localDiscriminant_congruent h)).mp hdp)).2.symm

theorem localGood_fiber_measurable {D : Type} (v : FinitePrime K)
    (f : LocalIntegers v × LocalIntegers v → D) (d : D)
    (h : ∀ L : ℕ, ∃ n : ℕ, ∀ p ∈ localDiscBoundRegion v L, ∀ q ∈ localDiscBoundRegion v L,
      localPairCongruent v n p q → f p = f q) :
    MeasurableSet {p ∈ localGoodPair v | f p = d} := by
  have he : {p ∈ localGoodPair v | f p = d} =
      ⋃ L : ℕ, {p ∈ localDiscBoundRegion v L | f p = d} := by
    ext p
    rw [mem_iUnion]
    simp only [mem_ofPred_eq,localDiscBoundRegion_iff]
    exact ⟨fun ⟨hp,hf⟩ => ⟨_,⟨hp,le_rfl⟩,hf⟩,fun ⟨_,⟨hp,_⟩,hf⟩ => ⟨hp,hf⟩⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro L
  obtain ⟨n,hn⟩ := h L
  let := localResidueQuotient_finite v n
  let R : Set (LocalResiduePair v n) := localPairResidue v n '' {p ∈ localDiscBoundRegion v L | f p = d}
  have hh : {p ∈ localDiscBoundRegion v L | f p = d} =
      localDiscBoundRegion v L ∩ (localPairResidue v n ⁻¹' R) := by
    ext p
    constructor
    · rintro ⟨hp,hf⟩
      exact ⟨hp,p,⟨hp,hf⟩,rfl⟩
    · rintro ⟨hp,q,⟨hq,hf⟩,he⟩
      exact ⟨hp,(hn p hp q hq ((localPairCongruent_iff v n p q).mpr he.symm)).trans hf⟩
  rw [hh]
  apply (localDiscBoundRegion_compact v L).measurableSet.inter
  rw [show R = ⋃ r : R, {r.val} by ext r; simp,preimage_iUnion]
  exact MeasurableSet.iUnion fun r => localPairResidue_fiber_measurable v n r.val

def localDiscConductorData (hC : LocalConductorInput K) (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v) : ℕ × ℕ :=
  (localNatOrder v (localDiscriminant v p), localConductorExponent v hC (localEquation v p))

theorem localDiscConductorData_uniform (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (v : FinitePrime K) (L : ℕ) :
    ∃ n : ℕ, ∀ p ∈ localDiscBoundRegion v L, ∀ q ∈ localDiscBoundRegion v L,
      localPairCongruent v n p q → localDiscConductorData hC v p = localDiscConductorData hC v q := by
  obtain ⟨n,hn⟩ := localConductorStability_uniform hC hS v L
  refine ⟨max n (L+1),?_⟩
  intro p hp q hq hh
  exact Prod.ext (localDiscOrder_uniform v L p q hp (localPairCongruent_mono (le_max_right _ _) hh))
    (hn p hp q hq (localPairCongruent_mono (le_max_left _ _) hh))

theorem localDiscConductor_fiber_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (v : FinitePrime K) (d : ℕ × ℕ) :
    MeasurableSet {p ∈ localGoodPair v | localDiscConductorData hC v p = d} :=
  localGood_fiber_measurable v _ d (localDiscConductorData_uniform hC hS v)

theorem localRootTest_fiber_measurable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (v : FinitePrime K) (d : Kˣ)
    (b : ℕ × ℕ × ZMod 2 × ZMod 2 × ZMod 2) :
    MeasurableSet {p ∈ localGoodPair v | localRootTestData R v d p = b} :=
  localGood_fiber_measurable v _ b (localRootTest_uniform R H hR v d)

theorem localDiscConductorData_representative (hC : LocalConductorInput K) (v : FinitePrime K)
    (p : Pair K) (hp : contentOrder v p = 0) :
    localDiscConductorData hC v (integralLocalPair v p (by omega)) =
      ((primitiveDisc v (pairClass p)).toNat,(actualConductorData hC).exponent (pairClass p) v) := by
  unfold localDiscConductorData
  apply Prod.ext
  · have hdisc : (localNatOrder v (localDiscriminant v (integralLocalPair v p (by omega))):ℤ) =
        primitiveDisc v (pairClass p) := by
      rw [← completionOrder_localNatOrder v _ (localDisc_nonzero v _ (integralLocalPair_nonsingular v p _)),
        ← localEquation_disc,integralLocalPair_equation]
      change completionOrder v (((shortCurve p).map (algebraMap K (LocalField v))).Δ) =
        ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p
      rw [map_Δ,completionOrder_algebraMap v (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero),
        show (shortCurve p).Δ = ((shortCurve p).Δ':K) from rfl,coeffOrder_unit,hp,mul_zero,sub_zero]
    omega
  · rw [integralLocalPair_equation]
    exact (actualConductor_representative v hC _ p rfl).symm

end SelmerRank
