import SelmerRank.LocalCongruence

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal Function

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- DDL Proposition 3.3 on the actual local short equation, in the
residue-ball neighborhood basis. -/
def LocalConductorStability (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v),
    localForm v p ≠ 0 →
    ∃ n : ℕ, ∀ q, localPairCongruent v n p q →
      localForm v q ≠ 0 ∧
        localConductorExponent v hC (localEquation v p) =
          localConductorExponent v hC (localEquation v q)

theorem localConductorStability_uniform (hC : LocalConductorInput K)
    (hs : LocalConductorStability hC) (v : FinitePrime K) (L : ℕ) :
    ∃ n, ∀ p ∈ localDiscBoundRegion v L, ∀ q ∈ localDiscBoundRegion v L,
      localPairCongruent v n p q →
      localConductorExponent v hC (localEquation v p) =
        localConductorExponent v hC (localEquation v q) := by
  apply uniformLocalCongruence v _ (localDiscBoundRegion_compact v L)
  intro p hp
  obtain ⟨n,hn⟩ := hs v p (localDiscBoundRegion_nonsingular v L p hp)
  exact ⟨n,fun q _ hq => (hn q hq).2⟩

theorem localOrderLevel_congruent {v : FinitePrime K} {m n : ℕ}
    {a b : LocalIntegers v} (hm : n+1 ≤ m) (h : a-b ∈ localResidueIdeal v m) :
    a ∈ localOrderLevel v n ↔ b ∈ localOrderLevel v n := by
  unfold localOrderLevel
  rw [Set.mem_sdiff,Set.mem_sdiff,SetLike.mem_coe,SetLike.mem_coe,SetLike.mem_coe,SetLike.mem_coe,
    localResidueIdeal_congruent (show n ≤ m by omega) h,localResidueIdeal_congruent hm h]

theorem localQuotientStratum_open (hC : LocalConductorInput K) (hs : LocalConductorStability hC)
    (v : FinitePrime K) (j : ℕ) : IsOpen (localQuotientStratum hC v j) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨n,hn⟩ := hs v p hp.2.1
  let d := localNatOrder v (localDiscriminant v p)
  let m := max 6 (max n (d+1))
  let U := {q | localPairCongruent v m q p}
  have hU : U ∈ 𝓝 p := (localPairCongruence_open v m p).mem_nhds (localPairCongruent_refl v m p)
  apply Filter.mem_of_superset hU
  intro q hq
  have hc : localPairCongruent v m p q := localPairCongruent_symm hq
  have hnm : n ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d+1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hqn,hf⟩ := hn q (localPairCongruent_mono hnm hc)
  have hdp : localDiscriminant v p ∈ localOrderLevel v d :=
    (localOrderLevel_mem v d _).mpr ⟨localDisc_nonzero v p hp.2.1,rfl⟩
  have hqD := (localOrderLevel_congruent hd (localDiscriminant_congruent hc)).mp hdp
  have hqD' := ((localOrderLevel_mem v d _).mp hqD).2
  refine ⟨(localPrimitive_congruent (le_max_left _ _) hc).mp hp.1,hqn,?_⟩
  have he := hp.2.2
  change localQuotientOrder hC v q = j
  unfold localQuotientOrder at he ⊢
  rw [hqD',← hf]
  exact he

theorem localQuotientStratum_measurable (hC : LocalConductorInput K) (hs : LocalConductorStability hC)
    (v : FinitePrime K) (j : ℕ) : MeasurableSet (localQuotientStratum hC v j) :=
  (localQuotientStratum_open hC hs v j).measurableSet

theorem localQuotientTail_iUnion (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    localQuotientTail hC v j = ⋃ i : ℕ, localQuotientStratum hC v (j+i) := by
  ext p
  constructor
  · intro hp
    have hj := hp.2.2
    exact Set.mem_iUnion.mpr ⟨localQuotientOrder hC v p-j,hp.1,hp.2.1,by omega⟩
  · intro hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact ⟨hi.1,hi.2.1,by rw [hi.2.2]; omega⟩

theorem localQuotientStratum_disjoint (hC : LocalConductorInput K) (v : FinitePrime K) :
    Pairwise (Disjoint on localQuotientStratum hC v) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.2.symm.trans hj.2.2)

def localDensity (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) : ℝ :=
  (localPairHaar v).real (localQuotientStratum hC v j)

theorem localDensity_nonneg (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    0 ≤ localDensity hC v j := measureReal_nonneg

theorem localDensity_tail_hasSum (hC : LocalConductorInput K) (hs : LocalConductorStability hC)
    (v : FinitePrime K) (j : ℕ) :
    HasSum (fun i => localDensity hC v (j+i)) ((localPairHaar v).real (localQuotientTail hC v j)) := by
  have hd : Pairwise (Disjoint on fun i : ℕ => localQuotientStratum hC v (j+i)) :=
    fun i k hik => localQuotientStratum_disjoint hC v (by omega : j+i ≠ j+k)
  have he := measure_iUnion (μ := localPairHaar v) hd (fun i => localQuotientStratum_measurable hC hs v (j+i))
  rw [← localQuotientTail_iUnion hC v j] at he
  have hn : (∑' i : ℕ, localPairHaar v (localQuotientStratum hC v (j+i))) ≠ ⊤ := by
    rw [← he]
    exact measure_ne_top _ _
  have hh := ENNReal.hasSum_toReal hn
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),← he] at hh
  exact hh

theorem localDensity_hasSum (hC : LocalConductorInput K) (hs : LocalConductorStability hC)
    (v : FinitePrime K) :
    HasSum (localDensity hC v) (1 - 1 / primeNorm v^10) := by
  have hh := localDensity_tail_hasSum hC hs v 0
  simp only [zero_add] at hh
  have he : localQuotientTail hC v 0 = {p | localPrimitive v p} \ {p | localForm v p = 0} := by
    ext p
    simp [localQuotientTail]
  rw [he,measureReal_sdiff_null (show (localPairHaar v).real {p | localForm v p = 0} = 0 from
    by rw [Measure.real_def,localForm_zero_null,ENNReal.toReal_zero]),localPrimitive_mass] at hh
  exact hh

theorem localDensity_le_tail (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    localDensity hC v j ≤ (localPairHaar v).real (localQuotientTail hC v j) :=
  measureReal_mono (fun _ h => ⟨h.1,h.2.1,le_of_eq h.2.2.symm⟩)

end SelmerRank
