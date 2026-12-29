import SelmerRank.WildPrecisionArithmetic

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem uniformPrimitiveConductorPrecision (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (v : FinitePrime K) :
    ∃ n : ℕ, ∀ p q : LocalIntegers v × LocalIntegers v,
      localPrimitive v p → localPrimitive v q →
      localForm v p ≠ 0 → localForm v q ≠ 0 →
      localPairCongruent v n p q →
      localConductorExponent v hC (localEquation v p) =
        localConductorExponent v hC (localEquation v q) := by
  let L := highDiscThreshold v
  have hL : 0 < L := by unfold L highDiscThreshold; omega
  obtain ⟨n₀,hn₀⟩ := localConductorStability_uniform hC hS v (L-1)
  let n := max n₀ (max L (wildDepthBound v+2*localNatOrder v 2+1))
  refine ⟨n,?_⟩
  intro p q hp hq hnp hnq hc
  by_cases hd : localDiscriminant v p ∈ localResidueIdeal v L
  · exact high_disc_conductor_stable hC hP v p q n (le_max_right _ _) hp hq hnp hnq hd hc
  · have he : localDiscriminant v q ∉ localResidueIdeal v L :=
      fun h => hd ((localResidueIdeal_congruent ((le_max_left _ _).trans (le_max_right _ _))
        (localDiscriminant_congruent hc)).mpr h)
    have hL' : L-1+1 = L := by omega
    apply hn₀ p ⟨hp,by simpa only [hL'] using hd⟩ q ⟨hq,by simpa only [hL'] using he⟩
    exact localPairCongruent_mono (le_max_left _ _) hc

theorem extendedQuotientTail_congruent_of_precision (hC : LocalConductorInput K)
    (v : FinitePrime K) (n₀ : ℕ)
    (hf : ∀ p q : LocalIntegers v × LocalIntegers v, localPrimitive v p → localPrimitive v q →
      localForm v p ≠ 0 → localForm v q ≠ 0 → localPairCongruent v n₀ p q →
      localConductorExponent v hC (localEquation v p) = localConductorExponent v hC (localEquation v q))
    (j n : ℕ) (hn : max 6 n₀ ≤ n) (hn' : j+localConductorBound v ≤ n)
    (p q : LocalIntegers v × LocalIntegers v) (hc : localPairCongruent v n p q) :
    p ∈ extendedQuotientTail hC v j ↔ q ∈ extendedQuotientTail hC v j := by
  by_cases hj : j = 0
  · rw [hj,extendedQuotientTail_zero]
    exact localPrimitive_congruent ((le_max_left _ _).trans hn) hc
  · have hforward : ∀ p q : LocalIntegers v × LocalIntegers v,
        localPairCongruent v n p q → p ∈ extendedQuotientTail hC v j →
          q ∈ extendedQuotientTail hC v j := by
      intro p q hc hp
      have hq := (localPrimitive_congruent ((le_max_left _ _).trans hn) hc).mp hp.1
      refine ⟨hq,?_⟩
      by_cases hq0 : localForm v q = 0
      · exact Or.inl hq0
      · right
        have hqBound := (localConductorExponent_spec v hC (localEquation v q)
          (localEquation_nonsingular v q hq0)).2
        by_cases hp0 : localForm v p = 0
        · have hpD : localDiscriminant v p = 0 := by simp [localDiscriminant,hp0]
          have hD : localDiscriminant v q ∈ localResidueIdeal v (j+localConductorBound v) :=
            (localResidueIdeal_congruent hn' (localDiscriminant_congruent hc)).mp (by simp [hpD])
          have hh := ((localResidueIdeal_iff v _ _).mp hD).resolve_left (localDisc_nonzero v q hq0)
          unfold localQuotientOrder
          omega
        · have hpj := hp.2.resolve_left hp0
          have hpBound := (localConductorExponent_spec v hC (localEquation v p)
            (localEquation_nonsingular v p hp0)).2
          have he := hf p q hp.1 hq hp0 hq0 (localPairCongruent_mono ((le_max_right _ _).trans hn) hc)
          unfold localQuotientOrder at hpj ⊢
          have hpD : localDiscriminant v p ∈ localResidueIdeal v (j+localConductorExponent v hC (localEquation v p)) :=
            (localResidueIdeal_iff v _ _).mpr (Or.inr (by omega))
          have hqD := (localResidueIdeal_congruent (show j+localConductorExponent v hC (localEquation v p) ≤ n by omega)
            (localDiscriminant_congruent hc)).mp hpD
          have hqOrder := ((localResidueIdeal_iff v _ _).mp hqD).resolve_left (localDisc_nonzero v q hq0)
          omega
    exact ⟨hforward p q hc,hforward q p (localPairCongruent_symm hc)⟩

theorem wildStratum_uniform_precision (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) :
    ∃ c : ℕ, ∀ j (p q : LocalIntegers v × LocalIntegers v),
      localPairCongruent v (j+c) p q →
      (p ∈ extendedQuotientTail hC v j ↔ q ∈ extendedQuotientTail hC v j) ∧
      (p ∈ localQuotientStratum hC v j ↔ q ∈ localQuotientStratum hC v j) := by
  obtain ⟨n₀,hn₀⟩ := uniformPrimitiveConductorPrecision hC hS hP v
  let c := max (max 6 n₀) (localConductorBound v+1)
  refine ⟨c,?_⟩
  intro j p q hc
  have h1 := extendedQuotientTail_congruent_of_precision hC v n₀ hn₀ j (j+c)
    (by unfold c; omega) (by unfold c; omega) p q hc
  have h2 := extendedQuotientTail_congruent_of_precision hC v n₀ hn₀ (j+1) (j+c)
    (by unfold c; omega) (by unfold c; omega) p q hc
  refine ⟨h1,?_⟩
  rw [← extendedQuotientTail_sdiff,Set.mem_sdiff,Set.mem_sdiff,h1,h2]

end SelmerRank
