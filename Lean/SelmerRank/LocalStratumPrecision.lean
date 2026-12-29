import SelmerRank.LocalDensityStability

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def extendedQuotientTail (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ (localForm v p = 0 ∨ j ≤ localQuotientOrder hC v p)}

theorem extendedQuotientTail_zero (hC : LocalConductorInput K) (v : FinitePrime K) :
    extendedQuotientTail hC v 0 = {p | localPrimitive v p} := by ext p; simp [extendedQuotientTail]

theorem extendedQuotientTail_sdiff (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    extendedQuotientTail hC v j \ extendedQuotientTail hC v (j+1) = localQuotientStratum hC v j := by
  ext p
  simp only [Set.mem_sdiff,extendedQuotientTail,Set.mem_ofPred_eq,localQuotientStratum]
  by_cases hp : localPrimitive v p
  · by_cases h : localForm v p = 0
    · simp [hp,h]
    · simp [hp,h]
      omega
  · simp [hp]

theorem tameExtendedTail_test (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) (hj : 1 ≤ j)
    (p : LocalIntegers v × LocalIntegers v) :
    p ∈ extendedQuotientTail hC v j ↔ localPrimitive v p ∧
      (if p.1 ∈ localResidueIdeal v 1 then
        localForm v p ∈ localResidueIdeal v (j+2)
      else localForm v p ∈ localResidueIdeal v (j+1)) := by
  by_cases hp : localPrimitive v p
  · by_cases hz : localForm v p = 0
    · simp [extendedQuotientTail,hp,hz]
    · have he : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
        obtain ⟨_,_,h16⟩ := tameInvariant_unit v hv
        apply residueThreshold_injective
        rw [← localNatOrder_val v _ hz,← localNatOrder_val v _ (localDisc_nonzero v p hz)]
        change localValuation v (-(16:LocalField v)*(localForm v p:LocalField v)) = _
        rw [map_mul,h16,one_mul]
      have hf := localConductor_tame_primitive hC v p hv hp hz
      simp only [extendedQuotientTail,Set.mem_ofPred_eq,hp,true_and,hz,false_or,localQuotientOrder,he,hf]
      by_cases hF : localForm v p ∈ localResidueIdeal v 1
      · rw [ite_eq_left hF]
        by_cases hA : p.1 ∈ localResidueIdeal v 1
        · rw [ite_eq_left hA,ite_eq_left hA,localResidueIdeal_iff]
          simp only [hz,false_or]
          omega
        · rw [ite_eq_right hA,ite_eq_right hA,localResidueIdeal_iff]
          simp only [hz,false_or]
          omega
      · have hF' : localNatOrder v (localForm v p) = 0 := by
          rw [localResidueIdeal_iff,not_or,not_le] at hF
          omega
        simp [hF,hF',localResidueIdeal_iff,hz,show j ≠ 0 by omega,show ¬ j+1 ≤ 0 by omega,show ¬ j+2 ≤ 0 by omega]
  · simp [extendedQuotientTail,hp]

theorem tameExtendedTail_congruent_of_le (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j n : ℕ) (hn : 6 ≤ n) (hj' : j+2 ≤ n)
    (p q : LocalIntegers v × LocalIntegers v)
    (h : localPairCongruent v n p q) :
    p ∈ extendedQuotientTail hC v j ↔ q ∈ extendedQuotientTail hC v j := by
  by_cases hj : j = 0
  · rw [hj,extendedQuotientTail_zero]
    exact localPrimitive_congruent hn h
  · rw [tameExtendedTail_test hC v hv j (by omega),tameExtendedTail_test hC v hv j (by omega),
      localPrimitive_congruent hn h]
    have hA := localResidueIdeal_congruent (show 1 ≤ n by omega) h.1
    have hF₁ := localResidueIdeal_congruent (show j+1 ≤ n by omega) (localForm_congruent h)
    have hF₂ := localResidueIdeal_congruent hj' (localForm_congruent h)
    simp only [hA,hF₁,hF₂]

theorem tameExtendedTail_congruent (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ)
    (p q : LocalIntegers v × LocalIntegers v)
    (h : localPairCongruent v (j+6) p q) :
    p ∈ extendedQuotientTail hC v j ↔ q ∈ extendedQuotientTail hC v j :=
  tameExtendedTail_congruent_of_le hC v hv j (j+6) (by omega) (by omega) p q h

theorem tameStratum_congruent (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) (p q : LocalIntegers v × LocalIntegers v)
    (h : localPairCongruent v (j+6) p q) :
    p ∈ localQuotientStratum hC v j ↔ q ∈ localQuotientStratum hC v j := by
  rw [← extendedQuotientTail_sdiff,Set.mem_sdiff,Set.mem_sdiff,
    tameExtendedTail_congruent hC v hv j p q h,
    tameExtendedTail_congruent_of_le hC v hv (j+1) (j+6) (by omega) (by omega) p q h]

end SelmerRank
