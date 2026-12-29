import SelmerRank.ConductorLimitLaw
import SelmerRank.ConductorInvariance

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def primitiveRepresentative (v : FinitePrime K) (E : IsoClass K) : Pair K :=
  (primitive_pair_exists v E).choose

theorem primitiveRepresentative_class (v : FinitePrime K) (E : IsoClass K) :
    Quotient.mk (scale K 2) (primitiveRepresentative v E) = E :=
  (primitive_pair_exists v E).choose_spec.1

theorem primitiveRepresentative_content (v : FinitePrime K) (E : IsoClass K) :
    contentOrder v (primitiveRepresentative v E) = 0 :=
  (primitive_pair_exists v E).choose_spec.2

def classLocalPair (v : FinitePrime K) (E : IsoClass K) : LocalIntegers v × LocalIntegers v :=
  let p := primitiveRepresentative v E
  let hp := primitiveRepresentative_content v E
  (⟨algebraMap K (LocalField v) p.val.1,
      localValuation_algebraMap_le_one v _ (primitive_pair_orders v p hp).1⟩,
    ⟨algebraMap K (LocalField v) p.val.2,
      localValuation_algebraMap_le_one v _ (primitive_pair_orders v p hp).2.1⟩)

def classFiniteData (E : IsoClass K) : FiniteLocalSpace K := fun v => classLocalPair v E

theorem classLocalPair_equation (v : FinitePrime K) (E : IsoClass K) :
    localEquation v (classLocalPair v E) =
      (shortCurve (primitiveRepresentative v E))⁄(LocalField v) := by
  ext <;> simp [localEquation,shortCurve,classLocalPair,WeierstrassCurve.baseChange]

theorem classLocalPair_primitive (v : FinitePrime K) (E : IsoClass K) :
    localPrimitive v (classLocalPair v E) := by
  let p := primitiveRepresentative v E
  obtain ⟨_,_,h⟩ := primitive_pair_orders v p (primitiveRepresentative_content v E)
  rcases h with h|h
  · left
    change ¬ localValuation v (algebraMap K (LocalField v) p.val.1) ≤ residueThreshold 4
    rw [localValuation_algebraMap_exp v h.1,residueThreshold,WithZero.exp_le_exp]
    omega
  · right
    change ¬ localValuation v (algebraMap K (LocalField v) p.val.2) ≤ residueThreshold 6
    rw [localValuation_algebraMap_exp v h.1,residueThreshold,WithZero.exp_le_exp]
    omega

theorem classLocalPair_nonsingular (v : FinitePrime K) (E : IsoClass K) :
    localForm v (classLocalPair v E) ≠ 0 := by
  intro h
  have he : (localEquation v (classLocalPair v E)).Δ = 0 := by
    rw [localEquation_disc,localDiscriminant,h,mul_zero]
    rfl
  rw [classLocalPair_equation] at he
  change ((shortCurve (primitiveRepresentative v E)).map (algebraMap K (LocalField v))).Δ = 0 at he
  rw [map_Δ] at he
  exact (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr
    (shortCurve (primitiveRepresentative v E)).Δ'.ne_zero he

theorem classLocalPair_conductor (hC : LocalConductorInput K) (v : FinitePrime K) (E : IsoClass K) :
    localConductorExponent v hC (localEquation v (classLocalPair v E)) =
      (actualConductorData hC).exponent E v := by
  rw [classLocalPair_equation]
  exact (actualConductor_representative v hC E _ (primitiveRepresentative_class v E)).symm

theorem classLocalPair_disc (v : FinitePrime K) (E : IsoClass K) :
    (localNatOrder v (localDiscriminant v (classLocalPair v E)) : ℤ) = primitiveDisc v E := by
  let p := classLocalPair v E
  have hn := localDisc_nonzero v p (classLocalPair_nonsingular v E)
  rw [← completionOrder_localNatOrder v _ hn,← localEquation_disc,classLocalPair_equation]
  let r := primitiveRepresentative v E
  change completionOrder v (((shortCurve r).map (algebraMap K (LocalField v))).Δ) = _
  rw [map_Δ,completionOrder_algebraMap v (show (shortCurve r).Δ ≠ 0 from (shortCurve r).Δ'.ne_zero),
    show (shortCurve r).Δ = ((shortCurve r).Δ':K) from rfl,coeffOrder_unit]
  have he : primitiveDisc v E = ordPrime K v (shortCurve r).Δ' - 12*contentOrder v r := by
    rw [← primitiveRepresentative_class v E]
    rfl
  rw [he,primitiveRepresentative_content,mul_zero,sub_zero]

theorem classLocalPair_quotient (hC : LocalConductorInput K) (v : FinitePrime K) (E : IsoClass K) :
    localQuotientOrder hC v (classLocalPair v E) = quotientExponent hC E v := by
  have h := localConductor_le_disc hC v _ (classLocalPair_nonsingular v E)
  unfold localQuotientOrder
  rw [classLocalPair_conductor]
  have he := quotientExponent_eq hC E v
  have hd := classLocalPair_disc v E
  have hh : (actualConductorData hC).exponent E v ≤ localNatOrder v (localDiscriminant v (classLocalPair v E)) := by
    rwa [classLocalPair_conductor] at h
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_sub hh,hd,he]

theorem classLocalPair_tameAdditive (v : FinitePrime K) (E : IsoClass K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) :
    classLocalPair v E ∈ localAdditiveRegion v ↔ v ∈ tameAdditiveSet E := by
  let p := primitiveRepresentative v E
  have hp := primitiveRepresentative_content v E
  have he : primitiveMin v E = weightedOrder v p % 12 := by
    rw [← primitiveRepresentative_class v E]
    rfl
  rw [mem_tameAdditiveSet,and_iff_right hv,he]
  have hW := primitive_pair_weightedOrder v p hp
  have ha : (classLocalPair v E).1 ∈ localResidueIdeal v 1 ↔
      p.val.1 = 0 ∨ 0 < coeffOrder v p.val.1 := by
    change localValuation v (algebraMap K (LocalField v) p.val.1) ≤ residueThreshold 1 ↔ _
    by_cases h : p.val.1 = 0
    · simp [h,residueThreshold]
    · rw [localValuation_algebraMap_exp v h,residueThreshold,WithZero.exp_le_exp]
      simp [h]
      omega
  have hb : (classLocalPair v E).2 ∈ localResidueIdeal v 1 ↔
      p.val.2 = 0 ∨ 0 < coeffOrder v p.val.2 := by
    change localValuation v (algebraMap K (LocalField v) p.val.2) ≤ residueThreshold 1 ↔ _
    by_cases h : p.val.2 = 0
    · simp [h,residueThreshold]
    · rw [localValuation_algebraMap_exp v h,residueThreshold,WithZero.exp_le_exp]
      simp [h]
      omega
  change ((classLocalPair v E).1 ∈ localResidueIdeal v 1 ∧
    (classLocalPair v E).2 ∈ localResidueIdeal v 1) ↔ _
  rw [ha,hb,Int.emod_eq_of_lt hW.1 hW.2]
  obtain ⟨ha0,hb0,_⟩ := primitive_pair_orders v p hp
  by_cases hA : p.val.1 = 0
  · have hB : p.val.2 ≠ 0 := fun h => p.property (by simp [hA,h])
    simp [weightedOrder,hA,hB]
    omega
  · by_cases hB : p.val.2 = 0
    · simp [weightedOrder,hA,hB]
      omega
    · simp [weightedOrder,hA,hB]
      omega

theorem classLimitAdditiveProduct (E : IsoClass K) :
    limitAdditiveProduct (classFiniteData E) = additiveProduct (tameAdditiveSet E) := by
  have hf : {v : FinitePrime K | classFiniteData E v ∈ localAdditiveRegion v}.Finite := by
    apply ((wildPlaces K ∪ tameAdditiveSet E).finite_toSet).subset
    intro v hv
    by_cases h : v ∈ wildPlaces K
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ h)
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ ((classLocalPair_tameAdditive v E
        (by simpa using h)).mp hv))
  rw [limitAdditiveProduct_eq _ hf]
  congr 1
  ext v
  rw [Finset.mem_filter,hf.mem_toFinset]
  change (classLocalPair v E ∈ localAdditiveRegion v ∧ v ∉ wildPlaces K) ↔ _
  by_cases hv : v ∈ wildPlaces K
  · simp only [hv,not_true_eq_false,and_false]
    exact ⟨False.elim,fun h => ((mem_tameAdditiveSet E v).mp h).1 ((mem_wildPlaces v).mp hv)⟩
  · simp only [hv,not_false_eq_true,and_true]
    exact classLocalPair_tameAdditive v E (by simpa using hv)

end SelmerRank
