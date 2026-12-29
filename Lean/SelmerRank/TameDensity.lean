import SelmerRank.LocalOrdersDensity

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localOrderLevel (v : FinitePrime K) (n : ℕ) : Set (LocalIntegers v) :=
  (localResidueIdeal v n : Set (LocalIntegers v)) \ localResidueIdeal v (n+1)

theorem localOrderLevel_mem (v : FinitePrime K) (n : ℕ) (a : LocalIntegers v) :
    a ∈ localOrderLevel v n ↔ a ≠ 0 ∧ localNatOrder v a = n := by
  simp only [localOrderLevel,Set.mem_sdiff,SetLike.mem_coe,localResidueIdeal_iff]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]
    omega

theorem localOrderLevel_measurable (v : FinitePrime K) (n : ℕ) :
    MeasurableSet (localOrderLevel v n) :=
  (localResidueIdeal_open v n).measurableSet.diff (localResidueIdeal_open v (n+1)).measurableSet

def tameUnitTail (v : FinitePrime K) (j : ℕ) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | p.1 ∈ localOrderLevel v 0 ∧ localForm v p ∈ localResidueIdeal v (j+1)}

def tameAdditiveTail (v : FinitePrime K) (j : ℕ) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | p.1 ∈ localResidueIdeal v 1 ∧ localPrimitive v p ∧
    localForm v p ∈ localResidueIdeal v (j+2)}

theorem tameUnitTail_measurable (v : FinitePrime K) (j : ℕ) :
    MeasurableSet (tameUnitTail v j) :=
  ((localOrderLevel_measurable v 0).preimage measurable_fst).inter
    ((localResidueIdeal_open v (j+1)).measurableSet.preimage (localForm_continuous v).measurable)

theorem tameUnitTail_mass (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    (localPairHaar v).real (tameUnitTail v j) ≤ 2 / primeNorm v^(j+1) := by
  obtain ⟨h2,_,h27⟩ := localTame_constants v hv
  have h := localVerticalMass_le v (tameUnitTail_measurable v j) MeasurableSet.univ
    (2 / primeNorm v^(j+1)) (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
    (fun _ _ => Set.mem_univ _) (by
      intro a _
      have hq := quadraticFiber_mass_le v (j+1) 0 0 (4*a^3) 27
        (by change localValuation v (27:LocalField v) = residueThreshold 0; simpa [residueThreshold] using h27) (Prod.mk a ⁻¹' tameUnitTail v j)
        (by
          intro b hb
          change (a ∈ localOrderLevel v 0 ∧ localForm v (a,b) ∈ localResidueIdeal v (j+1)) at hb
          obtain ⟨ha,ha0⟩ := (localOrderLevel_mem v 0 a).mp hb.1
          have hb0 : b ≠ 0 ∧ localNatOrder v b = 0 := by
            rcases tameForm_split v hv (a,b) (j+1) hb.2 with h|h
            · have hh := (localResidueIdeal_iff v ((j+1+2)/3) a).mp h.1
              rcases hh with h|h
              · exact (ha h).elim
              · omega
            · change a ≠ 0 ∧ b ≠ 0 ∧ 3*localNatOrder v a = 2*localNatOrder v b ∧ _ at h
              exact ⟨h.2.1,by omega⟩
          refine ⟨?_,hb.2⟩
          rw [map_mul,h2,one_mul,localNatOrder_val v b hb0.1,hb0.2])
      simpa using hq)
  simpa [probReal_univ] using h

def tameCancellationRegion (v : FinitePrime K) (m : ℕ) :
    Set (LocalIntegers v × LocalIntegers v) :=
  {p | 6 < m ∧ p.1 ∈ localOrderLevel v 2 ∧ p.2 ∈ localOrderLevel v 3 ∧
    localForm v p ∈ localResidueIdeal v m}

theorem tameCancellationRegion_measurable (v : FinitePrime K) (m : ℕ) :
    MeasurableSet (tameCancellationRegion v m) := by
  by_cases hm : 6 < m
  · simp only [tameCancellationRegion,hm,true_and]
    exact ((localOrderLevel_measurable v 2).preimage measurable_fst).inter
      (((localOrderLevel_measurable v 3).preimage measurable_snd).inter
        ((localResidueIdeal_open v m).measurableSet.preimage (localForm_continuous v).measurable))
  · simp [tameCancellationRegion,hm]

theorem tameCancellationRegion_mass (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    (localPairHaar v).real (tameCancellationRegion v (j+2)) ≤ 2 / primeNorm v^(j+1) := by
  by_cases hm : 6 < j+2
  · obtain ⟨h2,_,h27⟩ := localTame_constants v hv
    have h := localVerticalMass_le v (tameCancellationRegion_measurable v (j+2))
      (localResidueIdeal_open v 2).measurableSet
      (2 / primeNorm v^(j+2-3)) (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
      (fun p hp => hp.2.1.1) (by
        intro a _
        have hq := quadraticFiber_mass_le v (j+2) 0 3 (4*a^3) 27
          (by change localValuation v (27:LocalField v) = residueThreshold 0; simpa [residueThreshold] using h27) (Prod.mk a ⁻¹' tameCancellationRegion v (j+2))
          (by
            intro b hb
            change (6 < j+2 ∧ a ∈ localOrderLevel v 2 ∧ b ∈ localOrderLevel v 3 ∧
              localForm v (a,b) ∈ localResidueIdeal v (j+2)) at hb
            obtain ⟨hb0,hb3⟩ := (localOrderLevel_mem v 3 b).mp hb.2.2.1
            refine ⟨?_,hb.2.2.2⟩
            rw [map_mul,h2,one_mul,localNatOrder_val v b hb0,hb3])
        simpa using hq)
    rw [localResidueIdeal_mass,← mul_div_mul_comm,one_mul,← pow_add,
      show 2+(j+2-3) = j+1 by omega] at h
    exact h
  · simp [tameCancellationRegion,hm]
    exact div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _)

def tameDeepRegion (v : FinitePrime K) (m : ℕ) :
    Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ p.1 ∈ localResidueIdeal v ((m+2)/3) ∧
    p.2 ∈ localResidueIdeal v ((m+1)/2)}

theorem tameDeepRegion_mass (v : FinitePrime K) (j : ℕ) (hj : 1 ≤ j) :
    (localPairHaar v).real (tameDeepRegion v (j+2)) ≤ 1 / primeNorm v^(j+1) := by
  by_cases hm : j+2 ≤ 10
  · refine (measureReal_mono (show tameDeepRegion v (j+2) ⊆
        (localResidueIdeal v ((j+2+2)/3) : Set (LocalIntegers v)) ×ˢ
          (localResidueIdeal v ((j+2+1)/2) : Set (LocalIntegers v)) from fun _ h => h.2)).trans ?_
    rw [localRectangle_mass]
    apply div_le_div_of_nonneg_left (by norm_num) (pow_pos (primeNorm_pos v) _)
    exact pow_le_pow_right₀ (primeNorm_one_le v) (by omega)
  · have he : tameDeepRegion v (j+2) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h4 : 4 ≤ (j+2+2)/3 := by omega
      have h6 : 6 ≤ (j+2+1)/2 := by omega
      exact hp.1.elim (fun h => h (localResidueIdeal_mono v h4 hp.2.1))
        (fun h => h (localResidueIdeal_mono v h6 hp.2.2))
    rw [he]
    simp
    exact pow_nonneg (primeNorm_pos v).le _

theorem tameAdditiveTail_subset (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    tameAdditiveTail v j ⊆ tameDeepRegion v (j+2) ∪ tameCancellationRegion v (j+2) := by
  intro p hp
  rcases tameForm_split v hv p (j+2) hp.2.2 with h|h
  · exact Or.inl ⟨hp.2.1,h⟩
  · have ha := (localResidueIdeal_iff v 1 p.1).mp hp.1
    have ha' := ha.resolve_left h.1
    have hprim : localNatOrder v p.1 < 4 ∨ localNatOrder v p.2 < 6 := by
      rcases hp.2.1 with hA|hB
      · left
        by_contra! hn
        exact hA ((localResidueIdeal_iff v 4 _).mpr (Or.inr hn))
      · right
        by_contra! hn
        exact hB ((localResidueIdeal_iff v 6 _).mpr (Or.inr hn))
    have he : localNatOrder v p.1 = 2 ∧ localNatOrder v p.2 = 3 := by omega
    exact Or.inr ⟨by omega,(localOrderLevel_mem v 2 _).mpr ⟨h.1,he.1⟩,
      (localOrderLevel_mem v 3 _).mpr ⟨h.2.1,he.2⟩,hp.2.2⟩

theorem tameAdditiveTail_mass (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (j : ℕ) (hj : 1 ≤ j) :
    (localPairHaar v).real (tameAdditiveTail v j) ≤ 3 / primeNorm v^(j+1) := by
  refine (measureReal_mono (tameAdditiveTail_subset v hv j)).trans
    ((measureReal_union_le _ _).trans ?_)
  have h := add_le_add (tameDeepRegion_mass v j hj) (tameCancellationRegion_mass v hv j)
  exact h.trans_eq (by ring)

theorem tameTail_mass (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (j : ℕ) (hj : 1 ≤ j) :
    (localPairHaar v).real (tameUnitTail v j ∪ tameAdditiveTail v j) ≤
      5 / primeNorm v^(j+1) := by
  refine (measureReal_union_le _ _).trans ?_
  exact (add_le_add (tameUnitTail_mass v hv j) (tameAdditiveTail_mass v hv j hj)).trans_eq (by ring)

end SelmerRank
