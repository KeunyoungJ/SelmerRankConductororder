import SelmerRank.LocalDensityArithmetic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve MeasureTheory Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localDisc_nonzero (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hn : localForm v p ≠ 0) : localDiscriminant v p ≠ 0 :=
  fun h => localEquation_nonsingular v p hn (by rw [localEquation_disc,h]; rfl)

theorem completionOrder_localNatOrder (v : FinitePrime K) (a : LocalIntegers v)
    (ha : a ≠ 0) : completionOrder v (a:LocalField v) = localNatOrder v a := by
  rw [completionOrder,localNatOrder_val v a ha,residueThreshold,WithZero.log_exp,neg_neg]

theorem localConductor_le_disc (hC : LocalConductorInput K) (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v) (hn : localForm v p ≠ 0) :
    localConductorExponent v hC (localEquation v p) ≤ localNatOrder v (localDiscriminant v p) := by
  let W := localEquation v p
  let hi := localEquation_integral v p
  let := hi
  obtain ⟨C,hCmin⟩ := W.exists_isMinimal (LocalIntegers v)
  let := hCmin
  have h1 : IsIntegral (LocalIntegers v) (C⁻¹ • (C • W)) := by simpa only [inv_smul_smul] using hi
  have hh := hCmin.val_Δ_maximal.le h1
  rw [inv_smul_smul,one_smul] at hh
  change (valuation_Δ_aux (LocalIntegers v) W).val ≤ (valuation_Δ_aux (LocalIntegers v) (C • W)).val at hh
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral] at hh
  have hne := localEquation_nonsingular v p hn
  have hnC : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hne
  have hcompare := (completionOrder_le_iff v hnC hne).mpr hh
  have hbound := hC.oggBound v W _ (localConductorExponent_spec v hC W hne).1 C hCmin
  have he := hbound.trans hcompare
  rw [show W = localEquation v p from rfl,localEquation_disc,completionOrder_localNatOrder v _ (localDisc_nonzero v p hn)] at he
  exact_mod_cast he

def localQuotientOrder (hC : LocalConductorInput K) (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v) : ℕ :=
  localNatOrder v (localDiscriminant v p) - localConductorExponent v hC (localEquation v p)

def localQuotientTail (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ localForm v p ≠ 0 ∧ j ≤ localQuotientOrder hC v p}

def localQuotientStratum (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ localForm v p ≠ 0 ∧ localQuotientOrder hC v p = j}

theorem localQuotientTail_wild (hC : LocalConductorInput K) (v : FinitePrime K) (j : ℕ) :
    (localPairHaar v).real (localQuotientTail hC v j) ≤
      2 * primeNorm v^(wildDensityLoss v) / primeNorm v^j := by
  apply (measureReal_mono (show localQuotientTail hC v j ⊆ primitiveDiscTail v j from ?_)).trans
    (primitiveDiscTail_mass v j)
  intro p hp
  exact ⟨hp.1,(localResidueIdeal_iff v _ _).mpr (Or.inr (hp.2.2.trans (Nat.sub_le _ _)))⟩

theorem localQuotientTail_tame_subset (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) (hj : 1 ≤ j) :
    localQuotientTail hC v j ⊆ tameUnitTail v j ∪ tameAdditiveTail v j := by
  intro p hp
  have hn := hp.2.1
  have hdisc := localDisc_nonzero v p hn
  have hf := localConductor_tame_primitive hC v p hv hp.1 hn
  have he : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
    obtain ⟨_,_,h16⟩ := tameInvariant_unit v hv
    apply residueThreshold_injective
    rw [← localNatOrder_val v _ hn,← localNatOrder_val v _ hdisc]
    change localValuation v (-(16:LocalField v)*(localForm v p:LocalField v)) = _
    rw [map_mul,h16,one_mul]
  have hq := hp.2.2
  unfold localQuotientOrder at hq
  rw [he,hf] at hq
  by_cases hF : localForm v p ∈ localResidueIdeal v 1
  · rw [ite_eq_left hF] at hq
    by_cases hA : p.1 ∈ localResidueIdeal v 1
    · right
      rw [ite_eq_left hA] at hq
      exact ⟨hA,hp.1,(localResidueIdeal_iff v _ _).mpr (Or.inr (by omega))⟩
    · left
      rw [ite_eq_right hA] at hq
      have ha : p.1 ≠ 0 ∧ localNatOrder v p.1 = 0 := by
        rw [localResidueIdeal_iff,not_or,not_le] at hA
        exact ⟨hA.1,by omega⟩
      exact ⟨(localOrderLevel_mem v 0 _).mpr ha,(localResidueIdeal_iff v _ _).mpr (Or.inr (by omega))⟩
  · exfalso
    exact hF ((localResidueIdeal_iff v 1 _).mpr (Or.inr (hj.trans (hq.trans (Nat.sub_le _ _)))))

theorem localQuotientTail_tame (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) (hj : 1 ≤ j) :
    (localPairHaar v).real (localQuotientTail hC v j) ≤ 5 / primeNorm v^(j+1) :=
  (measureReal_mono (localQuotientTail_tame_subset hC v hv j hj)).trans (tameTail_mass v hv j hj)

end SelmerRank
