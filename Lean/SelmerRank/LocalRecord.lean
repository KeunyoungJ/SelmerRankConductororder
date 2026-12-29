import SelmerRank.WildStratumPrecision

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- The recorded (discriminant order, conductor exponent) from H,
eq:ar192-label. Outside the specified set only l≥2 is recorded. -/
def localRecord (hC : LocalConductorInput K) (S : Finset (FinitePrime K))
    (x : FiniteLocalSpace K) (v : FinitePrime K) : Option (ℕ × ℕ) :=
  let l := localNatOrder v (localDiscriminant v (x v))
  if v ∈ S ∨ 2 ≤ l then some (l,localConductorExponent v hC (localEquation v (x v))) else none

theorem localForm_tame_depth_nonunit (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (p : LocalIntegers v × LocalIntegers v)
    (hA : p.1 ∈ localResidueIdeal v 1) (hF : localForm v p ∈ localResidueIdeal v 1) :
    p.2 ∈ localResidueIdeal v 1 := by
  rcases tameForm_split v hv p 1 hF with hh|hh
  · exact hh.2
  · exfalso
    rw [localResidueIdeal_iff] at hA
    have ha := hA.resolve_left hh.1
    omega

theorem localDisc_two_high (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal)
    (p : LocalIntegers v × LocalIntegers v) (hp : localPrimitive v p) (hn : localForm v p ≠ 0)
    (hl : 2 ≤ localNatOrder v (localDiscriminant v p)) :
    p ∈ localQuotientTail hC v 1 ∨ p ∈ localAdditiveRegion v := by
  obtain ⟨_,_,h16⟩ := tameInvariant_unit v hv
  have he : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
    apply residueThreshold_injective
    rw [← localNatOrder_val v _ hn,← localNatOrder_val v _ (localDisc_nonzero v p hn)]
    change localValuation v (-(16:LocalField v)*(localForm v p:LocalField v)) = _
    rw [map_mul,h16,one_mul]
  have hF := (localResidueIdeal_iff v 1 _).mpr (Or.inr (by omega : 1 ≤ localNatOrder v (localForm v p)))
  by_cases ha : p.1 ∈ localResidueIdeal v 1
  · exact Or.inr ⟨ha,localForm_tame_depth_nonunit v hv p ha hF⟩
  · left
    have hf := localConductor_tame_primitive hC v p hv hp hn
    rw [ite_eq_left hF,ite_eq_right ha] at hf
    refine ⟨hp,hn,?_⟩
    unfold localQuotientOrder
    omega

theorem localRecord_ae_finite (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (S : Finset (FinitePrime K)) :
    ∀ᵐ x ∂finiteProductLaw hC s, {v : FinitePrime K | localRecord hC S x v ≠ none}.Finite := by
  filter_upwards [finiteProductLaw_ae_primitive hC hS hs hs',
    finiteProductLaw_ae_finite_quotient hC hS hs hs',
    finiteProductLaw_ae_finite_additive hC hS hs hs'] with x hprim hq ha
  apply (((S ∪ wildPlaces K).finite_toSet.union hq).union ha).subset
  intro v hv
  by_cases hs : v ∈ S ∪ wildPlaces K
  · exact Or.inl (Or.inl hs)
  · have hS : v ∉ S := fun h => hs (Finset.mem_union_left _ h)
    have hw : (6:𝓞 K) ∉ v.asIdeal := by
      intro h
      exact hs (Finset.mem_union_right _ ((mem_wildPlaces v).mpr h))
    have hL : 2 ≤ localNatOrder v (localDiscriminant v (x v)) := by
      by_contra h
      exact hv (ite_eq_right (fun h' => h'.elim hS h))
    exact (localDisc_two_high hC v hw (x v) (hprim v).1 (hprim v).2 hL).elim
      (fun h => Or.inl (Or.inr h)) Or.inr

theorem classRecord_eq (hC : LocalConductorInput K) (S : Finset (FinitePrime K))
    (E : IsoClass K) (v : FinitePrime K) :
    localRecord hC S (classFiniteData E) v =
      if v ∈ S ∨ 2 ≤ primitiveDisc v E then
        some ((primitiveDisc v E).toNat,(actualConductorData hC).exponent E v)
      else none := by
  unfold localRecord classFiniteData
  have hd := classLocalPair_disc v E
  have he : localNatOrder v (localDiscriminant v (classLocalPair v E)) = (primitiveDisc v E).toNat := by
    omega
  have h2 : 2 ≤ (primitiveDisc v E).toNat ↔ 2 ≤ primitiveDisc v E := by omega
  simp only [classLocalPair_conductor,he,h2]

theorem classRecord_finite (hC : LocalConductorInput K) (S : Finset (FinitePrime K)) (E : IsoClass K) :
    {v : FinitePrime K | localRecord hC S (classFiniteData E) v ≠ none}.Finite := by
  apply ((S.finite_toSet).union (eventually_cofinite.mp (primitiveDisc_cofinite E))).subset
  intro v hv
  by_contra h
  have hS : v ∉ S := fun hh => h (Or.inl hh)
  have hd : primitiveDisc v E = 0 := by
    by_contra hh
    exact h (Or.inr hh)
  exact hv (by rw [classRecord_eq]; simp [hS,hd])

theorem missingRecord_zero_quotient (hC : LocalConductorInput K) (S : Finset (FinitePrime K))
    (hS : wildPlaces K ⊆ S) (E : IsoClass K) (v : FinitePrime K)
    (h : localRecord hC S (classFiniteData E) v = none) :
    quotientExponent hC E v = 0 := by
  rw [classRecord_eq] at h
  have hh : ¬ (v ∈ S ∨ 2 ≤ primitiveDisc v E) := by
    intro hp
    rw [ite_eq_left hp] at h
    contradiction
  rw [not_or,not_le] at hh
  have hv : (6:𝓞 K) ∉ v.asIdeal := fun he => hh.1 (hS ((mem_wildPlaces v).mpr he))
  have hle := primitiveDisc_nonneg v E
  have hf := actualConductor_le_primitiveDisc hC E v
  have he := quotientExponent_eq hC E v
  rw [WildExponents.exponent,ite_eq_right hv] at he hf
  have hprim : primitiveMin v E = 0 := by
    by_contra hp
    unfold tameFormula at hf
    rw [ite_eq_right hp] at hf
    omega
  rw [tameFormula,ite_eq_left hprim] at he
  by_cases hd : primitiveDisc v E = 0
  · simp [hd] at he
    omega
  · simp only [hd,ite_false,Nat.cast_one] at he
    omega

end SelmerRank
