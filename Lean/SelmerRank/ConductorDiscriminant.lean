import SelmerRank.ActualConductor
import SelmerRank.DiscriminantHeight

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Integral ideal from a finitely supported nonnegative exponent function. -/
def idealOfOrders (f : FinitePrime K → ℕ) : Ideal (𝓞 K) :=
  ∏ᶠ v, v.asIdeal ^ f v

omit [NumberField K] in
theorem idealOfOrders_eq_prod (f : FinitePrime K → ℕ) (S : Finset (FinitePrime K))
    (h : ∀ v, v ∉ S → f v = 0) :
    idealOfOrders f = ∏ v ∈ S, v.asIdeal ^ f v := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  exact hv (by simp [h v hn])

theorem idealOfOrders_norm (f : FinitePrime K → ℕ) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ((idealOfOrders f).absNorm : ℝ) = orderProduct (fun v => (f v : ℤ)) := by
  let S := (eventually_cofinite.mp hf).toFinset
  have hz : ∀ v, v ∉ S → f v = 0 := by
    intro v hv
    by_contra h
    exact hv ((eventually_cofinite.mp hf).mem_toFinset.mpr h)
  rw [idealOfOrders_eq_prod _ S hz,orderProduct_eq_prod _ S (fun v hv => by simp [hz v hv])]
  simp [map_prod,map_pow,primeNorm]

omit [NumberField K] in
theorem idealOfOrders_add (f g : FinitePrime K → ℕ)
    (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    idealOfOrders (fun v => f v + g v) = idealOfOrders f * idealOfOrders g := by
  have h₁ : (fun v => v.asIdeal ^ f v).HasFiniteMulSupport :=
    (eventually_cofinite.mp hf).subset (fun v hv he => hv (by simp [he]))
  have h₂ : (fun v => v.asIdeal ^ g v).HasFiniteMulSupport :=
    (eventually_cofinite.mp hg).subset (fun v hv he => hv (by simp [he]))
  unfold idealOfOrders
  simp_rw [pow_add]
  exact finprod_mul_distrib h₁ h₂

theorem WildExponents.candidateIdeal_eq (W : WildExponents K) (E : IsoClass K) :
    W.candidateIdeal E = idealOfOrders (W.exponent E) := by
  rw [WildExponents.candidateIdeal,idealOfOrders_eq_prod _ (W.support E) (fun v hv => by simpa using hv)]

def normalizedDiscIdeal (E : IsoClass K) : Ideal (𝓞 K) :=
  idealOfOrders (fun v => (primitiveDisc v E).toNat)

theorem normalizedDiscIdeal_norm (E : IsoClass K) :
    ((normalizedDiscIdeal E).absNorm : ℝ) = orderProduct (primitiveDisc · E) := by
  rw [normalizedDiscIdeal,idealOfOrders_norm _ ((primitiveDisc_cofinite E).mono
    (fun v h => by simp [h]))]
  apply congrArg orderProduct
  funext v
  exact Int.toNat_of_nonneg (primitiveDisc_nonneg v E)

def quotientExponent (h : LocalConductorInput K) (E : IsoClass K) (v : FinitePrime K) : ℕ :=
  (primitiveDisc v E - (actualConductorData h).exponent E v).toNat

theorem quotientExponent_cofinite (h : LocalConductorInput K) (E : IsoClass K) :
    ∀ᶠ v in cofinite, quotientExponent h E v = 0 := by
  filter_upwards [primitiveDisc_cofinite E,(actualConductorData h).exponent_cofinite E] with v h₁ h₂
  simp [quotientExponent,h₁,h₂]

theorem quotientExponent_eq (h : LocalConductorInput K) (E : IsoClass K) (v : FinitePrime K) :
    (quotientExponent h E v : ℤ) = primitiveDisc v E - (actualConductorData h).exponent E v :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (actualConductor_le_primitiveDisc h E v))

def conductorQuotientIdeal (h : LocalConductorInput K) (E : IsoClass K) : Ideal (𝓞 K) :=
  idealOfOrders (quotientExponent h E)

theorem normalizedDiscIdeal_factor (h : LocalConductorInput K) (E : IsoClass K) :
    normalizedDiscIdeal E = (actualConductorData h).candidateIdeal E * conductorQuotientIdeal h E := by
  rw [(actualConductorData h).candidateIdeal_eq E,conductorQuotientIdeal,
    ← idealOfOrders_add _ _ ((actualConductorData h).exponent_cofinite E)
        (quotientExponent_cofinite h E)]
  apply congrArg idealOfOrders
  funext v
  have he := quotientExponent_eq h E v
  have hd := Int.toNat_of_nonneg (primitiveDisc_nonneg v E)
  omega

def classArchRatio (E : IsoClass K) : ℝ := archDiscriminantRatio E.out

theorem classArchRatio_eq (p : Pair K) :
    classArchRatio (Quotient.mk (scale K 2) p) = archDiscriminantRatio p := by
  let E : IsoClass K := Quotient.mk (scale K 2) p
  have h₁ := correctedHeight_mul_archRatio E.out
  rw [Quotient.out_eq E] at h₁
  have h₂ := correctedHeight_mul_archRatio p
  change classArchRatio E = _
  apply mul_left_cancel₀ (show correctedHeight E ≠ 0 from
    (zero_lt_one.trans_le (correctedHeight_one_le E)).ne')
  exact h₁.trans h₂.symm

theorem classArchRatio_bounds (E : IsoClass K) :
    0 < classArchRatio E ∧ classArchRatio E ≤ (496:ℝ)^Module.finrank ℚ K :=
  ⟨archDiscriminantRatio_pos _,archDiscriminantRatio_le _⟩

theorem conductor_height_identity (h : LocalConductorInput K) (E : IsoClass K) :
    ((actualConductorData h).candidateNorm E : ℝ) * ((conductorQuotientIdeal h E).absNorm : ℝ) =
      correctedHeight E * classArchRatio E := by
  have hh := correctedHeight_mul_archRatio E.out
  rw [Quotient.out_eq E,← normalizedDiscIdeal_norm,normalizedDiscIdeal_factor h E,map_mul,Nat.cast_mul] at hh
  exact hh.symm

theorem conductorQuotient_norm_pos (h : LocalConductorInput K) (E : IsoClass K) :
    0 < (conductorQuotientIdeal h E).absNorm := by
  have hh := conductor_height_identity h E
  have hp : 0 < correctedHeight E * classArchRatio E :=
    mul_pos (zero_lt_one.trans_le (correctedHeight_one_le E)) (classArchRatio_bounds E).1
  have hpos : 0 < ((conductorQuotientIdeal h E).absNorm : ℝ) :=
    pos_of_mul_pos_right (hh.symm ▸ hp) (by positivity)
  exact_mod_cast hpos

theorem conductor_eq_height_div_quotient (h : LocalConductorInput K) (E : IsoClass K) :
    ((actualConductorData h).candidateNorm E : ℝ) =
      correctedHeight E * classArchRatio E / ((conductorQuotientIdeal h E).absNorm : ℝ) :=
  (eq_div_iff (by exact_mod_cast (conductorQuotient_norm_pos h E).ne')).mpr (conductor_height_identity h E)

theorem conductorQuotient_norm_le (h : LocalConductorInput K) (E : IsoClass K) :
    ((conductorQuotientIdeal h E).absNorm : ℝ) ≤
      (496:ℝ)^Module.finrank ℚ K * (correctedHeight E / ((actualConductorData h).candidateNorm E : ℝ)) := by
  have hN : 0 < ((actualConductorData h).candidateNorm E : ℝ) := by
    exact_mod_cast (actualConductorData h).candidateNorm_pos E
  rw [← mul_div_assoc,le_div_iff₀ hN,mul_comm _ ((actualConductorData h).candidateNorm E : ℝ),
    conductor_height_identity h E,mul_comm (correctedHeight E)]
  exact mul_le_mul_of_nonneg_right (classArchRatio_bounds E).2
    (zero_le_one.trans (correctedHeight_one_le E))

end SelmerRank
