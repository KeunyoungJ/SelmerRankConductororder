import SelmerRank.WildDensity
import SelmerRank.ConductorDiscriminant

set_option autoImplicit false
noncomputable section
open WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localEquation (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    WeierstrassCurve (LocalField v) := (⟨0,0,0,p.1,p.2⟩ : WeierstrassCurve (LocalIntegers v)).map
      (LocalIntegers v).subtype

theorem localEquation_integral (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    IsIntegral (LocalIntegers v) (localEquation v p) := by
  exact IsIntegral.mk ⟨⟨0,0,0,p.1,p.2⟩,rfl⟩

theorem localEquation_disc (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    (localEquation v p).Δ = (localDiscriminant v p : LocalField v) := by
  simp [localEquation,localDiscriminant,localForm,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  change -(8*(2*(p.1:LocalField v))^3)-27*(4*(p.2:LocalField v))^2 =
    -(16*(4*(p.1:LocalField v)^3+27*(p.2:LocalField v)^2))
  ring

theorem localEquation_nonsingular (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (h : localForm v p ≠ 0) : (localEquation v p).Δ ≠ 0 := by
  rw [localEquation_disc]
  change -(16:LocalField v)*(localForm v p:LocalField v) ≠ 0
  exact mul_ne_zero (neg_ne_zero.mpr (fun he => localNatCast_ne_zero v (by decide : (16:ℕ) ≠ 0) (Subtype.ext he)))
    (fun hz => h (Subtype.ext hz))

theorem localEquation_c4 (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    (localEquation v p).c₄ = -(48:LocalField v)*(p.1:LocalField v) := by
  simp [localEquation,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
  ring

theorem localEquation_c6 (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    (localEquation v p).c₆ = -(864:LocalField v)*(p.2:LocalField v) := by
  simp [localEquation,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  ring

theorem tameInvariant_unit (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    localValuation v (-48:LocalField v) = 1 ∧ localValuation v (-864:LocalField v) = 1 ∧
    localValuation v (-16:LocalField v) = 1 := by
  obtain ⟨h4,h6⟩ := coeffOrder_tame_c4_c6 v hv
  have h16 := (coeffOrder_tame_constants v hv).2.2
  refine ⟨?_,?_,?_⟩
  · rw [show (-48:LocalField v) = algebraMap K (LocalField v) (-48:K) by rw [map_neg,map_ofNat],
      localValuation_algebraMap_exp v (by norm_num),h4,neg_zero,WithZero.exp_zero]
  · rw [show (-864:LocalField v) = algebraMap K (LocalField v) (-864:K) by rw [map_neg,map_ofNat],
      localValuation_algebraMap_exp v (by norm_num),h6,neg_zero,WithZero.exp_zero]
  · rw [show (-16:LocalField v) = algebraMap K (LocalField v) (-16:K) by rw [map_neg,map_ofNat],
      localValuation_algebraMap_exp v (by norm_num),h16,neg_zero,WithZero.exp_zero]

theorem localPrimitive_integral_scale (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : localPrimitive v p)
    (C : VariableChange (LocalField v)) (hC : IsIntegral (LocalIntegers v) (C • localEquation v p)) :
    localValuation v (C.u⁻¹ : (LocalField v)ˣ) ≤ 1 := by
  let M := localEquation v p
  let := hC
  obtain ⟨hu4,hu6,_⟩ := tameInvariant_unit v hv
  have h₄ : localValuation v (C • M).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq (LocalIntegers v) (C • M)]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  have h₆ : localValuation v (C • M).c₆ ≤ 1 := by
    rw [← integralModel_c₆_eq (LocalIntegers v) (C • M)]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  let k : ℤ := (localValuation v (C.u⁻¹ : (LocalField v)ˣ)).log
  have hk : localValuation v (C.u⁻¹ : (LocalField v)ˣ) = WithZero.exp k :=
    (WithZero.exp_log ((localValuation v).ne_zero_iff.mpr C.u⁻¹.ne_zero)).symm
  rw [hk,← WithZero.exp_zero,WithZero.exp_le_exp]
  by_contra! hpos
  rcases hp with ha|hb
  · rw [localResidueIdeal_iff,not_or,not_le] at ha
    rw [variableChange_c₄,map_mul,map_pow,hk,show M = localEquation v p from rfl,
      localEquation_c4,map_mul,hu4,one_mul,localNatOrder_val v _ ha.1,
      residueThreshold,← WithZero.exp_nsmul,← WithZero.exp_add,
      ← WithZero.exp_zero,WithZero.exp_le_exp,nsmul_eq_mul] at h₄
    omega
  · rw [localResidueIdeal_iff,not_or,not_le] at hb
    rw [variableChange_c₆,map_mul,map_pow,hk,show M = localEquation v p from rfl,
      localEquation_c6,map_mul,hu6,one_mul,localNatOrder_val v _ hb.1,
      residueThreshold,← WithZero.exp_nsmul,← WithZero.exp_add,
      ← WithZero.exp_zero,WithZero.exp_le_exp,nsmul_eq_mul] at h₆
    omega

theorem localPrimitive_isMinimal (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : localPrimitive v p) :
    IsMinimal (LocalIntegers v) (localEquation v p) := by
  let M := localEquation v p
  let hi := localEquation_integral v p
  let := hi
  refine ⟨⟨by simpa only [one_smul] using hi,?_⟩⟩
  intro C hC _
  let := hC
  change (valuation_Δ_aux (LocalIntegers v) (C • M)).val ≤
    (valuation_Δ_aux (LocalIntegers v) (1 • M)).val
  simp only [one_smul,valuation_Δ_aux_eq_of_isIntegral,variableChange_Δ,map_mul,map_pow]
  have hh := (localValuation_le_one_iff v (C.u⁻¹ : (LocalField v)ˣ)).mp
    (localPrimitive_integral_scale v p hv hp C hC)
  exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hh)

theorem localConductor_tame_primitive (hC : LocalConductorInput K) (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : localPrimitive v p) (hn : localForm v p ≠ 0) :
    localConductorExponent v hC (localEquation v p) =
      if localForm v p ∈ localResidueIdeal v 1 then
        if p.1 ∈ localResidueIdeal v 1 then 2 else 1
      else 0 := by
  let W := localEquation v p
  have hne := localEquation_nonsingular v p hn
  have hmin := localPrimitive_isMinimal v p hv hp
  have hf := (localConductorExponent_spec v hC W hne).1.2 1 (by rw [one_smul]; exact hmin)
  rw [one_smul] at hf
  obtain ⟨h4,_,h16⟩ := tameInvariant_unit v hv
  have hdisc : localValuation v W.Δ = localValuation v (localForm v p:LocalField v) := by
    rw [show W = localEquation v p from rfl,localEquation_disc]
    change localValuation v (-(16:LocalField v)*(localForm v p:LocalField v)) = _
    rw [map_mul,h16,one_mul]
  have hc4 : localValuation v W.c₄ = localValuation v (p.1:LocalField v) := by
    rw [show W = localEquation v p from rfl,localEquation_c4,map_mul,h4,one_mul]
  have hl (a : LocalIntegers v) : a ∈ localResidueIdeal v 1 ↔ localValuation v (a:LocalField v) < 1 := by
    rw [mem_localResidueIdeal]
    by_cases ha : a = 0
    · simp [ha,residueThreshold]
    · rw [localNatOrder_val v a ha,residueThreshold,residueThreshold,← WithZero.exp_zero,WithZero.exp_le_exp,WithZero.exp_lt_exp]
      omega
  by_cases hF : localForm v p ∈ localResidueIdeal v 1
  · have hd : localValuation v W.Δ < 1 := hdisc ▸ (hl _).mp hF
    by_cases hA : p.1 ∈ localResidueIdeal v 1
    · have ha : HasAdditiveReduction (LocalIntegers v) W := by
        rw [hasAdditiveReduction_iff,← localValuation_lt_one_iff,← localValuation_lt_one_iff]
        exact ⟨hmin,hd,hc4 ▸ (hl _).mp hA⟩
      obtain ⟨s,hs,he⟩ := hf.2.2 ha
      have hz := hC.tameSwanZero v (residueCharacteristic_tame v hv) W hne
      rw [IsLocalSwan.unique v hs hz,add_zero] at he
      simpa [hF,hA] using he
    · have hA' : localValuation v W.c₄ = 1 := by
        rw [hc4]
        exact le_antisymm p.1.property (le_of_not_gt (fun h => hA ((hl _).mpr h)))
      have hm : HasMultiplicativeReduction (LocalIntegers v) W := by
        rw [hasMultiplicativeReduction_iff,← localValuation_lt_one_iff,← localValuation_eq_one_iff]
        exact ⟨hmin,hd,hA'⟩
      simpa [hF,hA] using hf.2.1 hm
  · have hd : localValuation v W.Δ = 1 := by
      rw [hdisc]
      exact le_antisymm (localForm v p).property (le_of_not_gt (fun h => hF ((hl _).mpr h)))
    have hg := goodReduction_of_valued_discriminant v W (localEquation_integral v p) hd
    simpa [hF] using hf.1 hg

end SelmerRank
