import SelmerRank.HigherKramerNormalize
import SelmerRank.HigherPotentialMinimal

/-! At a tame place, a good short model is taken to one with unit
discriminant using just the scaling component of a minimal change. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerGoodChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_good_model (hC : LocalConductorInput K) (hv : 5 ≤ residueCharacteristic v)
    (x y : F) (hW : (localShort x y).Δ ≠ 0)
    (h : localConductorExponent v hC (localShort x y) = 0) :
    ∃ u : Fˣ, ∃ p : A × A,
      (⟨u,0,0,0⟩ : VariableChange F) • localShort x y = localEquation v p ∧
        w (localEquation v p).Δ = 1 := by
  let W := localShort x y
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  obtain ⟨C,hC'⟩ := W.exists_isMinimal A
  let := hC'
  let D : VariableChange F := ⟨C.u,0,0,0⟩
  let V := D • W
  let : V.IsShortNF := by constructor <;> simp [V,D,variableChange_a₁,variableChange_a₂,variableChange_a₃]
  have h₄ : w V.c₄ ≤ 1 := by
    have ha : w (C • W).c₄ ≤ 1 := by
      rw [←integralModel_c₄_eq A (C • W)]
      exact (adicCompletionIntegers.integers K v).map_le_one _
    rw [show V.c₄ = (C • W).c₄ by unfold V; rw [variableChange_c₄,variableChange_c₄]]
    exact ha
  have h₆ : w V.c₆ ≤ 1 := by
    have hb : w (C • W).c₆ ≤ 1 := by
      rw [←integralModel_c₆_eq A (C • W)]
      exact (adicCompletionIntegers.integers K v).map_le_one _
    rw [show V.c₆ = (C • W).c₆ by unfold V; rw [variableChange_c₆,variableChange_c₆]]
    exact hb
  obtain ⟨h₁,h₂⟩ := local_tame_denominators v hv
  rw [c₄_of_isShortNF,map_mul,h₁,one_mul] at h₄
  rw [c₆_of_isShortNF,map_mul,h₂,one_mul] at h₆
  obtain ⟨a,ha⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one h₄
  obtain ⟨b,hb⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one h₆
  have hV : V = localEquation v (a,b) := by
    ext1
    · simp [localEquation]
    · simp [localEquation]
    · simp [localEquation]
    · exact ha.symm
    · exact hb.symm
  refine ⟨C.u,⟨a,b⟩,hV,?_⟩
  rw [←hV,show V.Δ = (C • W).Δ by unfold V; rw [variableChange_Δ,variableChange_Δ]]
  exact (local_good_iff_zero v hC W hW C hC').mp h

theorem kramer_tame_six (hv : 5 ≤ residueCharacteristic v) : (6:𝓞 K) ∉ v.asIdeal := by
  intro h
  have he := (v.valuation_lt_one_iff_mem (K:=K) (6:𝓞 K)).mpr h
  rw [←localValuation_algebraMap] at he
  have hz : w ((6:A):F) = 1 := (adicCompletionIntegers.isUnit_iff_valued_eq_one).mp (tame_six_unit v hv)
  change w (algebraMap K F ((6:𝓞 K):K)) < 1 at he
  change w (algebraMap K F (6:K)) < 1 at he
  rw [map_ofNat,show (6:F) = ((6:A):F) from rfl,hz] at he
  exact he.false

end SelmerRank.HigherRecord

