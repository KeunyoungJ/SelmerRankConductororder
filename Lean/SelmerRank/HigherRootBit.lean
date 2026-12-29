import SelmerRank.HigherRootModel
import SelmerRank.HigherSwanNeighborhood

/-! For local root tests it suffices to know stability of the sign
on bad short integral models. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
  (R : LocalRootNumberInput hC)

def LocalBadSignStability : Prop :=
  ∀ (v : FinitePrime K) (a : LocalIntegers v × LocalIntegers v), localForm v a ≠ 0 →
    localConductorExponent v hC (localEquation v a) ≠ 0 →
    ∃ n : ℕ, ∀ b, localPairCongruent v n a b → localForm v b ≠ 0 →
      R.bit v (localEquation v a) = R.bit v (localEquation v b)

theorem local_short_sign_stability (h : LocalBadSignStability R)
    (v : FinitePrime K) (a : LocalIntegers v × LocalIntegers v) (ha : localForm v a ≠ 0) :
    ∃ n : ℕ, ∀ b, localPairCongruent v n a b →
      localForm v b ≠ 0 ∧ localConductorExponent v hC (localEquation v a) =
        localConductorExponent v hC (localEquation v b) ∧
        R.bit v (localEquation v a) = R.bit v (localEquation v b) := by
  obtain ⟨m,hm⟩ := local_conductor_stability_direct hC v a ha
  by_cases h₀ : localConductorExponent v hC (localEquation v a) = 0
  · refine ⟨m,fun b hb => ?_⟩
    obtain ⟨hn,hc⟩ := hm b hb
    exact ⟨hn,hc,(R.good v _ (localEquation_nonsingular v a ha) h₀).trans
      (R.good v _ (localEquation_nonsingular v b hn) (hc.symm.trans h₀)).symm⟩
  obtain ⟨n,hn⟩ := h v a ha h₀
  refine ⟨max m n,fun b hb => ?_⟩
  obtain ⟨hb',hc⟩ := hm b (localPairCongruent_mono (le_max_left m n) hb)
  exact ⟨hb',hc,hn b (localPairCongruent_mono (le_max_right m n) hb) hb'⟩

variable (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem local_scaled_short_transport (u : Fˣ) (h : W.Δ ≠ 0) :
    (localScaledShort v W u).Δ ≠ 0 ∧
      localConductorExponent v hC (localScaledShort v W u) = localConductorExponent v hC W ∧
      R.bit v (localScaledShort v W u) = R.bit v W := by
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr h)
  let C : VariableChange F := ⟨u,0,0,0⟩
  rw [localScaledShort,←mul_smul]
  refine ⟨?_,localConductorExponent_change v W _ hC,R.change v W _ h⟩
  rw [variableChange_Δ]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) h

theorem local_scaled_short_pair (u : Fˣ) (a : A × A) (ha : localScaledShort v W u = localEquation v a)
    (V : WeierstrassCurve F) (n : ℕ)
    (h₄ : w ((localScaledShort v V u).a₄-(localScaledShort v W u).a₄) ≤ residueThreshold n)
    (h₆ : w ((localScaledShort v V u).a₆-(localScaledShort v W u).a₆) ≤ residueThreshold n) :
    ∃ b, localPairCongruent v n a b ∧ localScaledShort v V u = localEquation v b := by
  let U := localScaledShort v V u
  rw [ha] at h₄ h₆
  have h₁ : residueThreshold n ≤ 1 := by
    rw [residueThreshold,←WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  have h₀ (x : F) (y : A) (h : w (x-(y:F)) ≤ residueThreshold n) : w x ≤ 1 := by
    have hy : w (y:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one y
    have hh := (w).map_add_le (h.trans h₁) hy
    rw [sub_add_cancel] at hh
    exact hh
  obtain ⟨b,hb⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (h₀ _ a.1 h₄)
  obtain ⟨c,hc⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (h₀ _ a.2 h₆)
  let : U.IsShortNF := local_scaled_short_spec v V u
  refine ⟨(b,c),localPairCongruent_symm ⟨?_,?_⟩,?_⟩
  · change w ((b:F)-(a.1:F)) ≤ _
    rw [show (b:F) = U.a₄ from hb]
    exact h₄
  · change w ((c:F)-(a.2:F)) ≤ _
    rw [show (c:F) = U.a₆ from hc]
    exact h₆
  · change U = _
    ext1
    · simp [localEquation]
    · simp [localEquation]
    · simp [localEquation]
    · exact hb.symm
    · exact hc.symm

theorem local_root_stability_direct (h : LocalBadSignStability R) : LocalRootStability R := by
  intro v W hW
  obtain ⟨u,a,ha⟩ := local_short_model v (W.toShortNF • W)
  change localScaledShort v W u = localEquation v a at ha
  have ht := local_scaled_short_transport R v W u hW
  rw [ha] at ht
  have hn : localForm v a ≠ 0 := by
    intro h₀
    apply ht.1
    rw [localEquation_disc,localDiscriminant,h₀,mul_zero]
    rfl
  obtain ⟨m,hm⟩ := local_short_sign_stability R h v a hn
  obtain ⟨n,hn'⟩ := local_scaled_short_close v W u m
  refine ⟨n,fun V h₁ h₂ h₃ h₄ h₆ => ?_⟩
  have hv := hn' V (fun i => by fin_cases i <;> assumption)
  obtain ⟨b,hb,hb'⟩ := local_scaled_short_pair v W u a ha V m hv.1 hv.2
  obtain ⟨he,hc,hr⟩ := hm b hb
  have hV : V.Δ ≠ 0 := by
    intro h₀
    apply localEquation_nonsingular v b he
    rw [←hb',localScaledShort,←mul_smul,variableChange_Δ,h₀,mul_zero]
  have ht' := local_scaled_short_transport R v V u hV
  rw [hb'] at ht'
  exact ⟨hV,ht.2.1.symm.trans (hc.trans ht'.2.1),ht.2.2.symm.trans (hr.trans ht'.2.2)⟩

end SelmerRank.HigherRecord

