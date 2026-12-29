import SelmerRank.RawIndexDiscrepancy
import SelmerRank.RawTruncation
import SelmerRank.VolumeSeriesApproximation
import SelmerRank.CentralErrorExponents

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Filter Asymptotics
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawCentralConstant (hC : LocalConductorInput K) : ℝ :=
  normalizedCentralConstant hC / baseCovolume K

theorem rawCentralConstant_positive (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    0 < rawCentralConstant hC := div_pos (normalizedCentralConstant_positive hC hS) baseCovolume_pos

set_option maxHeartbeats 1500000 in
theorem exactRawCentral_count (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (a : IntegralContent K) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ sieveEta K/16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |((exactRawSample hC a X (X^(1+γ))).card:ℝ)-rawCentralConstant hC*X^(5/6:ℝ)| ≤
        C*X^(5/6-γ/24) := by
  let s := 1+sieveEta K/8
  have hs : 1 < s := by dsimp [s]; linarith [sieveEta_pos (K:=K)]
  obtain ⟨C₁,hC₁,h₁⟩ := rawExactCount_truncation hA hC hS hP hs
  obtain ⟨C₂,hC₂,h₂⟩ := rawTruncatedCount_error hBW hC hS hP a
  obtain ⟨C₃,C₄,hC₃,hC₄,h₃⟩ := signedVolumeSeries_approximation hC hS
    (by norm_num : (5/6:ℝ)≤11/12) (by norm_num : (11/12:ℝ)<1)
  let c := baseCovolume K
  have hc : 0 < c := baseCovolume_pos
  refine ⟨C₁+C₂+(C₃+C₄)/c,by positivity,?_⟩
  intro X hX
  let Z := X^(1+γ)
  let Y := Z^(sieveEta K)
  have hX0 := zero_lt_one.trans_le hX
  have hZ : 1 ≤ Z := Real.one_le_rpow hX (by linarith)
  have hY : 1 ≤ Y := Real.one_le_rpow hZ (sieveEta_pos (K:=K)).le
  let A := ((exactRawSample hC a X Z).card:ℝ)
  let T := ∑ i ∈ signedSieveCutoff K Y, (-1:ℝ)^(sieveIndexNegative i).card*rawIndexCount hC hS hP a i X Z
  let V := (∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z)/c
  let M := rawCentralConstant hC*X^(5/6:ℝ)
  let P := X^(5/6-γ/24)
  have hA : |A-T| ≤ C₁*P := by
    apply (h₁ a X Z Y (zero_lt_one.trans_le hZ) hY).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).1 hC₁
  have hT : |T-V| ≤ C₂*P := by
    apply (h₂ X Z Y hZ hY).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).2.1 hC₂
  have hV : |V-M| ≤ ((C₃+C₄)/c)*P := by
    have hh := h₃ X Z Y hX0 (zero_lt_one.trans_le hZ) hY
    have hVM : V-M = ((∑ i ∈ signedSieveCutoff K Y, signedVolumeTerm hC i X Z)-
      normalizedCentralConstant hC*X^(5/6:ℝ))/c := by dsimp [V,M,c,rawCentralConstant]; ring
    rw [hVM,abs_div,abs_of_pos hc]
    apply (div_le_div_of_nonneg_right hh hc.le).trans
    rw [show ((C₃+C₄)/c)*P = (C₃*P+C₄*P)/c by ring]
    apply div_le_div_of_nonneg_right _ hc.le
    rw [mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).2.2.1 hC₃)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (central_error_terms hγ hγ' hX).2.2.2 hC₄)
  change |A-M| ≤ (C₁+C₂+(C₃+C₄)/c)*P
  rw [show A-M = (A-T)+((T-V)+(V-M)) by ring]
  calc
    _ ≤ |A-T|+(|T-V|+|V-M|) := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C₁*P+(C₂*P+(C₃+C₄)/c*P) := add_le_add hA (add_le_add hT hV)
    _ = (C₁+C₂+(C₃+C₄)/c)*P := by ring

def centralCountConstant (hC : LocalConductorInput K) : ℝ :=
  2*(NumberField.classNumber K:ℝ)/(Units.torsionOrder K:ℝ)*rawCentralConstant hC

theorem centralCountConstant_positive (hC : LocalConductorInput K) (hS : LocalConductorStability hC) :
    0 < centralCountConstant hC := by
  have hc : 0 < (NumberField.classNumber K:ℝ) := by exact_mod_cast NumberField.classNumber_pos K
  have ht : 0 < (Units.torsionOrder K:ℝ) := by
    unfold Units.torsionOrder
    exact_mod_cast Nat.card_pos (α := Units.torsion K)
  exact mul_pos (div_pos (by positivity) ht) (rawCentralConstant_positive hC hS)

theorem actualCentralCount_card_eq (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative)) (X Z : ℝ) :
    2*(∑ c : ClassGroup (𝓞 K), ((exactRawSample hC (chosenContent c) X Z).card:ℝ)) =
      (Units.torsionOrder K:ℝ)*((centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).card:ℝ) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ c : ClassGroup (𝓞 K), (Units.torsionOrder K:ℝ)*
        (((centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).filter
          (fun E => classContent E = c)).card:ℝ) := by
      apply Finset.sum_congr rfl
      intro c _
      exact_mod_cast exactRawSample_card hC negative h c X Z
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Nat.cast_sum,← Finset.card_eq_sum_card_fiberwise (s :=
        centralSample ((actualConductorData hC).family negative) h correctedHeight X Z)
        (f := classContent) (fun _ _ => Finset.mem_univ _)]

set_option maxHeartbeats 1500000 in
theorem actualCentralCountEstimate (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ sieveEta K/16) :
    CountEstimate (fun X => ((centralSample ((actualConductorData hC).family negative) h correctedHeight X (X^(1+γ))).card:ℝ))
      (centralCountConstant hC) (γ/24) 1 := by
  choose C hC0 hCount using fun c : ClassGroup (𝓞 K) => exactRawCentral_count hBW hA hC hS hP (chosenContent c) hγ hγ'
  let w := (Units.torsionOrder K:ℝ)
  have hw : 0 < w := by dsimp [w,Units.torsionOrder]; exact_mod_cast Nat.card_pos (α := Units.torsion K)
  let B := ∑ c, C c
  apply IsBigO.of_bound (2*B/w)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  let Z := X^(1+γ)
  let P := X^(5/6-γ/24)
  let A := ((centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).card:ℝ)
  let M := rawCentralConstant hC*X^(5/6:ℝ)
  let S := ∑ c : ClassGroup (𝓞 K), ((exactRawSample hC (chosenContent c) X Z).card:ℝ)
  have hsum : |S-(NumberField.classNumber K:ℝ)*M| ≤ B*P := by
    unfold S B
    have hm : (NumberField.classNumber K:ℝ)*M = ∑ _ : ClassGroup (𝓞 K), M := by
      simp [NumberField.classNumber]
    rw [hm,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => hCount c X hX)
  have he : 2*S = w*A := actualCentralCount_card_eq hC negative h X Z
  have hAeq : A = 2*S/w := (eq_div_iff hw.ne').mpr (by linarith)
  change |A-1*(centralCountConstant hC*X^(5/6:ℝ))| ≤ 2*B/w*|P|
  rw [one_mul,hAeq,centralCountConstant,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _)]
  have hh : 2*S/w - 2*(NumberField.classNumber K:ℝ)/w*rawCentralConstant hC*X^(5/6:ℝ) =
      (2/w)*(S-(NumberField.classNumber K:ℝ)*M) := by dsimp [M]; ring
  change |2*S/w-2*(NumberField.classNumber K:ℝ)/w*rawCentralConstant hC*X^(5/6:ℝ)| ≤ _
  rw [hh,abs_mul,abs_of_pos (div_pos (by norm_num) hw)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

theorem actualUnweightedDenominator (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative)) :
    ∃ δ : ℝ, 0 < δ ∧ CountEstimate
      (fun X => ((sample ((actualConductorData hC).family negative) h X).card:ℝ))
        (centralCountConstant hC) δ 1 := by
  let γ := sieveEta K/16
  have hγ : 0 < γ := div_pos sieveEta_pos (by norm_num)
  exact actualDenominator_of_central hA hC negative (show 0 < γ/24 by positivity) hγ
    (sieveGamma_lt_quarter (K:=K) le_rfl) h
    (actualCentralCountEstimate hBW hA hC hS hP negative h hγ le_rfl)

end SelmerRank
