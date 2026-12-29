import SelmerRank.HigherGoodPlace
import SelmerRank.PfaffianPairNormalization

/-! Compare the determinant of the signed Pfaffians and differential
quadrics with the discriminant of the normalized invariant pair. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "V" => localValuation v
local instance fiveDiscChar : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def fiveNormalizedDiscriminant (N : PfaffianNormalizedPair) (x : Fin 50 → F) : F :=
  ((pfaffianInvariantEval N.c4 x)^3 - (pfaffianInvariantEval N.c6 x)^2) / 1728

theorem five_discriminant_scale (N : PfaffianNormalizedPair) (x : Fin 50 → F) :
    32 * fiveNormalizedDiscriminant v N x = pfaffianDiscriminant x := by
  have h := pfaffianInvariantEval_relation N.c4 N.c6 1 (by simpa using N.discr) x
  unfold fiveNormalizedDiscriminant
  rw [h]
  ring

theorem five_discriminant_valuation (hv : v ∉ wildPlaces K)
    (N : PfaffianNormalizedPair) (x : Fin 50 → F) :
    V (fiveNormalizedDiscriminant v N x) = V (pfaffianDiscriminant x) := by
  rw [mem_wildPlaces] at hv
  have h₂ := (coeffOrder_two_three v hv).1
  have he : V (2:F) = 1 := by
    rw [←map_ofNat (algebraMap K F) 2,localValuation_algebraMap_exp v (by norm_num),
      h₂,neg_zero,WithZero.exp_zero]
  rw [←five_discriminant_scale v N x,map_mul,show (32:F) = 2^5 by norm_num,
    map_pow,he,one_pow,one_mul]


theorem five_discriminant_low (hv : v ∉ wildPlaces K)
    (N : PfaffianNormalizedPair) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1) :
    fiveNormalizedDiscriminant v N ((O).subtype ∘ x) ≠ 0 ∧
      residueThreshold 1 ≤ V (fiveNormalizedDiscriminant v N ((O).subtype ∘ x)) := by
  have he := five_discriminant_valuation v hv N ((O).subtype ∘ x)
  rw [show pfaffianDiscriminant ((O).subtype ∘ x) =
    (↑(pfaffianDiscriminant x) : F) from (pfaffianDiscriminant_map x (O).subtype).symm] at he
  constructor
  · intro h
    rw [h,map_zero,eq_comm,(localValuation v).zero_iff] at he
    exact hn (Subtype.ext he)
  · rw [he,localNatOrder_val v _ hn]
    exact residueThreshold_antitone ho


/-! The local point input is stated for a normalized discriminant and
the submaximal Pfaffians. The source correspondence is tracked separately. -/
def FisherSadekFivePoint (N : PfaffianNormalizedPair) : Prop :=
  ∀ x : Fin 50 → O,
    fiveNormalizedDiscriminant v N ((O).subtype ∘ x) ≠ 0 →
    residueThreshold 1 ≤ V (fiveNormalizedDiscriminant v N ((O).subtype ∘ x)) →
    ∃ t : Fin 5 → F, t ≠ 0 ∧
      pfaffianCurvePoint (pfaffianCoordinateModel ((O).subtype ∘ x)) t

theorem five_low_soluble (hv : v ∉ wildPlaces K) (N : PfaffianNormalizedPair)
    (hF : FisherSadekFivePoint v N) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1) :
    HigherLocalModels.solubleFive ((O).subtype ∘ x) := by
  obtain ⟨hd,hord⟩ := five_discriminant_low v hv N x hn ho
  exact hF x hd hord


theorem five_discriminant_section (N : PfaffianNormalizedPair) (A B : F) :
    fiveNormalizedDiscriminant v N (SectionKernel.pfaffianSection A B) =
      -16 * (4*A^3 + 27*B^2) := by
  apply mul_left_cancel₀ (by norm_num : (32:F) ≠ 0)
  rw [five_discriminant_scale,pfaffianSection_discriminant]
  ring

theorem five_discriminant_change (hInv : FisherPfaffianRelativeInvariantInput)
    (N : PfaffianNormalizedPair) (x : Fin 50 → F)
    (g h : Matrix (Fin 5) (Fin 5) F) (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    fiveNormalizedDiscriminant v N (pfaffianVectorTransform x g h) =
      (g.det*h.det^2)^12 * fiveNormalizedDiscriminant v N x := by
  apply mul_left_cancel₀ (by norm_num : (32:F) ≠ 0)
  rw [five_discriminant_scale,hInv F _ _ _ hg hh,mul_left_comm,five_discriminant_scale]

end SelmerRank.HigherRecord
