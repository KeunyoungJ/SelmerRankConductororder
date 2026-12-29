import SelmerRank.HigherFiveCartan
import SelmerRank.HigherFiveDiscriminant

/-! The low-discriminant local conditions for the level-five shell. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K]

theorem actual_low_five (hInv : FisherPfaffianRelativeInvariantInput) (N : PfaffianNormalizedPair)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N) : LowFive K := by
  intro v hv x hn ho
  refine ⟨five_low_soluble v hv N (hF v hv) x hn ho, fun _ => ?_⟩
  rw [mem_wildPlaces] at hv
  exact low_pfaffian_projective v hInv (tameResidue_two_ne_zero v hv) x hn ho

end SelmerRank.HigherRecord
