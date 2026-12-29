import SelmerRank.HigherSwanIntegral
import SelmerRank.HigherSwanPermutation
import SelmerRank.HigherSwanFixed

/-! The Swan term vanishes in residue characteristics at least five. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "p" => auxiliaryPrime v
local notation "L" => localDivisionField v W

theorem local_swan_zero_at (hW : W.Δ ≠ 0) (i : ℕ)
    (hi : ∀ σ ∈ localLowerGroup v L i, σ = 1) :
    localSwanTerm v W i = 0 := by
  unfold localSwanTerm
  rw [local_fixed_full v W hW i hi,Nat.log_pow (auxiliaryPrime_spec v).1.one_lt,Nat.sub_self,mul_zero]

theorem local_swan_tame (hv : 5 ≤ residueCharacteristic v) (hW : W.Δ ≠ 0) :
    IsLocalSwan v W 0 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Nonempty (localLowerGroup v L 0) := (local_lower_group_nonempty v W 0).to_subtype
  refine ⟨inferInstance,Nat.card_pos,local_fixed_torsion_size v W hW,Eventually.of_forall fun n => ?_⟩
  rw [mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  apply local_swan_zero_at v W hW
  intro σ hσ
  apply local_lower_tame v L hv (j+1) (Nat.succ_pos _) σ hσ
  intro x
  have h := local_torsion_tame_order v W hW hv σ
  exact congrArg (fun f : L ≃ₐ[F] L => f x) h

end SelmerRank.HigherRecord

