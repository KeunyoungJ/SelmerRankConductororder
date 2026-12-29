import SelmerRank.HigherKramerThreeTrivial
import SelmerRank.HigherKramerOddNoTorsion

/-! If nontrivial tame inertia acts at three, the unique fixed
nonzero two-torsion point is rational over the completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "U" => nonzeroLocalTorsion v W
local notation "act" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_three_fixed_global (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (h : IsLocalSwan v W 0) (σ : I) (hn : σ ≠ 1) :
    ∃ P : U, ∀ g : L ≃ₐ[F] L, localTorsionPermutation v W g P = P := by
  obtain ⟨P,hP,huniq⟩ := swan_three_unique_fixed v W hv hW h σ hn
  have hc := swan_three_tame v W hv hW h
  have h₂ : Nat.card I = 2 := by
    rcases Nat.dvd_prime Nat.prime_two |>.mp hc with h₁|h₂
    · have hp := (Nat.card_eq_one_iff_unique.mp h₁).1
      exact (hn (hp.elim σ 1)).elim
    · exact h₂
  let : Finite I := Nat.finite_of_card_ne_zero (h₂.trans_ne (by decide))
  have hI : ∀ τ : I, τ ≠ 1 → τ = σ := by
    let f : Fin 2 → I := ![1,σ]
    have hi : Function.Injective f := by
      intro a b e
      fin_cases a <;> fin_cases b <;> simp [f,hn,hn.symm] at e ⊢
    have hs := hi.bijective_of_nat_card_le (by rw [h₂,Nat.card_fin])
    intro τ hτ
    obtain ⟨i,rfl⟩ := hs.2 τ
    fin_cases i
    · exact (hτ rfl).elim
    · rfl
  refine ⟨P,fun g => huniq _ ?_⟩
  let τ : I := ⟨g*σ.val*g⁻¹,swan_inertia_normal v L σ g⟩
  have hτ : τ ≠ 1 := by
    intro e
    apply hn
    apply Subtype.ext
    exact mul_left_cancel (show g*σ.val = g*1 by rw [mul_one]; exact mul_inv_eq_one.mp (congrArg Subtype.val e))
  have hh : σ.val*g = g*σ.val := by
    symm
    rw [←mul_inv_eq_iff_eq_mul]
    exact congrArg Subtype.val (hI τ hτ)
  change localTorsionPermutation v W σ.val (localTorsionPermutation v W g P) = _
  rw [←Equiv.Perm.mul_apply,←map_mul,hh,map_mul,Equiv.Perm.mul_apply]
  exact congrArg _ hP

end SelmerRank.HigherRecord

