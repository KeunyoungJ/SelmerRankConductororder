import SelmerRank.HigherKramerJumpOdd
import SelmerRank.HigherKramerThreeSum
import SelmerRank.HigherKramerThreeAction
import SelmerRank.HigherKramerThreeParity
import SelmerRank.HigherKramerThreeDelta
import SelmerRank.HigherSwanThreeOgg

/-! For positive Swan conductor at three, the conductor and discriminant
orders have the same parity. -/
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

theorem swan_three_positive_parity (hv : residueCharacteristic v = 3)
    (hW : W.Δ ≠ 0) (ha : W.IsIntegral (LocalIntegers v))
    (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v W s) :
    (s : ZMod 2) = (completionOrder v W.Δ : ZMod 2) := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Normal F L := swan_division_normal v W
  obtain ⟨m,σ,hm,hn,hσ,hm'⟩ := swan_positive_jump v W hW s hs h
  have h₃ : σ^3 = 1 := Subtype.ext (congrArg (fun x : lowerSubgroup v L m => x.val)
    (local_three_order v W hW hv m hm ⟨σ.val,hσ⟩))
  have hsum := swan_three_sum v W hv hW s h m σ hn hσ hm'
  have hdisc (P : U) (ρ : I) (hp : act σ P ≠ P) (hf : act ρ P = P) :
      (Nat.card I = 3 → 2 ∣ completionOrder v W.Δ) ∧
      (σ*ρ = ρ*σ⁻¹ → ¬ 2 ∣ completionOrder v W.Δ) := by
    obtain ⟨Q,hq,hq₁,hq₂⟩ := swan_three_changed v W hv hW σ ρ P hp hf 1
    obtain ⟨x,hr,hx,hx'⟩ := swan_three_root v L hv (1 • W) (by rw [one_smul]; exact ha) σ ρ Q hq hq₁ hq₂
    rw [one_smul] at hr
    obtain ⟨d,hd,hd'⟩ := swan_three_alternating v L W σ ρ h₃ x hx hr hx'
    have he := swan_three_depth_parity v L hv W ha hW d hd
    exact ⟨he.1,fun ht => he.2 ρ (hd' ht)⟩
  have he : (s : ℤ) % 2 = completionOrder v W.Δ % 2 := by
    rcases swan_three_inertia v W hv hW σ h₃ hn with hc|hc
    · obtain ⟨P,hp⟩ := swan_three_moved v W σ hn
      have h₁ := (hdisc P 1 hp (by rw [map_one]; rfl)).1 hc
      rw [hc] at hsum
      omega
    · obtain ⟨P,ρ,hp,hf,_,hρ,hc'⟩ := swan_three_reflection v W hv hW σ h₃ hn hc
      have h₁ := (hdisc P ρ hp hf).2 hc'
      have h₂ := swan_three_jump_odd v L hv σ ρ hc' hρ m hm hσ
        (fun ht => hn (Subtype.ext (hm' _ ht)))
      rw [hc] at hsum
      omega
  rw [←Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
  exact he

end SelmerRank.HigherRecord

