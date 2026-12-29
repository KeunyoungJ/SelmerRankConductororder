import SelmerRank.HigherSwanThreeOrbit

/-! Every active lower term in residue characteristic three has value six. -/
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

theorem swan_three_sum (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (s : ℕ) (hs : IsLocalSwan v W s) (m : ℕ) (σ : I) (hn : σ ≠ 1)
    (hσ : σ.val ∈ localLowerGroup v L m)
    (hm : ∀ g ∈ localLowerGroup v L (m+1), g = 1) :
    Nat.card I*s = 6*m := by
  obtain ⟨n,hn',he⟩ := ((eventually_ge_atTop m).and hs.2.2.2).exists
  change Nat.card (localLowerGroup v L 0)*s = 6*m
  rw [←he,←Finset.sum_subset (Finset.range_mono hn' : Finset.range m ⊆ Finset.range n)]
  · calc
      _ = ∑ _i ∈ Finset.range m, 6 := by
        apply Finset.sum_congr rfl
        intro i hi
        have ht := local_lower_subgroup_le v L (i+1) m (Finset.mem_range.mp hi) hσ
        have hg : σ.val ≠ 1 := fun e => hn (Subtype.ext e)
        have h₁ := local_three_no_fixed v W hW hv (i+1) (Nat.succ_pos i) ⟨_,ht,hg⟩
        let g : lowerSubgroup v L (i+1) := ⟨σ.val,ht⟩
        have h₂ : orderOf g = 3 := orderOf_eq_prime_iff.mpr
          ⟨local_three_order v W hW hv (i+1) (Nat.succ_pos i) g,fun e => hg (congrArg Subtype.val e)⟩
        have h₃ : 3 ∣ Nat.card (lowerSubgroup v L (i+1)) := h₂ ▸ orderOf_dvd_natCard g
        have h₄ := swan_three_group_card v W hv hW (i+1) (Nat.succ_pos i)
        have h₅ : 0 < Nat.card (lowerSubgroup v L (i+1)) :=
          Nat.pos_of_ne_zero (by intro e; have h := local_three_size v W hW hv (i+1); rw [e] at h; norm_num at h)
        unfold localSwanTerm
        rw [h₁,show Nat.log (auxiliaryPrime v) 1 = 0 by simp]
        change Nat.card (lowerSubgroup v L (i+1)) * (2-0) = 6
        omega
      _ = 6*m := by simp [mul_comm]
  · intro i _ hi
    exact local_swan_zero_at v W hW _ fun g hg => hm g (local_lower_subgroup_le v L _ _
      (Nat.succ_le_succ (by simpa [Finset.mem_range] using hi)) hg)

end SelmerRank.HigherRecord

