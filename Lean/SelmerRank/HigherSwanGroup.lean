import SelmerRank.HigherSwanIntegral

/-! Lower ramification groups and their restrictions to smaller groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : Type) [Field L] [Algebra (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "J" => Ideal.jacobson (⊥ : Ideal B)

theorem local_lower_iff (i : ℕ) (σ : L ≃ₐ[LocalField v] L) :
    σ ∈ localLowerGroup v L i ↔ ∀ x, localIntegralMap v L σ x - x ∈ (J)^(i+1) := by
  constructor
  · intro h x
    obtain ⟨y,hy,he⟩ := h x
    exact (Subtype.ext he.symm : localIntegralMap v L σ x - x = y).symm ▸ hy
  · exact fun h x => ⟨_,h x,rfl⟩

def lowerSubgroup (i : ℕ) : Subgroup (L ≃ₐ[LocalField v] L) where
  carrier := localLowerGroup v L i
  one_mem' := fun x => ⟨0,zero_mem _,by change (0:L) = x.val - x.val; rw [sub_self]⟩
  mul_mem' := by
    intro a b ha hb
    rw [local_lower_iff] at ha hb ⊢
    intro x
    have h := ((J)^(i+1)).add_mem (ha (localIntegralMap v L b x)) (hb x)
    rw [sub_add_sub_cancel] at h
    exact h
  inv_mem' := by
    intro a ha
    rw [local_lower_iff] at ha ⊢
    intro x
    have h := ((J)^(i+1)).neg_mem (ha (localIntegralMap v L a⁻¹ x))
    have he : localIntegralMap v L a (localIntegralMap v L a⁻¹ x) = x :=
      Subtype.ext (a.apply_symm_apply x.val)
    rw [he,neg_sub] at h
    exact h

theorem local_lower_subgroup_le (i j : ℕ) (h : i ≤ j) :
    lowerSubgroup v L j ≤ lowerSubgroup v L i := by
  intro σ hσ x
  obtain ⟨y,hy,he⟩ := hσ x
  exact ⟨y,Ideal.pow_le_pow_right (Nat.succ_le_succ h) hy,he⟩

theorem local_prime_unit (n : ℕ) (h : ¬ residueCharacteristic v ∣ n) :
    IsUnit (n:LocalIntegers v) := by
  rw [←IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
  exact mt ((CharP.cast_eq_zero_iff (LocalResidue v) (residueCharacteristic v) n).mp) h

end SelmerRank.HigherRecord

