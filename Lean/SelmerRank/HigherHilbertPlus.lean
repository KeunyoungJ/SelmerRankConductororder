import SelmerRank.HigherHilbertSmall
import SelmerRank.HigherHilbertParameter

/-! Fixed elements and norms of the small subgroup are the principal
units at depths n and n + ord(2), respectively. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)
local notation "F" => LocalField v
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
local notation "w" => localValuation v
local notation "T" => residueThreshold
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "P" => hilbertSmall v d h hd n hn
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F L))
local notation "N" => hilbertNorm d h σ
local notation "D" => hilbertDiff d h σ

theorem hilbert_scalar_embedding : Function.Injective (j : Fˣ →* Lˣ) := by
  intro a b he
  exact Units.ext ((i).injective (congrArg Units.val he))

include hσ in
theorem hilbert_small_fixed :
    P ⊓ (D).ker = (hilbertLevel v n (by omega)).map j := by
  ext x
  constructor
  · rintro ⟨⟨a,b,ha,hb,hx⟩,hz⟩
    have ht : σ x.val = x.val := (div_eq_one_iff_eq x.ne_zero).mp
      ((hilbert_diff_value _ _ _ _).symm.trans (congrArg Units.val hz))
    have h₁ : i a = x.val := by
      rw [hx] at ht
      rw [map_add,map_mul,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ] at ht
      have h₂ : i b * r = 0 := by
        let : CharZero L := charZero_of_injective_algebraMap (i).injective
        linear_combination -ht / 2
      rw [hx,h₂,add_zero]
    have ha₀ : a ≠ 0 := fun he => x.ne_zero (h₁.symm.trans (by rw [he,map_zero]))
    exact ⟨Units.mk0 a ha₀,ha,Units.ext h₁⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a.val,0,ha,by rw [map_zero]; exact zero_le,by simp⟩,?_⟩
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [hilbert_diff_value]
    change σ (i a.val)/i a.val = 1
    rw [σ.commutes,div_self ((map_ne_zero_iff _ (i).injective).mpr a.ne_zero)]

include hσ in
theorem hilbert_small_norm :
    (P).map N = (hilbertLevel v (n+e) (by omega)).map j := by
  ext z
  constructor
  · rintro ⟨x,⟨a,b,ha,hb,hx⟩,rfl⟩
    have hp : w (a^2-d.val*b^2-1) ≤ T (n+e) := hilbert_near_norm v d hd n hn a b ha hb
    have hp₀ : a^2-d.val*b^2 ≠ 0 := by
      have ht := hilbert_one_near v _ (by omega) _ hp
      intro he
      rw [he,map_zero] at ht
      exact zero_ne_one ht
    refine ⟨Units.mk0 _ hp₀,hp,Units.ext ?_⟩
    change i (a^2-d.val*b^2) = x.val * σ x.val
    rw [hx,map_add,map_mul,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ,
      map_sub,map_pow,map_mul,map_pow,←quadraticRoot_sq d h]
    ring
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,he⟩ := hilbert_square_lift v n hn a ha
    refine ⟨(j) b,⟨b.val,0,hb,by rw [map_zero]; exact zero_le,by simp⟩,Units.ext ?_⟩
    change i b.val * σ (i b.val) = i a.val
    rw [σ.commutes,←map_mul,←pow_two,←Units.val_pow_eq_pow_val,he]

include hσ in
theorem hilbert_small_norm_index :
    unitIndex P N D = Nat.card (LocalIntegers v ⧸ localResidueIdeal v e) := by
  rw [unitIndex,hilbert_small_norm v d h σ hσ hd n hn,hilbert_small_fixed v d h σ hσ hd n hn,
    Subgroup.relIndex_map_map_of_injective _ _ (hilbert_scalar_embedding v d h)]
  exact hilbert_level_index v n e (by omega)

end SelmerRank.HigherRecord

