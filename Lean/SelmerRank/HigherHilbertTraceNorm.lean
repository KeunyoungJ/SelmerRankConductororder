import SelmerRank.HigherHilbertLattice

/-! The trace-compatible subgroup has trivial fixed and
anti-invariant cohomology in the norm and difference directions. -/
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

local notation "U" => hilbertTrace v d h hd n hn

theorem hilbert_trace_le : U ≤ P := by
  rintro x ⟨a,b,ha,hb,_,hx⟩
  exact ⟨a,b,ha,hb,hx⟩

include hσ in
theorem hilbert_trace_fixed :
    U ⊓ (D).ker = (hilbertLevel v (n+e) (by omega)).map j := by
  ext x
  constructor
  · rintro ⟨⟨a,b,ha,hb,ht,hx⟩,hz⟩
    have he : σ x.val = x.val := (div_eq_one_iff_eq x.ne_zero).mp
      ((hilbert_diff_value _ _ _ _).symm.trans (congrArg Units.val hz))
    rw [hx,map_add,map_mul,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ] at he
    have h₂ : i b*r = 0 := by
      let : CharZero L := charZero_of_injective_algebraMap (i).injective
      linear_combination -he / 2
    have hb₀ : b = 0 := (map_eq_zero_iff _ (i).injective).mp
      ((mul_eq_zero.mp h₂).resolve_right (quadraticRoot_ne_zero d h))
    rw [hb₀,sub_zero] at ht
    rw [h₂,add_zero] at hx
    have ha₀ : a ≠ 0 := fun he' => x.ne_zero (hx.trans (by rw [he',map_zero]))
    exact ⟨Units.mk0 a ha₀,ht,Units.ext hx.symm⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a.val,0,(show w (a.val-1) ≤ T (n+e) from ha).trans (residueThreshold_antitone (by omega)),
      by rw [map_zero]; exact zero_le,by rw [sub_zero]; exact ha,by simp⟩,?_⟩
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [hilbert_diff_value]
    change σ (i a.val)/i a.val = 1
    rw [σ.commutes,div_self ((map_ne_zero_iff _ (i).injective).mpr a.ne_zero)]

include hσ hd hn in
theorem hilbert_trace_norm : (U).map N = U ⊓ (D).ker := by
  rw [hilbert_trace_fixed v d h σ hσ hd n hn,←hilbert_small_norm v d h σ hσ hd n hn]
  refine le_antisymm (Subgroup.map_mono (hilbert_trace_le v d h hd n hn)) ?_
  rw [hilbert_small_norm v d h σ hσ hd n hn]
  rintro _ ⟨a,ha,rfl⟩
  have hc : w (1-d.val) ≤ 1 := ((w).map_sub _ _).trans (max_le (map_one _).le hd)
  obtain ⟨t,ht,he⟩ := hilbert_trace_lift v n hn _ (a.val-1) hc ha
  let z := i (1+t)+i t*r
  have hz : z * σ z = i a.val := by
    unfold z
    rw [map_add σ,map_mul σ,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ,
      show a.val=(1+t)^2-d.val*t^2 by linear_combination -he,
      map_sub,map_pow,map_mul,map_pow,←quadraticRoot_sq d h]
    ring
  have h₀ : z ≠ 0 := fun hzero => (map_ne_zero_iff _ (i).injective |>.mpr a.ne_zero)
    (hz.symm.trans (by rw [hzero,zero_mul]))
  refine ⟨Units.mk0 _ h₀,⟨1+t,t,by rwa [add_sub_cancel_left],ht,?_,rfl⟩,Units.ext hz⟩
  rw [add_sub_cancel_left,sub_self,map_zero]
  exact zero_le

end SelmerRank.HigherRecord

