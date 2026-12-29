import SelmerRank.HigherHilbertTransfer
import SelmerRank.QuadraticPointSplitting
import SelmerRank.QuadraticNorm

/-! The quadratic norm and the difference on the multiplicative group. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open SelmerRank.CubicNormIndex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ r : F, r^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h

theorem hilbert_nontrivial_aut : ∃ σ : L ≃ₐ[F] L, σ ≠ 1 := by
  by_contra! he
  let : Unique (L ≃ₐ[F] L) := ⟨⟨1⟩,he⟩
  have ht := IsGalois.card_aut_eq_finrank (F:=F) (E:=QuadraticField d h)
  rw [quadraticField_finrank,Nat.card_unique] at ht
  omega

variable (σ : QuadraticField d h ≃ₐ[F] QuadraticField d h) (hσ : σ ≠ 1)

include hσ in
theorem hilbert_fixed_field (x : L) (hx : σ x = x) : ∃ a : F, i a = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) x).mpr
  intro τ
  by_cases hτ : τ = 1
  · rw [hτ]; rfl
  have he : τ = σ := AlgEquiv.coe_toAlgHom_injective
    (AdjoinRoot.algHom_ext ((quadraticRoot_aut_neg d h τ hτ).trans
      (quadraticRoot_aut_neg d h σ hσ).symm))
  rw [he,hx]

omit [CharZero F] in
include hσ in
theorem hilbert_involutive : ∀ x : L, σ (σ x) = x := by
  have he : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id F L := AdjoinRoot.algHom_ext
    (by
      change σ (σ r) = r
      rw [quadraticRoot_aut_neg d h σ hσ,map_neg,quadraticRoot_aut_neg d h σ hσ,neg_neg])
  exact fun x => DFunLike.congr_fun he x

include hσ in
theorem hilbert_coordinates (x : L) :
    ∃ a b : F, x = i a + i b * r ∧ σ x = i a - i b * r := by
  have hr := quadraticRoot_aut_neg d h σ hσ
  have hi := hilbert_involutive d h σ hσ
  let : CharZero L := charZero_of_injective_algebraMap (i).injective
  have hd : (r:L) ≠ 0 := fun he => (map_ne_zero_iff _ (i).injective |>.mpr d.ne_zero)
    (by rw [←quadraticRoot_sq d h,he]; simp)
  obtain ⟨a,ha⟩ := hilbert_fixed_field d h σ hσ ((x+σ x)/2) (by rw [map_div₀,map_add,hi,map_ofNat,add_comm])
  obtain ⟨b,hb⟩ := hilbert_fixed_field d h σ hσ ((x-σ x)/(2*r)) (by
    rw [map_div₀,map_sub,hi,map_mul,map_ofNat,hr,←neg_sub,mul_neg,neg_div_neg_eq])
  refine ⟨a,b,?_,?_⟩ <;> rw [ha,hb] <;> field_simp <;> ring

def hilbertNorm : Lˣ →* Lˣ where
  toFun x := x * Units.map σ.toRingEquiv.toMonoidHom x
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; ac_rfl

def hilbertDiff : Lˣ →* Lˣ := cyclicDiff (Units.map σ.toRingEquiv.toMonoidHom)

omit [CharZero F] in
theorem hilbert_diff_value (x : Lˣ) : (hilbertDiff d h σ x).val = σ x.val / x.val := by
  change (Units.map σ.toRingEquiv.toMonoidHom x / x).val = _
  rw [Units.val_div_eq_div_val]
  rfl

omit [CharZero F] in
include hσ in
theorem hilbert_norm_fixed : (hilbertNorm d h σ).range ≤ (hilbertDiff d h σ).ker := by
  rintro _ ⟨x,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change Units.map σ.toRingEquiv.toMonoidHom _ / _ = 1
  rw [div_eq_one]
  apply Units.ext
  change σ (x.val * σ x.val) = x.val * σ x.val
  rw [map_mul,hilbert_involutive d h σ hσ,mul_comm]

omit [CharZero F] in
include hσ in
theorem hilbert_norm_kernel : (hilbertDiff d h σ).range = (hilbertNorm d h σ).ker := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change (hilbertDiff d h σ z).val * σ (hilbertDiff d h σ z).val = 1
    rw [hilbert_diff_value]
    rw [map_div₀,hilbert_involutive d h σ hσ]
    field_simp
  · intro hx
    have hn : x.val * σ x.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
    by_cases h₀ : x.val = -1
    · refine ⟨Units.mk0 r (quadraticRoot_ne_zero d h),Units.ext ?_⟩
      rw [hilbert_diff_value]
      change σ r / r = x.val
      rw [quadraticRoot_aut_neg d h σ hσ,h₀,neg_div,div_self (quadraticRoot_ne_zero d h)]
    · have hy : 1+σ x.val ≠ 0 := by
        intro he
        apply h₀
        rw [show σ x.val = -1 by linear_combination he] at hn
        linear_combination -hn
      refine ⟨Units.mk0 _ hy,Units.ext ?_⟩
      rw [hilbert_diff_value]
      change σ (1+σ x.val) / (1+σ x.val) = x.val
      rw [map_add,map_one,hilbert_involutive d h σ hσ,div_eq_iff hy,mul_add,hn,mul_one,add_comm]

include hσ in
theorem quadratic_norm_local (a : Fˣ) :
    Units.map (RingHom.toMonoidHom (algebraMap F L)) a ∈ (hilbertNorm d h σ).range ↔ a ∈ quadraticNorms d := by
  have he (x : L) (b c : F) (hx : x = algebraMap F L b + algebraMap F L c * quadraticRoot d h)
      (hy : σ x = algebraMap F L b - algebraMap F L c * quadraticRoot d h) :
      x * σ x = algebraMap F L (b^2 - d.val * c^2) := by
    rw [hy,hx,map_sub,map_mul,map_pow,map_pow,←quadraticRoot_sq d h]
    ring
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,c,hb,hc⟩ := hilbert_coordinates d h σ hσ x.val
    exact ⟨b,c,(algebraMap F L).injective ((he _ _ _ hb hc).symm.trans (congrArg Units.val hx))⟩
  · rintro ⟨b,c,hb⟩
    let x := algebraMap F L b + algebraMap F L c * quadraticRoot d h
    have hy : σ x = algebraMap F L b - algebraMap F L c * quadraticRoot d h := by
      unfold x
      rw [map_add,map_mul,σ.commutes,σ.commutes,
        quadraticRoot_aut_neg d h σ hσ,mul_neg,sub_eq_add_neg]
    have ht : x * σ x = algebraMap F L a.val := (he _ _ _ rfl hy).trans (congrArg _ hb)
    have h₀ : x * σ x ≠ 0 := ht ▸ (map_ne_zero_iff _ (algebraMap F L).injective).mpr a.ne_zero
    exact ⟨Units.mk0 x (mul_ne_zero_iff.mp h₀).1,Units.ext ht⟩

include hσ in
theorem hilbert_norm_index :
    (quadraticNorms d).index = (hilbertNorm d h σ).range.relIndex (hilbertDiff d h σ).ker := by
  let j := Units.map (algebraMap F L).toMonoidHom
  have hj : j.range = (hilbertDiff d h σ).ker := by
    ext x
    rw [MonoidHom.mem_range,MonoidHom.mem_ker]
    constructor
    · rintro ⟨a,rfl⟩
      apply Units.ext
      rw [hilbert_diff_value]
      change (σ (i a.val) / i a.val) = 1
      rw [σ.commutes,div_self ((map_ne_zero_iff _ (i).injective).mpr a.ne_zero)]
    · intro he
      have hx : σ x.val / x.val = 1 := (hilbert_diff_value _ _ _ _).symm.trans (congrArg Units.val he)
      obtain ⟨a,ha⟩ := hilbert_fixed_field d h σ hσ x.val ((div_eq_one_iff_eq x.ne_zero).mp hx)
      exact ⟨Units.mk0 a (fun e => x.ne_zero (ha.symm.trans (by rw [e,map_zero]))),Units.ext ha⟩
  have hn : quadraticNorms d = (hilbertNorm d h σ).range.comap j := by
    ext a
    exact (quadratic_norm_local d h σ hσ a).symm
  rw [hn,Subgroup.index_comap,hj]
end SelmerRank.HigherRecord

