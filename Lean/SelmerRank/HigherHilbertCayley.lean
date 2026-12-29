import SelmerRank.HigherHilbertPlus

/-! The Cayley parameter on the norm-one subgroup shifts the
congruence depth by the order of two. -/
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

theorem hilbert_cayley_denominator (x : F) : 1 + i x * r ≠ 0 := by
  intro he
  have hz : x ≠ 0 := by intro hx; rw [hx,map_zero,zero_mul,add_zero] at he; exact one_ne_zero he
  apply h (-1/x)
  apply (i).injective
  rw [map_pow,map_div₀,map_neg,map_one,←quadraticRoot_sq d h,
    show -1 / i x = r from (div_eq_iff ((map_ne_zero_iff _ (i).injective).mpr hz)).mpr
      (by rw [mul_comm]; linear_combination -he)]

def hilbertCayley (x : F) : Lˣ := (D) (Units.mk0 _ (hilbert_cayley_denominator v d h x))

include hσ in
theorem hilbert_cayley_value (x : F) :
    (hilbertCayley v d h σ x).val = (1-i x*r)/(1+i x*r) := by
  rw [hilbertCayley,hilbert_diff_value,Units.val_mk0,map_add,map_one,map_mul,σ.commutes,
    quadraticRoot_aut_neg d h σ hσ,mul_neg,sub_eq_add_neg]

include hσ in
theorem hilbert_cayley_ker (x : F) : hilbertCayley v d h σ x ∈ (N).ker := by
  rw [←hilbert_norm_kernel d h σ hσ]
  exact ⟨_,rfl⟩

include hσ in
theorem hilbert_cayley_inverse (a b : F) (z : Lˣ) (hz : z.val = i a+i b*r)
    (he : z ∈ (N).ker) (ha : 1+a ≠ 0) :
    hilbertCayley v d h σ (-b/(1+a)) = z := by
  have hn : z.val * σ z.val = 1 := congrArg Units.val he
  rw [hz,map_add,map_mul,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ] at hn
  apply Units.ext
  rw [hilbert_cayley_value v d h σ hσ,hz,div_eq_iff (hilbert_cayley_denominator v d h _),
    map_div₀,map_add,map_one,map_neg]
  have hn' : 1 + i a ≠ 0 := by
    rw [←map_one i,←map_add]
    exact (map_ne_zero_iff _ (i).injective).mpr ha
  field_simp
  linear_combination -hn

include hn in
theorem hilbert_cayley_bounds (a b : F) (ha : w (a-1) ≤ T n) (hb : w b ≤ T n) :
    1+a ≠ 0 ∧ w (-b/(1+a)) ≤ T (n-e) := by
  have he : w (1+a) = T e := by
    rw [show 1+a = 2+(a-1) by ring,(w).map_add_eq_of_lt_left,hilbert_two_value]
    rw [hilbert_two_value]
    exact ha.trans_lt (by rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]; omega)
  refine ⟨fun hz => ?_,?_⟩
  · rw [hz,map_zero] at he
    exact WithZero.exp_ne_zero he.symm
  rw [map_div₀,(w).map_neg,he,div_le_iff₀ WithZero.exp_pos,residueThreshold_mul,
    Nat.sub_add_cancel hn.le]
  exact hb

include hσ in
theorem hilbert_cayley_surjective (z : Lˣ) (hz : z ∈ P ⊓ (N).ker) :
    ∃ x : F, w x ≤ T (n-e) ∧ hilbertCayley v d h σ x = z := by
  obtain ⟨a,b,ha,hb,hx⟩ := hz.1
  obtain ⟨h₁,h₂⟩ := hilbert_cayley_bounds v n hn a b ha hb
  exact ⟨_,h₂,hilbert_cayley_inverse v d h σ hσ a b z hx hz.2 h₁⟩

end SelmerRank.HigherRecord

