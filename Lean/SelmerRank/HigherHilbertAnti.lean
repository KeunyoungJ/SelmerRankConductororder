import SelmerRank.HigherHilbertCayley

/-! Comparison of the norm-one subgroup and the image of the
difference map at a fixed depth. -/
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

include hσ in
theorem hilbert_cayley_injective : Function.Injective (hilbertCayley v d h σ) := by
  intro x y he
  have hh := congrArg Units.val he
  rw [hilbert_cayley_value v d h σ hσ,hilbert_cayley_value v d h σ hσ,
    div_eq_div_iff (hilbert_cayley_denominator v d h x) (hilbert_cayley_denominator v d h y)] at hh
  let : CharZero L := charZero_of_injective_algebraMap (i).injective
  apply (i).injective
  apply mul_right_cancel₀ (quadraticRoot_ne_zero d h)
  linear_combination -hh/2

include hσ in
theorem hilbert_cayley_image (z : Lˣ) :
    z ∈ (P).map D ↔ ∃ x : F, w x ≤ T n ∧ hilbertCayley v d h σ x = z := by
  constructor
  · rintro ⟨u,⟨a,b,ha,hb,hu⟩,rfl⟩
    have ha' := hilbert_one_near v n (by omega) _ ha
    have ha₀ : a ≠ 0 := by intro he; rw [he,map_zero] at ha'; exact zero_ne_one ha'
    refine ⟨b/a,by rw [map_div₀,ha',div_one]; exact hb,Units.ext ?_⟩
    rw [hilbert_cayley_value v d h σ hσ,hilbert_diff_value,hu,map_add,map_mul,
      σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ,map_div₀]
    have h₀ : i a+i b*r ≠ 0 := by rw [←hu]; exact u.ne_zero
    have h₁ : 1+i b/i a*r ≠ 0 := by rw [←map_div₀]; exact hilbert_cayley_denominator v d h _
    rw [div_eq_div_iff h₁ h₀]
    have h₂ : i a ≠ 0 := (map_ne_zero_iff _ (i).injective).mpr ha₀
    field_simp
    ring
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨1,x,by rw [sub_self,map_zero]; exact zero_le,hx,by simp⟩,rfl⟩

include hσ hd hn in
theorem hilbert_cayley_quotient (x y : F) (hx : w x ≤ T (n-e)) (hy : w y ≤ T (n-e)) :
    hilbertCayley v d h σ x / hilbertCayley v d h σ y =
      hilbertCayley v d h σ ((x-y)/(1-d.val*x*y)) ∧ w (1-d.val*x*y) = 1 := by
  have hj : w (d.val*x*y) < 1 := by
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le hd).trans
      (hx.trans (residueThreshold_lt_one (by omega)).le))).trans_lt
        (hy.trans_lt (residueThreshold_lt_one (by omega)))
  have hw : w (1-d.val*x*y) = 1 := by
    rw [sub_eq_add_neg,(w).map_add_eq_of_lt_left (by rw [(w).map_neg,map_one]; exact hj),map_one]
  have hh : 1-d.val*x*y ≠ 0 := by intro he; rw [he,map_zero] at hw; exact zero_ne_one hw
  refine ⟨Units.ext ?_,hw⟩
  rw [Units.val_div_eq_div_val,hilbert_cayley_value v d h σ hσ,
    hilbert_cayley_value v d h σ hσ,hilbert_cayley_value v d h σ hσ,map_div₀,map_sub,map_sub,
    map_mul,map_mul,map_one,←quadraticRoot_sq d h]
  have h₀ : 1-i y*r ≠ 0 := by simpa [map_neg,neg_mul,sub_eq_add_neg] using
    hilbert_cayley_denominator v d h (-y)
  have h₁ : 1-r^2*i x*i y ≠ 0 := by
    rw [quadraticRoot_sq d h,←map_mul,←map_mul,←map_one i,←map_sub]
    exact (map_ne_zero_iff _ (i).injective).mpr hh
  have hx₀ := hilbert_cayley_denominator v d h x
  have hy₀ := hilbert_cayley_denominator v d h y
  rw [div_div_div_eq,show 1-(i x-i y)/(1-r^2*i x*i y)*r =
      (1-r^2*i x*i y-(i x-i y)*r)/(1-r^2*i x*i y) by rw [eq_div_iff h₁,sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ h₁,one_mul],
    show 1+(i x-i y)/(1-r^2*i x*i y)*r =
      (1-r^2*i x*i y+(i x-i y)*r)/(1-r^2*i x*i y) by rw [eq_div_iff h₁,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ h₁,one_mul],
    div_div_div_cancel_right₀ h₁]
  have h₄ : 1-r^2*i x*i y+(i x-i y)*r ≠ 0 := by
    rw [show 1-r^2*i x*i y+(i x-i y)*r = (1+i x*r)*(1-i y*r) by ring]
    exact mul_ne_zero hx₀ h₀
  rw [div_eq_div_iff (mul_ne_zero hx₀ h₀) h₄]
  ring

include hσ in
theorem hilbert_cayley_mem (x : F) (hx : w x ≤ T (n-e)) :
    hilbertCayley v d h σ x ∈ P ⊓ (N).ker := by
  refine ⟨?_,hilbert_cayley_ker v d h σ hσ _⟩
  let u := d.val*x^2
  have hx₁ : w x < 1 := hx.trans_lt (residueThreshold_lt_one (by omega))
  have hu : w u ≤ w x := by
    unfold u
    rw [map_mul,map_pow,pow_two]
    exact (mul_le_of_le_one_left zero_le hd).trans (mul_le_of_le_one_left zero_le hx₁.le)
  have he : w (1-u) = 1 := by
    rw [sub_eq_add_neg,(w).map_add_eq_of_lt_left (by rw [(w).map_neg,map_one]; exact hu.trans_lt hx₁),map_one]
  have h₀ : 1-u ≠ 0 := by intro hz; rw [hz,map_zero] at he; exact zero_ne_one he
  have ht : T e * T (n-e) = T n := by rw [residueThreshold_mul,Nat.add_sub_of_le hn.le]
  refine ⟨(1+u)/(1-u),-(2*x)/(1-u),?_,?_,?_⟩
  · rw [show (1+u)/(1-u)-1= 2*u/(1-u) by field_simp; ring,map_div₀,he,div_one,map_mul,
      hilbert_two_value]
    exact (mul_le_mul' le_rfl (hu.trans hx)).trans_eq ht
  · rw [map_div₀,(w).map_neg,he,div_one,map_mul,hilbert_two_value]
    exact (mul_le_mul' le_rfl hx).trans_eq ht
  · have hi : 1-i u ≠ 0 := by rw [←map_one i,←map_sub]; exact (map_ne_zero_iff _ (i).injective).mpr h₀
    rw [hilbert_cayley_value v d h σ hσ,map_div₀,map_div₀,map_add,map_sub,map_one,map_neg,map_mul i (2:F) x,
      map_ofNat,div_eq_iff (hilbert_cayley_denominator v d h x)]
    field_simp
    unfold u
    rw [map_mul,map_pow,←quadraticRoot_sq d h]
    ring

include hσ in
theorem hilbert_small_diff_index :
    unitIndex P D N = Nat.card (LocalIntegers v ⧸ localResidueIdeal v e) := by
  apply hilbert_parameter_index v _ _ (n-e) e (hilbertCayley v d h σ)
  · exact hilbert_cayley_mem v d h σ hσ hd n hn
  · exact hilbert_cayley_surjective v d h σ hσ hd n hn
  · intro x y hx hy
    obtain ⟨h₁,h₂⟩ := hilbert_cayley_quotient v d h σ hσ hd n hn x y hx hy
    rw [h₁,hilbert_cayley_image v d h σ hσ hd n hn,Nat.sub_add_cancel hn.le]
    constructor
    · rintro ⟨t,ht,he⟩
      rw [hilbert_cayley_injective v d h σ hσ he,map_div₀,h₂,div_one] at ht
      exact ht
    · intro ht
      exact ⟨_,by rw [map_div₀,h₂,div_one]; exact ht,rfl⟩
end SelmerRank.HigherRecord

