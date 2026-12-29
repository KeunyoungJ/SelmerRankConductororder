import SelmerRank.HigherHilbertTraceNorm

/-! Every norm-one element in the trace-compatible lattice is a
difference in the same lattice. -/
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

include hσ hd hn in
theorem hilbert_trace_difference_image : (U).map D = (P).map D := by
  refine le_antisymm (Subgroup.map_mono (hilbert_trace_le v d h hd n hn)) ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (hilbert_cayley_image v d h σ hσ hd n hn _).mp hz
  have h₁ : w (1-x) = 1 := by
    rw [sub_eq_add_neg,(w).map_add_eq_of_lt_left
      (by rw [(w).map_neg,map_one]; exact hx.trans_lt (residueThreshold_lt_one (by omega))),map_one]
  have h₀ : 1-x ≠ 0 := by intro he; rw [he,map_zero] at h₁; exact zero_ne_one h₁
  let t := x/(1-x)
  have ht : w t ≤ T n := by rw [map_div₀,h₁,div_one]; exact hx
  let y := i (1+t)+i t*r
  have hy : y ≠ 0 := by
    have he : y*(1-i x) = 1+i x*r := by
      unfold y t
      rw [map_add,map_one,map_div₀,map_sub,map_one]
      have h₂ : 1-i x ≠ 0 := by rw [←map_one i,←map_sub]; exact (map_ne_zero_iff _ (i).injective).mpr h₀
      field_simp
      ring
    exact fun eq => hilbert_cayley_denominator v d h x (he.symm.trans (by rw [eq,zero_mul]))
  refine ⟨Units.mk0 y hy,⟨1+t,t,by rwa [add_sub_cancel_left],ht,
    by rw [add_sub_cancel_left,sub_self,map_zero]; exact zero_le,rfl⟩,Units.ext ?_⟩
  rw [hilbert_cayley_value v d h σ hσ,hilbert_diff_value,Units.val_mk0,
    div_eq_div_iff hy (hilbert_cayley_denominator v d h x)]
  unfold y t
  rw [map_add σ,map_mul σ,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ,
    map_add,map_one,map_div₀,map_sub,map_one]
  have h₂ : 1-i x ≠ 0 := by rw [←map_one i,←map_sub]; exact (map_ne_zero_iff _ (i).injective).mpr h₀
  field_simp
  ring

include hσ hd hn in
theorem hilbert_trace_difference (hm : 2*e ≤ n) :
    (U).map D = U ⊓ (N).ker := by
  rw [hilbert_trace_difference_image v d h σ hσ hd n hn]
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (hilbert_cayley_image v d h σ hσ hd n hn _).mp hz
    refine ⟨?_,hilbert_cayley_ker v d h σ hσ _⟩
    let u := d.val*t^2
    have ht' : w t < 1 := ht.trans_lt (residueThreshold_lt_one (by omega))
    have hu : w u ≤ w t := by
      unfold u
      rw [map_mul,map_pow,pow_two]
      exact (mul_le_of_le_one_left zero_le hd).trans (mul_le_of_le_one_left zero_le ht'.le)
    have he : w (1-u) = 1 := by
      rw [sub_eq_add_neg,(w).map_add_eq_of_lt_left (by rw [(w).map_neg,map_one]; exact hu.trans_lt ht'),map_one]
    have h₀ : 1-u ≠ 0 := by intro hz; rw [hz,map_zero] at he; exact zero_ne_one he
    refine ⟨(1+u)/(1-u),-(2*t)/(1-u),?_,?_,?_,?_⟩
    · rw [show (1+u)/(1-u)-1= 2*u/(1-u) by field_simp; ring,map_div₀,he,div_one]
      exact (hilbert_trace_error v n _ (hu.trans ht)).trans (residueThreshold_antitone (by omega))
    · rw [map_div₀,(w).map_neg,he,div_one]
      exact (hilbert_trace_error v n _ ht).trans (residueThreshold_antitone (by omega))
    · rw [show (1+u)/(1-u)-1- -(2*t)/(1-u) = (2*u+2*t)/(1-u) by field_simp; ring,map_div₀,he,div_one]
      exact ((w).map_add _ _).trans (max_le (hilbert_trace_error v n _ (hu.trans ht))
        (hilbert_trace_error v n _ ht))
    · have hi : 1-i u ≠ 0 := by rw [←map_one i,←map_sub]; exact (map_ne_zero_iff _ (i).injective).mpr h₀
      rw [hilbert_cayley_value v d h σ hσ,map_div₀,map_div₀,map_add,map_sub,map_one,map_neg,map_mul i (2:F) t,
        map_ofNat,div_eq_iff (hilbert_cayley_denominator v d h t)]
      field_simp
      unfold u
      rw [map_mul,map_pow,←quadraticRoot_sq d h]
      ring
  · rintro z ⟨⟨a,b,ha,hb,ht,hz⟩,hN⟩
    have he : z.val * σ z.val = 1 := congrArg Units.val hN
    rw [hz,map_add,map_mul,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ,
      mul_neg,←sub_eq_add_neg] at he
    have h₁ : a^2-d.val*b^2=1 := by
      apply (i).injective
      rw [map_sub,map_pow,map_mul,map_pow,←quadraticRoot_sq d h,map_one,←he]
      ring
    have h₂ : w (a-1) ≤ T (n+e) := by
      have hp : w (a^2-1) ≤ T (n+e+e) := by
        rw [show a^2-1=d.val*b^2 by linear_combination h₁,map_mul,map_pow]
        refine (mul_le_of_le_one_left zero_le hd).trans ?_
        have hx := pow_le_pow_left₀ zero_le hb 2
        rw [residueThreshold_pow] at hx
        exact hx.trans (residueThreshold_antitone (by omega))
      rw [hilbert_square_depth v n hn _ ha,←residueThreshold_mul,
        mul_le_mul_iff_left₀ (show 0 < T e from WithZero.exp_pos)] at hp
      exact hp
    have h₃ : w b ≤ T (n+e) := by
      rw [show b=(a-1)-(a-1-b) by ring]
      exact ((w).map_sub _ _).trans (max_le h₂ ht)
    obtain ⟨h₄,_⟩ := hilbert_cayley_bounds v n hn a b ha hb
    refine (hilbert_cayley_image v d h σ hσ hd n hn _).mpr
      ⟨-b/(1+a),?_,hilbert_cayley_inverse v d h σ hσ a b z hz hN h₄⟩
    rw [map_div₀,(w).map_neg,show w (1+a) = T e by
      rw [show 1+a=2+(a-1) by ring,(w).map_add_eq_of_lt_left,hilbert_two_value]
      rw [hilbert_two_value]
      exact ha.trans_lt (by rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]; omega),
      div_le_iff₀ WithZero.exp_pos,residueThreshold_mul]
    exact h₃

end SelmerRank.HigherRecord

