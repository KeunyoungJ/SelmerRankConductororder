import SelmerRank.HigherHilbertExtension
import SelmerRank.HigherHilbertLevel

/-! A small multiplicative subgroup in a quadratic extension,
described by congruences on its two coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "F" => LocalField v
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
local notation "w" => localValuation v
local notation "T" => residueThreshold
local notation "e" => localNatOrder v (2:LocalIntegers v)

theorem hilbert_near_norm (hd : w d.val ≤ 1) (n : ℕ) (hn : e < n) (a b : F)
    (ha : w (a-1) ≤ T n) (hb : w b ≤ T n) : w (a^2-d.val*b^2-1) ≤ T (n+e) := by
  rw [sub_right_comm]
  apply ((w).map_sub _ _).trans
  rw [hilbert_square_depth v n hn _ ha,map_mul,map_pow,←residueThreshold_mul]
  refine max_le (mul_le_mul' ha le_rfl) ((mul_le_of_le_one_left zero_le hd).trans ?_)
  have ht := pow_le_pow_left₀ zero_le hb 2
  rw [residueThreshold_pow,show 2*n=n+n by omega,←residueThreshold_mul] at ht
  exact ht.trans (mul_le_mul' le_rfl (residueThreshold_antitone hn.le))

theorem hilbert_near_product (hd : w d.val ≤ 1) (n : ℕ) (hn : 0 < n)
    (a b c u : F) (ha : w (a-1) ≤ T n) (hb : w b ≤ T n)
    (hc : w (c-1) ≤ T n) (hu : w u ≤ T n) :
    w (a*c+d.val*b*u-1) ≤ T n ∧ w (a*u+b*c) ≤ T n := by
  have ha' := hilbert_one_near v n hn _ ha
  have hc' := hilbert_one_near v n hn _ hc
  constructor
  · rw [add_sub_right_comm,show a*c-1 = a*(c-1)+(a-1) by ring]
    apply ((w).map_add _ _).trans
    rw [map_mul,map_mul]
    refine max_le (((w).map_add _ _).trans ?_) ?_
    · rw [map_mul,ha',one_mul]
      exact max_le hc ha
    exact (mul_le_of_le_one_left zero_le ((mul_le_of_le_one_left zero_le hd).trans
      (hb.trans (residueThreshold_lt_one hn).le))).trans hu
  · apply ((w).map_add _ _).trans
    rw [map_mul,map_mul,ha',hc',one_mul,mul_one]
    exact max_le hu hb

theorem hilbert_mul_coords (a b c u : F) :
    (i a+i b*r)*(i c+i u*r) = i (a*c+d.val*b*u)+i (a*u+b*c)*r := by
  rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,←quadraticRoot_sq d h]
  ring

theorem hilbert_near_inverse (hd : w d.val ≤ 1) (n : ℕ) (hn : e < n)
    (a b : F) (ha : w (a-1) ≤ T n) (hb : w b ≤ T n) :
    ∃ c u : F, w (c-1) ≤ T n ∧ w u ≤ T n ∧
      (i a+i b*r)*(i c+i u*r) = 1 := by
  let p := a^2-d.val*b^2
  have hp : w (p-1) ≤ T n :=
    (hilbert_near_norm v d hd n hn a b ha hb).trans (residueThreshold_antitone (by omega))
  have hp' := hilbert_one_near v n (by omega) _ hp
  have hp₀ : p ≠ 0 := by intro he; rw [he,map_zero] at hp'; exact zero_ne_one hp'
  refine ⟨a/p,-b/p,?_,?_,?_⟩
  · rw [show a/p-1 = (a-p)/p by field_simp,map_div₀,hp',div_one,
      show a-p = (a-1)-(p-1) by ring]
    exact ((w).map_sub _ _).trans (max_le ha hp)
  · rw [map_div₀,(w).map_neg,hp',div_one]
    exact hb
  · rw [hilbert_mul_coords v d h,show a*(a/p)+d.val*b*(-b/p)=1 by
      field_simp; unfold p; ring,show a*(-b/p)+b*(a/p)=0 by ring,map_one,map_zero,zero_mul,add_zero]

def hilbertSmall (hd : w d.val ≤ 1) (n : ℕ) (hn : e < n) : Subgroup Lˣ where
  carrier := {z | ∃ a b : F, w (a-1) ≤ T n ∧ w b ≤ T n ∧ z.val = i a+i b*r}
  one_mem' := ⟨1,0,by rw [sub_self,map_zero]; exact zero_le,by rw [map_zero]; exact zero_le,by simp⟩
  mul_mem' := by
    rintro z t ⟨a,b,ha,hb,hz⟩ ⟨c,u,hc,hu,ht⟩
    obtain ⟨h₁,h₂⟩ := hilbert_near_product v d hd n (by omega) a b c u ha hb hc hu
    exact ⟨_,_,h₁,h₂,by rw [Units.val_mul,hz,ht,hilbert_mul_coords v d h]⟩
  inv_mem' := by
    rintro z ⟨a,b,ha,hb,hz⟩
    obtain ⟨c,u,hc,hu,h₁⟩ := hilbert_near_inverse v d h hd n hn a b ha hb
    exact ⟨_,_,hc,hu,by rw [Units.val_inv_eq_inv_val,hz]; exact inv_eq_of_mul_eq_one_right h₁⟩

end SelmerRank.HigherRecord

