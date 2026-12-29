import SelmerRank.HigherHilbertAnti

/-! A trace-compatible local lattice. The two coordinates agree
modulo one extra factor of two. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
local notation "F" => LocalField v
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
local notation "w" => localValuation v
local notation "T" => residueThreshold
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F L))
local notation "N" => hilbertNorm d h σ
local notation "D" => hilbertDiff d h σ

theorem hilbert_trace_lift (m : ℕ) (hm : e < m) (c x : F)
    (hc : w c ≤ 1) (hx : w x ≤ T (m+e)) :
    ∃ t : F, w t ≤ T m ∧ 2*t+c*t^2 = x := by
  have h₂ : (2:F) ≠ 0 := by norm_num
  by_cases h : c = 0
  · refine ⟨x/2,?_,by rw [h,zero_mul,add_zero,mul_div_cancel₀ _ h₂]⟩
    rw [map_div₀,hilbert_two_value,div_le_iff₀ WithZero.exp_pos,residueThreshold_mul]
    exact hx
  let u := c*x/2^2
  have hu : w u ≤ T 1 := by
    unfold u
    rw [map_div₀,map_mul,map_pow,hilbert_two_value,residueThreshold_pow,
      div_le_iff₀ WithZero.exp_pos,residueThreshold_mul]
    exact ((mul_le_of_le_one_left zero_le hc).trans hx).trans (residueThreshold_antitone (by omega))
  obtain ⟨z,hz⟩ := localSquareLift v u hu
  obtain ⟨y,hy,h₁⟩ : ∃ y : F, y+y^2=u ∧ w y < 1 := by
    by_cases hz' : w z < 1
    · exact ⟨z,hz,hz'⟩
    have h₀ : w z = 1 := by
      by_contra h'
      have he : 1 < w z := lt_of_le_of_ne (le_of_not_gt hz') (Ne.symm h')
      have hh : w (1+z) = w z := by
        rw [(w).map_add_eq_of_lt_right (by rwa [map_one])]
      have h₁ : w u = w z * w z := by
        rw [←hz,show z+z^2=z*(1+z) by ring,map_mul,hh]
      exact ((one_le_mul_of_one_le_of_one_le he.le he.le).trans_eq h₁.symm).not_gt
        (hu.trans_lt (residueThreshold_lt_one (by decide)))
    refine ⟨-1-z,by linear_combination hz,?_⟩
    have hw : w z * w (1+z) = w u := by rw [←hz,←map_mul]; ring_nf
    rw [h₀,one_mul] at hw
    rw [show -1-z=-(1+z) by ring,(w).map_neg,hw]
    exact hu.trans_lt (residueThreshold_lt_one (by decide))
  have he : w y = w u := by
    rw [←hy,show y+y^2=(1+y)*y by ring,map_mul,(w).map_add_eq_of_lt_left (by rwa [map_one]),
      map_one,one_mul]
  refine ⟨2*y/c,?_,?_⟩
  · rw [map_div₀,map_mul,he,hilbert_two_value,div_le_iff₀ ((w).pos_iff.mpr h)]
    unfold u
    rw [map_div₀,map_mul,map_pow,hilbert_two_value,mul_div_assoc',
      div_le_iff₀ WithZero.exp_pos]
    have h₃ := residueThreshold_mul m e
    have h₄ : T e * (w c * w x) ≤ T m * w c * T e^2 := by
      exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl hx)).trans_eq (by rw [←h₃,pow_two]; ac_rfl)
    exact h₄
  · unfold u at hy
    field_simp at hy ⊢
    linear_combination hy

theorem hilbert_trace_error (m : ℕ) (z : F)
    (hz : w z ≤ T m) : w (2*z) ≤ T (m+e) := by
  rw [map_mul,hilbert_two_value,←residueThreshold_mul,mul_comm]
  exact mul_le_mul' hz le_rfl

theorem hilbert_trace_product (m : ℕ) (hm : e < m) (x y : F)
    (hx : w x ≤ T m) (hy : w y ≤ T m) : w (x*y) ≤ T (m+e) := by
  rw [map_mul,←residueThreshold_mul]
  exact mul_le_mul' hx (hy.trans (residueThreshold_antitone hm.le))

def hilbertTrace (hd : w d.val ≤ 1) (n : ℕ) (hn : e < n) : Subgroup Lˣ where
  carrier := {x | ∃ a b : F, w (a-1) ≤ T n ∧ w b ≤ T n ∧ w (a-1-b) ≤ T (n+e) ∧ x.val = i a+i b*r}
  one_mem' := ⟨1,0,by rw [sub_self,map_zero]; exact zero_le,by rw [map_zero]; exact zero_le,
    by rw [sub_self,sub_zero,map_zero]; exact zero_le,by simp⟩
  mul_mem' := by
    rintro x y ⟨a,b,ha,hb,ht,hx⟩ ⟨c,u,hc,hu,hs,hy⟩
    obtain ⟨h₁,h₂⟩ := hilbert_near_product v d hd n (by omega) a b c u ha hb hc hu
    refine ⟨_,_,h₁,h₂,?_,by rw [Units.val_mul,hx,hy,hilbert_mul_coords v d h]⟩
    rw [show a*c+d.val*b*u-1-(a*u+b*c)=(a-1-b)+(c-1-u)+
      ((a-1)*(c-1)-(a-1)*u) + (d.val*b*u-b*(c-1)) by ring]
    refine ((w).map_add _ _).trans (max_le (((w).map_add _ _).trans (max_le
      (((w).map_add _ _).trans (max_le ht hs)) ?_)) ?_)
    · exact ((w).map_sub _ _).trans (max_le (hilbert_trace_product v n hn _ _ ha hc)
        (hilbert_trace_product v n hn _ _ ha hu))
    · exact ((w).map_sub _ _).trans (max_le (hilbert_trace_product v n hn _ _
        (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hd).trans hb) hu)
        (hilbert_trace_product v n hn _ _ hb hc))
  inv_mem' := by
    rintro x ⟨a,b,ha,hb,ht,hx⟩
    let p := a^2-d.val*b^2
    have hp := hilbert_near_norm v d hd n hn a b ha hb
    have hp' := hilbert_one_near v (n+e) (by omega) _ hp
    have h₀ : p ≠ 0 := fun he => by
      change w p = 1 at hp'
      rw [he,map_zero] at hp'
      exact zero_ne_one hp'
    refine ⟨a/p,-b/p,?_,?_,?_,?_⟩
    · rw [show a/p-1=(a-p)/p by field_simp,map_div₀,hp',div_one,show a-p=(a-1)-(p-1) by ring]
      exact ((w).map_sub _ _).trans (max_le ha (hp.trans (residueThreshold_antitone (by omega))))
    · rw [map_div₀,(w).map_neg,hp',div_one]
      exact hb
    · rw [show a/p-1- -b/p = ((a-1-b)+2*b-(p-1))/p by field_simp; ring,map_div₀,hp',div_one]
      exact ((w).map_sub _ _).trans (max_le (((w).map_add _ _).trans
        (max_le ht (hilbert_trace_error v n _ hb))) hp)
    · rw [Units.val_inv_eq_inv_val,hx]
      apply inv_eq_of_mul_eq_one_right
      rw [hilbert_mul_coords v d h,show a*(a/p)+d.val*b*(-b/p)=1 by
        field_simp; unfold p; ring,show a*(-b/p)+b*(a/p)=0 by ring,map_one,map_zero,zero_mul,add_zero]
end SelmerRank.HigherRecord

