import SelmerRank.HigherQuadricQuadruple

/-! Tate parameters extracted from a nonzero point killed by five. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

theorem tate_five_data (p q : F) (h : W.toAffine.Nonsingular p q)
    (h₅ : 5 • (Affine.Point.some p q h : W.toAffine.Point) = 0) :
    ∃ m u t : F, u ≠ 0 ∧ t ≠ 0 ∧ 2*m*q=3*p^2+W.a₄ ∧
      m^2-3*p=t*u^2 ∧ 2*m=(1-t)*u ∧ 2*q= -t*u^3 := by
  let P : W.toAffine.Point := .some p q h
  have hP : P ≠ 0 := by simp [P]
  have h₂ : 2 • P ≠ 0 := by
    intro e
    apply hP
    have h' : 5 • P = 0 := h₅
    rw [show (5:ℕ)=2*2+1 by rfl,add_nsmul,mul_nsmul,e,nsmul_zero,one_nsmul,zero_add] at h'
    exact h'
  have hq : q ≠ 0 := by
    intro e
    subst q
    apply h₂
    rw [two_nsmul,←neg_eq_iff_add_eq_zero,show P = _ from rfl,
      Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,neg_zero]
    exact ⟨rfl,rfl⟩
  let m := (3*p^2+W.a₄)/(2*q)
  let k := m^2-3*p
  have hm : 2*m*q=3*p^2+W.a₄ := by dsimp [m]; field_simp
  obtain ⟨h',e⟩ := marked_double_data W p q h hq m k hm rfl
  change 2 • P = _ at e
  have hk : k ≠ 0 := by
    intro hz
    have he : 2 • P = -P := by
      rw [e,show P = _ from rfl,Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
      simp [hz]
    have h₃ : 3 • P = 0 := by rw [show (3:ℕ)=2+1 by rfl,add_nsmul,one_nsmul,he,neg_add_cancel]
    apply h₂
    have h' : 5 • P = 0 := h₅
    rw [show (5:ℕ)=3+2 by rfl,add_nsmul,h₃,zero_add] at h'
    exact h'
  let u := -2*q/k
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hq) hk
  have he : P + 2 • P = -(2 • P) := by
    rw [←add_eq_zero_iff_eq_neg]
    have h : 5 • P = 0 := h₅
    rw [show (5:ℕ)=1+2+2 by rfl,add_nsmul,add_nsmul,one_nsmul] at h
    exact h
  rw [e,Affine.Point.neg_some] at he
  obtain ⟨h'',e'⟩ := shortPoint_add_formula W p q (p+k) (-(q+m*k)) h h'
    (by intro h; exact hk (by linear_combination -h))
  rw [show P = _ from rfl,e',Affine.Point.some.injEq] at he
  have hs : (q-(-(q+m*k)))/(p-(p+k)) = u-m := by
    dsimp only [u]
    rw [show p-(p+k) = -k by ring]
    field_simp
    ring
  have hₓ := he.1
  rw [hs] at hₓ
  have h₁ : u^2-2*m*u=k := by
    dsimp only [k] at hₓ ⊢
    linear_combination hₓ
  let t := k/u^2
  have ht : t ≠ 0 := div_ne_zero hk (pow_ne_zero _ hu)
  have hku : t*u^2=k := by dsimp only [t]; field_simp
  refine ⟨m,u,t,hu,ht,hm,hku.symm,?_,?_⟩
  · apply mul_right_cancel₀ hu
    linear_combination -h₁+hku
  · rw [neg_mul,show t*u^3=k*u by rw [pow_succ,←mul_assoc,hku]]
    dsimp [u]
    field_simp


end SelmerRank.HigherSiegel
