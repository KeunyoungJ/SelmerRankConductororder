import SelmerRank.HigherQuadricQuadruple

/-! On the marked quintic the successive additions of Q can be
computed in Tate coordinates before returning to short form. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

omit [CharZero F] in
theorem marked_tate_add (p q : F) (hp : W.toAffine.Nonsingular p q)
    (m u j t X Y Z V : F) (hu : u ≠ 0) (hX : X ≠ 0) (hk : m^2-3*p=t*u^2)
    (hm : 2*m*q=3*p^2+W.a₄) (hj : 2*m=j*u) (hq : 2*q= -t*u^3)
    (h : W.toAffine.Nonsingular (p+u^2*X) (q+m*u^2*X+u^3*Y))
    (hz : Z*X^2 = t*Y) (hv : V*X = t*X-(j*X+Y)*Z) :
    ∃ h' : W.toAffine.Nonsingular (p+u^2*Z) (q+m*u^2*Z+u^3*V),
      (Affine.Point.some p q hp : W.toAffine.Point) +
        .some (p+u^2*X) (q+m*u^2*X+u^3*Y) h =
        .some (p+u^2*Z) (q+m*u^2*Z+u^3*V) h' := by
  have he := shortPoint_equation W _ _ h
  have h₀ := shortPoint_equation W _ _ hp
  have hT : Y*(Y+j*X-t) = X^2*(X-t) := by
    apply mul_right_cancel₀ (pow_ne_zero 6 hu)
    unfold shortRhs at he h₀
    linear_combination he-h₀-u^2*X*hm-u^4*X^2*hk-u^5*X*Y*hj-u^3*Y*hq
  obtain ⟨h',e⟩ := shortPoint_add_formula W _ _ _ _ hp h (by
    intro he
    exact (mul_ne_zero (pow_ne_zero 2 hu) hX) (by linear_combination -he))
  have hs : (q-(q+m*u^2*X+u^3*Y))/(p-(p+u^2*X)) = m+u*(Y/X) := by
    rw [show p-(p+u^2*X)= -(u^2*X) by ring]
    field_simp
    ring
  have hx : (m+u*(Y/X))^2-p-(p+u^2*X)=p+u^2*Z := by
    field_simp
    linear_combination X^2*hk+u*X*Y*hj+u^2*hT-u^2*hz
  have hy : (m+u*(Y/X))*(p-(p+u^2*Z))-q=q+m*u^2*Z+u^3*V := by
    field_simp
    linear_combination -u^2*X*Z*hj-X*hq-u^3*hv
  rw [hs,hx,hy] at h'
  exact ⟨h',e.trans (Affine.Point.some.injEq .. |>.mpr ⟨by rw [hs,hx],by rw [hs,hx,hy]⟩)⟩

theorem marked_tate_steps (p q : F) (hp : W.toAffine.Nonsingular p q)
    (m u h L : F) (hu : u ≠ 0) (hL : L ≠ 0) (hh : h ≠ 0) (hr : 1+h ≠ 0)
    (hm : 2*m*q=3*p^2+W.a₄) (hk : m^2-3*p=(1+h)*(h*L)*u^2)
    (hj : 2*m=(1-h*L)*u) (hq : 2*q= -((1+h)*(h*L))*u^3) :
    let t := (1+h)*(h*L)
    let v := (1+h)*(L-1)
    let z := v*L
    let w := t-(v+(1-h*L))*z
    ∃ h' : W.toAffine.Nonsingular (p+u^2*z) (q+m*u^2*z+u^3*w),
      5 • (Affine.Point.some p q hp : W.toAffine.Point) =
        .some (p+u^2*z) (q+m*u^2*z+u^3*w) h' := by
  let Q : W.toAffine.Point := .some p q hp
  let l := h*L
  let r := 1+h
  let j := 1-l
  let t := r*l
  let v := r*(L-1)
  let z := v*L
  let w := t-(v+j)*z
  have hl : l ≠ 0 := mul_ne_zero hh hL
  have ht : t ≠ 0 := mul_ne_zero hr hl
  have hq' : q ≠ 0 := by
    intro e
    exact (mul_ne_zero ht (pow_ne_zero 3 hu)) (by dsimp only [t,r,l]; linear_combination hq-2*e)
  obtain ⟨h₂,e₂⟩ := marked_double_data W p q hp hq' m (t*u^2) hm hk.symm
  have h₂x : p+t*u^2 = p+u^2*t := by ring
  have h₂y : -(q+m*(t*u^2)) = q+m*u^2*t+u^3*(t*l) := by
    dsimp only [t,r,l]
    linear_combination -hq-(1+h)*(h*L)*u^2*hj
  rw [h₂x,h₂y] at h₂
  have he₂ : 2 • Q = .some _ _ h₂ := e₂.trans (Affine.Point.some.injEq .. |>.mpr ⟨h₂x,h₂y⟩)
  obtain ⟨h₃,e₃⟩ := marked_tate_add W p q hp m u j t t (t*l) l (t-l) hu ht hk hm hj hq h₂
    (by ring) (by dsimp only [t,r,l,j]; ring)
  obtain ⟨h₄,e₄⟩ := marked_tate_add W p q hp m u j t l (t-l) (r*h) (r*(t-r*h)) hu hl hk hm hj hq h₃
    (by dsimp only [t,r,l]; ring) (by dsimp only [t,r,l,j]; ring)
  obtain ⟨h₅,e₅⟩ := marked_tate_add W p q hp m u j t (r*h) (r*(t-r*h)) z w hu
    (mul_ne_zero hr hh) hk hm hj hq h₄ (by dsimp only [z,v,t,r,l]; ring)
    (by dsimp only [w,z,v,t,r,l,j]; ring)
  refine ⟨h₅,?_⟩
  change 5 • Q = _
  rw [show (5:ℕ)=1+(1+(1+2)) by rfl,add_nsmul,add_nsmul,add_nsmul,one_nsmul,he₂]
  exact (congrArg (Q+·) ((congrArg (Q+·) e₃).trans e₄)).trans e₅

theorem marked_tate_parameters (p q : F) (hp : W.toAffine.Nonsingular p q)
    (h₃ : 3 • (Affine.Point.some p q hp : W.toAffine.Point) ≠ 0)
    (h₄ : 4 • (Affine.Point.some p q hp : W.toAffine.Point) ≠ 0)
    (h₅ : 5 • (Affine.Point.some p q hp : W.toAffine.Point) ≠ 0) :
    ∃ m u h L : F, u ≠ 0 ∧ h ≠ 0 ∧ L ≠ 0 ∧ 1+h ≠ 0 ∧
      2*m*q=3*p^2+W.a₄ ∧ m^2-3*p=(1+h)*(h*L)*u^2 ∧
      2*m=(1-h*L)*u ∧ 2*q= -((1+h)*(h*L))*u^3 := by
  let Q : W.toAffine.Point := .some p q hp
  have hq : q ≠ 0 := by
    intro e
    subst q
    apply h₄
    rw [show (4:ℕ)=2*2 by rfl,mul_nsmul,show 2 • (Affine.Point.some p 0 hp : W.toAffine.Point) = 0 by
      rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,neg_zero]
      exact ⟨rfl,rfl⟩,nsmul_zero]
  let m := (3*p^2+W.a₄)/(2*q)
  let k := m^2-3*p
  have hm : 2*m*q=3*p^2+W.a₄ := by dsimp only [m]; field_simp
  obtain ⟨h',e⟩ := marked_double_data W p q hp hq m k hm rfl
  have hk : k ≠ 0 := by
    intro hz
    apply h₃
    rw [show (3:ℕ)=2+1 by rfl,add_nsmul,e,one_nsmul,←eq_neg_iff_add_eq_zero,
      Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
    simp [hz]
  let u := -2*q/k
  let t := k/u^2
  let j := 2*m/u
  let l := 1-j
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hq) hk
  have ht : t ≠ 0 := div_ne_zero hk (pow_ne_zero 2 hu)
  have hj : 2*m=j*u := (div_mul_cancel₀ _ hu).symm
  have hkt : m^2-3*p=t*u^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hu)).symm
  have hqu : 2*q= -t*u^3 := by
    rw [neg_mul,pow_succ,←mul_assoc,←hkt]
    change 2*q= -(k*u)
    dsimp only [u]
    field_simp
  have h₂x : p+k = p+u^2*t := by dsimp only [k]; linear_combination hkt
  have h₂y : -(q+m*k) = q+m*u^2*t+u^3*(t*l) := by
    dsimp only [k,l]
    linear_combination -hqu-t*u^2*hj-m*hkt
  rw [h₂x,h₂y] at h'
  have he₂ : 2 • Q = .some _ _ h' := e.trans (Affine.Point.some.injEq .. |>.mpr ⟨h₂x,h₂y⟩)
  obtain ⟨h₃',e₃⟩ := marked_tate_add W p q hp m u j t t (t*l) l (t-l) hu ht hkt hm hj hqu h'
    (by ring) (by dsimp only [l]; ring)
  have he₃ : 3 • Q = .some _ _ h₃' := by
    conv_lhs => rw [show (3:ℕ)=1+2 by rfl,add_nsmul,one_nsmul,he₂]
    exact e₃
  have hl : l ≠ 0 := by
    intro he
    apply h₄
    change 4 • Q = 0
    rw [show (4:ℕ)=3+1 by rfl,add_nsmul,he₃,one_nsmul,←eq_neg_iff_add_eq_zero,
      show Q = _ from rfl,Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
    rw [he]
    exact ⟨by ring,by linear_combination hqu⟩
  have htl : t ≠ l := by
    intro he
    apply h₅
    change 5 • Q = 0
    rw [show (5:ℕ)=3+2 by rfl,add_nsmul,he₃,he₂,←eq_neg_iff_add_eq_zero,
      Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
    rw [he] at hqu ⊢
    dsimp only [l] at hqu ⊢
    exact ⟨rfl,by linear_combination hqu+(1-j)*u^2*hj⟩
  let h := t/l-1
  have hh : h ≠ 0 := sub_ne_zero.mpr (fun he => htl ((div_eq_iff hl).mp he |>.trans (one_mul _)))
  have hr : 1+h ≠ 0 := by
    dsimp only [h]
    rw [add_sub_cancel]
    exact div_ne_zero ht hl
  have ht' : (1+h)*(h*(l/h)) = t := by
    rw [mul_div_cancel₀ _ hh]
    dsimp only [h]
    rw [add_sub_cancel,div_mul_cancel₀ _ hl]
  refine ⟨m,u,h,l/h,hu,hh,div_ne_zero hl hh,hr,hm,?_,?_,?_⟩
  · rw [ht']; exact hkt
  · rw [mul_div_cancel₀ _ hh,show 1-l = j by dsimp only [l]; ring]; exact hj
  · rw [ht']; exact hqu

end SelmerRank.HigherSiegel
