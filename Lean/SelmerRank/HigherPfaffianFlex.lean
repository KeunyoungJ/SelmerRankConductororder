import SelmerRank.HigherPfaffianNorm
import SelmerRank.HigherQuadricQuadruple
import SelmerRank.QuarticPointStabilizer

/-! A hyperplane with a unique point on the short section has a
contact point killed by five. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F]

theorem pfaffian_norm_tate_data [IsAlgClosed F] (A p q b v d : F)
    (h₀ : q ≠ 0 ∨ 3*p^2+A ≠ 0) (hv : v = 0 → q = 0)
    (h : ∀ x y, y^2=x^3+3*p*x^2+(3*p^2+A)*x+q^2 →
      (-v*q)+b*x+d*x^2+(v+x)*y=0 → x=0) :
    ∃ m k u : F, q ≠ 0 ∧ k ≠ 0 ∧ 2*m*q=3*p^2+A ∧
      k=m^2-3*p ∧ 2*q= -k*u ∧ k=u^2-2*m*u := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := pfaffian_norm_flex (3*p) (3*p^2+A) (q^2) (-v*q) b v d 1
    one_ne_zero (by simpa using h)
  have hv' : v ≠ 0 := by
    intro he
    have hq := hv he
    have hb : b = 0 := sq_eq_zero_iff.mp (by simpa [he,hq] using h₂)
    exact (h₀.resolve_left (not_not.mpr hq)) (by linear_combination -h₃ + 2*d*hb - he*(v+6*p))
  let m := -(b+q)/v
  let k := m^2-3*p
  let a := d+m
  have hb : b= -m*v-q := by dsimp only [m]; field_simp; ring
  rw [hb] at h₁ h₂ h₃
  have hm : 2*m*q=3*p^2+A := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hv')
    linear_combination h₁
  have hq : q ≠ 0 := by
    intro hq
    exact (h₀.resolve_left (not_not.mpr hq)) (by rw [←hm,hq,mul_zero])
  have he : k*v=2*q*a := by
    dsimp only [k,a]
    apply mul_left_cancel₀ hv'
    linear_combination h₂ - 2*v*hm
  have hz : k-2*m*a=v := by
    apply mul_left_cancel₀ hv'
    dsimp only [k,a] at he ⊢
    linear_combination h₃ - hm - he
  have ha : a^2=v := by
    dsimp only [a,k] at hz ⊢
    linear_combination h₄ - hz
  have ha' : a ≠ 0 := fun h => hv' (by rw [←ha,h]; simp)
  have hk : k ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (by norm_num : (2:F) ≠ 0) hq) ha'
    (by rw [←he,h,zero_mul])
  refine ⟨m,k,-a,hq,hk,hm,rfl,?_,?_⟩
  · apply mul_right_cancel₀ ha'
    linear_combination -he - k*ha
  · linear_combination hz - ha

variable (W : WeierstrassCurve F) [W.IsShortNF]

theorem pfaffian_five_of_tate (p q : F) (h : W.toAffine.Nonsingular p q)
    (m k u : F) (hq : q ≠ 0) (hk : k ≠ 0) (hm : 2*m*q=3*p^2+W.a₄)
    (hk' : k=m^2-3*p) (he : 2*q= -k*u) (hu : k=u^2-2*m*u) :
    5 • (Affine.Point.some p q h : W.toAffine.Point) = 0 := by
  obtain ⟨h',e⟩ := marked_double_data W p q h hq m k hm hk'
  obtain ⟨_,e'⟩ := shortPoint_add_formula W p q (p+k) (-(q+m*k)) h h'
    (by intro h; exact hk (by linear_combination -h))
  have hs : (q-(-(q+m*k)))/(p-(p+k)) = u-m := by
    rw [show p-(p+k)= -k by ring]
    apply (div_eq_iff (neg_ne_zero.mpr hk)).mpr
    linear_combination he
  have hx : (u-m)^2-p-(p+k)=p+k := by linear_combination -hu-hk'
  have h₃ : (Affine.Point.some p q h : W.toAffine.Point) +
      2 • (Affine.Point.some p q h : W.toAffine.Point) = -(2 • (Affine.Point.some p q h : W.toAffine.Point)) := by
    rw [e,e',Affine.Point.neg_some,Affine.Point.some.injEq,hs,hx,shortPoint_negY]
    exact ⟨rfl,by linear_combination -he⟩
  rw [show (5:ℕ)=1+2+2 by rfl,add_nsmul,add_nsmul,one_nsmul,h₃,neg_add_cancel]


theorem pfaffian_flex_point [IsAlgClosed F] [W.IsElliptic] (p q : F)
    (h : W.toAffine.Nonsingular p q) (a b c d e : F) (he : e ≠ 0)
    (h₀ : a+b*p+d*p^2+(c+e*p)*q=0)
    (hl : ∀ x y, y^2=shortRhs W x → a+b*x+d*x^2+(c+e*x)*y=0 → x=p ∧ y=q) :
    5 • (Affine.Point.some p q h : W.toAffine.Point) = 0 := by
  let v := (c+e*p)/e
  have hv : v = 0 → q = 0 := by
    intro hz
    have hc : c+e*p=0 := (div_eq_zero_iff.mp hz).resolve_right he
    have hh := hl p (-q) (by rw [neg_sq]; exact shortPoint_equation W p q h)
      (by rw [hc] at h₀ ⊢; linear_combination h₀)
    linear_combination -hh.2/2
  have hd : q ≠ 0 ∨ 3*p^2+W.a₄ ≠ 0 := by
    by_cases hq : q=0
    · right
      exact cubicRoot_derivative_ne_zero _ _ _ (QuarticPoint.canonical_nonsingular W)
        (by simpa [shortRhs,hq] using (shortPoint_equation W p q h).symm)
    · exact Or.inl hq
  obtain ⟨m,k,u,hq,hk,hm,hk',hu,hk''⟩ := pfaffian_norm_tate_data W.a₄ p q
    ((b+2*d*p)/e) v (d/e) hd hv (by
      intro x y hy hx
      have he' : y^2=shortRhs W (p+x) := by
        unfold shortRhs
        have hh := shortPoint_equation W p q h
        unfold shortRhs at hh
        linear_combination hy+hh
      have h' := hl (p+x) y he' (by
        dsimp only [v] at hx
        field_simp at hx
        linear_combination hx+h₀)
      exact add_eq_left.mp h'.1)
  exact pfaffian_five_of_tate W p q h m k u hq hk hm hk' hu hk''


theorem pfaffian_line_torsion [IsAlgClosed F] [W.IsElliptic] (P : W.toAffine.Point) (l : Fin 5 → F)
    (h : ∀ Q, l ⬝ᵥ pfaffianPoint W Q=0 ↔ Q=P) : 5 • P = 0 := by
  cases P with
  | zero => exact nsmul_zero _
  | some p q hp =>
    have he : l 4 ≠ 0 := by
      intro hz
      have e := (h 0).mp (by simp [pfaffianPoint,dotProduct,Fin.sum_univ_five,hz])
      cases e
    apply pfaffian_flex_point W p q hp (l 0) (l 1) (l 2) (l 3) (l 4) he
    · have h' := (h (.some p q hp)).mpr rfl
      simp [pfaffianPoint,dotProduct,Fin.sum_univ_five] at h'
      linear_combination h'
    · intro x y hy e
      have hx : W.toAffine.Nonsingular x y := by
        apply W.toAffine.equation_iff_nonsingular.mp
        rw [Affine.equation_iff]
        simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using hy
      apply (Affine.Point.some.injEq ..).mp
      apply (h (.some x y hx)).mp
      simp [pfaffianPoint,dotProduct,Fin.sum_univ_five]
      linear_combination e

end SelmerRank.HigherSiegel
