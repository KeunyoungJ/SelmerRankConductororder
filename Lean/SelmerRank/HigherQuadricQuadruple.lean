import SelmerRank.HigherQuadricMarkedLift

/-! The coordinates of the quadruple in the marked model remain
valid when the first double has the same abscissa as the original point. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

theorem marked_double_data (p q : F) (h : W.toAffine.Nonsingular p q)
    (hq : q ≠ 0) (m k : F) (hm : 2*m*q=3*p^2+W.a₄) (hk : k=m^2-3*p) :
    ∃ h' : W.toAffine.Nonsingular (p+k) (-(q+m*k)),
      2 • (Affine.Point.some p q h : W.toAffine.Point) = .some (p+k) (-(q+m*k)) h' := by
  have hs : shortTangentNumerator W p/(2*q)=m := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hq)).mpr
    unfold shortTangentNumerator
    linear_combination -hm
  have he := shortPoint_double_formula W p q h hq
  dsimp only at he
  rw [hs,show m^2-2*p = p+k by linear_combination -hk,show m*(p-(p+k))-q = -(q+m*k) by ring] at he
  exact he

theorem marked_four_data (p q : F) (h : W.toAffine.Nonsingular p q)
    (hq : q ≠ 0) (m k e v z : F) (hm : 2*m*q=3*p^2+W.a₄) (hk : k=m^2-3*p)
    (he : e=2*q+2*m*k) (hv : e*v=-(k^2)) (hz : z=v^2-2*m*v-k)
    (he' : e ≠ 0) :
    ∃ h' : W.toAffine.Nonsingular (p+z) (q+m*z+v*(k-z)),
      4 • (Affine.Point.some p q h : W.toAffine.Point) = .some (p+z) (q+m*z+v*(k-z)) h' := by
  obtain ⟨h₁,e₁⟩ := marked_double_data W p q h hq m k hm hk
  have h₂ : -(q+m*k) ≠ 0 := by intro h'; exact he' (by linear_combination he-2*h')
  have hu : 2*(v-m)*(-(q+m*k)) = 3*(p+k)^2+W.a₄ := by
    linear_combination -hv+v*he+hm-2*k*hk
  have hk' : (v-m)^2-3*(p+k) = z-k := by linear_combination -hz-hk
  obtain ⟨h',h₄⟩ := marked_double_data W _ _ h₁ h₂ (v-m) (z-k) hu hk'.symm
  rw [show (p+k)+(z-k) = p+z by ring,
    show -(-(q+m*k)+(v-m)*(z-k)) = q+m*z+v*(k-z) by ring] at h'
  rw [show (4:ℕ)=2*2 by rfl,mul_nsmul,e₁]
  exact ⟨h',h₄.trans (Affine.Point.some.injEq .. |>.mpr ⟨by ring,by ring⟩)⟩

theorem marked_quadruple (Q : W.toAffine.Point) (hQ : 4 • Q ≠ 0) :
    ∃ p q : F, ∃ h : W.toAffine.Nonsingular p q, 4 • Q = .some p q h ∧
      ∃ t : GroupFour F, t • SectionKernel.quadricSection W.a₄ W.a₆ = markedQuadric W.a₄ p q ∧
        MovesFour t (quadricPoint W (-Q)) ![0,0,1,0] := by
  cases Q with
  | zero => exact (hQ (nsmul_zero _)).elim
  | some p q h =>
    have hq : q ≠ 0 := by
      intro e
      subst q
      apply hQ
      rw [show (4:ℕ)=2*2 by rfl,mul_nsmul,show 2 • (Affine.Point.some p 0 h : W.toAffine.Point) = 0 by
        rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,neg_zero]
        exact ⟨rfl,rfl⟩,nsmul_zero]
    let m := (3*p^2+W.a₄)/(2*q)
    let k := m^2-3*p
    let e := 2*q+2*m*k
    let n := k/(2*q)
    let v := -(k^2)/e
    let z := v^2-2*m*v-k
    have hm : 2*m*q=3*p^2+W.a₄ := by dsimp only [m]; field_simp
    have he : e ≠ 0 := by
      intro he
      obtain ⟨h₁,e₁⟩ := marked_double_data W p q h hq m k hm rfl
      have h₂ : -(q+m*k) = 0 := by dsimp only [e] at he; linear_combination -he/2
      apply hQ
      rw [show (4:ℕ)=2*2 by rfl,mul_nsmul,e₁,two_nsmul,←neg_eq_iff_add_eq_zero,
        Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,h₂,neg_zero]
      exact ⟨rfl,rfl⟩
    have hv : e*v = -(k^2) := by dsimp only [v]; field_simp
    have hn : 2*q*n = k := by dsimp only [n]; field_simp
    obtain ⟨h',e'⟩ := marked_four_data W p q h hq m k e v z hm rfl rfl hv rfl he
    obtain ⟨a,ha,h₁⟩ := marked_pair_lift W.a₄ W.a₆ p q m k e n v z hq he
      (shortPoint_equation W p q h) hm rfl rfl hn hv rfl
    refine ⟨_,_,h',e',project a,ha,a,rfl,_,mul_ne_zero (mul_ne_zero (by norm_num : (-2:F) ≠ 0) hq) he,?_⟩
    rw [Affine.Point.neg_some,quadricPoint,shortPoint_negY]
    exact h₁

end SelmerRank.HigherSiegel
