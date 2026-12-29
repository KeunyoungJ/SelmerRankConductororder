import SelmerRank.HigherCubicLangTrans
import SelmerRank.ShortPointCoordinates

/-! A Frobenius difference with a prescribed finite image on a smooth
short cubic. The target need not be a flex or a rational point. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open WeierstrassCurve SelmerRank.CubicFlex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem kramer_chord_sum (h₂ : (2:F) ≠ 0) (x y z w u m : F)
    (hxy : W.toAffine.Nonsingular x y) (hzw : W.toAffine.Nonsingular z w)
    (h₁ : m^2 = x+z+u) (h₂' : w = m*(x-z)-y)
    (h₃ : 2*m*y-(3*x^2+W.a₄)+(x-z)*(x-u) = 0) :
    ∃ h : W.toAffine.Nonsingular u (m*(x-u)-y),
      (Affine.Point.some x y hxy) - (Affine.Point.some z w hzw) =
        Affine.Point.some u (m*(x-u)-y) h := by
  rw [sub_eq_add_neg (Affine.Point.some x y hxy)]
  by_cases he : x = z
  · subst z
    rw [sub_self,mul_zero,zero_sub] at h₂'
    subst w
    have hn : y ≠ 0 := by
      intro e
      have hr : shortRhs W x = 0 := by rw [←shortPoint_equation W x y hxy,e]; simp
      have hw : shortTangentNumerator W x = 0 := by
        rw [e,mul_zero,sub_self,zero_mul,add_zero,zero_sub,neg_eq_zero] at h₃
        exact h₃
      exact shortRhs_tangent_no_common W x hr hw
    have ht : y ≠ W.toAffine.negY x y := by
      rw [shortPoint_negY]
      intro h
      apply hn
      exact (mul_eq_zero.mp (show 2*y=0 by linear_combination h)).resolve_left h₂
    have hk : W.toAffine.slope x x y y = m := by
      rw [Affine.slope_of_Y_ne rfl ht]
      simp
      rw [show y+y=2*y by ring,div_eq_iff (mul_ne_zero h₂ hn)]
      linear_combination -h₃
    have hx := Affine.nonsingular_add hxy hxy (fun h => ht h.2)
    rw [hk,shortPoint_addX,shortPoint_addY,show m^2-x-x=u by linear_combination h₁] at hx
    have hy : -(Affine.Point.some x (-y) hzw) = Affine.Point.some x y hxy := by
      rw [Affine.Point.neg_some]
      exact Affine.Point.some.injEq .. |>.mpr ⟨rfl,by rw [shortPoint_negY,neg_neg]⟩
    refine ⟨hx,?_⟩
    rw [hy,Affine.Point.add_self_of_Y_ne ht]
    apply Affine.Point.some.injEq .. |>.mpr
    rw [hk,shortPoint_addX,shortPoint_addY,show m^2-x-x=u by linear_combination h₁]
    exact ⟨rfl,rfl⟩
  · have hv : W.toAffine.Nonsingular z (-w) := by
      rw [←shortPoint_negY W z w]
      exact (Affine.nonsingular_neg ..).mpr hzw
    have hy : -(Affine.Point.some z w hzw) = Affine.Point.some z (-w) hv := by
      rw [Affine.Point.neg_some]
      exact Affine.Point.some.injEq .. |>.mpr ⟨rfl,shortPoint_negY W z w⟩
    obtain ⟨h',h''⟩ := shortPoint_add_formula W x y z (-w) hxy hv he
    have hk : (y - -w)/(x-z) = m :=
      (div_eq_iff (sub_ne_zero.mpr he)).mpr (by linear_combination h₂')
    rw [hk,show m^2-x-z=u by linear_combination h₁] at h'
    refine ⟨h',?_⟩
    rw [hy,h'']
    apply Affine.Point.some.injEq .. |>.mpr
    rw [hk,show m^2-x-z=u by linear_combination h₁]
    exact ⟨rfl,rfl⟩

section Finite
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L

theorem kramer_lang_difference (E : WeierstrassCurve k) [E.IsShortNF] [E.IsElliptic]
    (h₂ : (2:k) ≠ 0) (P : (E⁄L).toAffine.Point) :
    ∃ Q : (E⁄L).toAffine.Point, Q - Affine.Point.map (W':=E.toAffine) σ Q = P := by
  let V := E⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  let : V.IsElliptic := by change (E.map φ).IsElliptic; infer_instance
  have hu₂ : (2:L) ≠ 0 := by exact_mod_cast ((_root_.map_ne_zero φ).mpr h₂)
  have hq : Fintype.card k % 2 = 1 := FiniteField.odd_card_of_char_ne_two (fun he => h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [he])))
  cases P with
  | zero => exact ⟨0,by simp; rfl⟩
  | some u v huv =>
    have hs : ∀ x : L, rhs (φ E.a₄) (φ E.a₆) x = 0 → 3*x^2 + φ E.a₄ ≠ 0 :=
      fun x hx => shortRhs_tangent_no_common V x hx
    obtain ⟨x,y,m,hy,h₁,h₂',h₃⟩ := lang_chord_exists E.a₄ E.a₆ u hu₂ hq hs
    have hxy : V.toAffine.Nonsingular x y := by
      apply Affine.equation_iff_nonsingular.mp
      rw [Affine.equation_iff]
      simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map,rhs] at hy ⊢
      exact hy
    let Q := Affine.Point.some x y hxy
    have hzw : V.toAffine.Nonsingular (σ x) (σ y) := (E.toAffine.baseChange_nonsingular (σ).injective ..).mpr hxy
    obtain ⟨h,h'⟩ := kramer_chord_sum V hu₂
      x y (σ x) (σ y) u m hxy hzw h₁ h₂' h₃
    have ht : Q - Affine.Point.map (W':=E.toAffine) σ Q = .some u (m*(x-u)-y) h := h'
    have hv := shortPoint_equation V u v huv
    have hv' := shortPoint_equation V u (m*(x-u)-y) h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv'.trans hv.symm) with hn|hn
    · exact ⟨Q,ht.trans (Affine.Point.some.injEq .. |>.mpr ⟨rfl,hn⟩)⟩
    · refine ⟨-Q,?_⟩
      rw [map_neg,neg_sub_neg,←neg_sub,ht]
      apply neg_eq_iff_eq_neg.mpr
      rw [Affine.Point.neg_some]
      exact Affine.Point.some.injEq .. |>.mpr ⟨rfl,hn.trans (shortPoint_negY V _ _).symm⟩

end Finite

end SelmerRank.HigherRecord

