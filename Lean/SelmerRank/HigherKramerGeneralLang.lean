import SelmerRank.HigherKramerGeneralSum

/-! Frobenius difference surjectivity for models with a quadratic term. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
section Finite
variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L

theorem kramer_general_lang_difference (E : WeierstrassCurve k) (ha : E.a₁ = 0) (hb : E.a₃ = 0) [E.IsElliptic]
    (h₂ : (2:k) ≠ 0) (P : (E⁄L).toAffine.Point) :
    ∃ Q : (E⁄L).toAffine.Point, Q - Affine.Point.map (W':=E.toAffine) σ Q = P := by
  let V := E⁄L
  have ha' : V.a₁ = 0 := by simp [V,WeierstrassCurve.baseChange,ha]
  have hb' : V.a₃ = 0 := by simp [V,WeierstrassCurve.baseChange,hb]
  let : V.IsElliptic := by change (E.map φ).IsElliptic; infer_instance
  have hu₂ : (2:L) ≠ 0 := by exact_mod_cast ((_root_.map_ne_zero φ).mpr h₂)
  have hq : Fintype.card k % 2 = 1 := FiniteField.odd_card_of_char_ne_two (fun he => h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [he])))
  cases P with
  | zero => exact ⟨0,by simp; rfl⟩
  | some u v huv =>
    have hs : ∀ x : L, oddRhs (φ E.a₂) (φ E.a₄) (φ E.a₆) x = 0 →
        3*x^2 + 2*φ E.a₂*x + φ E.a₄ ≠ 0 := by
      intro x hx he
      have hn : V.toAffine.Nonsingular x 0 := by
        apply Affine.equation_iff_nonsingular.mp
        rw [Affine.equation_iff]
        simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map,ha,hb,oddRhs] at hx ⊢
        exact hx.symm
      rw [Affine.nonsingular_iff'] at hn
      apply hn.2.elim
      · simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map,ha]
        linear_combination -he
      · simp [ha',hb']
    obtain ⟨x,y,m,hy,h₁,h₂',h₃⟩ := oddLang_chord_exists E.a₂ E.a₄ E.a₆ u hu₂ hq hs
    have hxy : V.toAffine.Nonsingular x y := by
      apply Affine.equation_iff_nonsingular.mp
      rw [Affine.equation_iff]
      simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map,ha,hb,oddRhs] at hy ⊢
      exact hy
    let Q := Affine.Point.some x y hxy
    have hzw : V.toAffine.Nonsingular (σ x) (σ y) := (E.toAffine.baseChange_nonsingular (σ).injective ..).mpr hxy
    obtain ⟨h,h'⟩ := kramer_general_chord_sum V ha' hb' hu₂
      x y (σ x) (σ y) u m hxy hzw h₁ h₂' h₃
    have ht : Q - Affine.Point.map (W':=E.toAffine) σ Q = .some u (m*(x-u)-y) h := h'
    have eqn (t : L) (ht : V.toAffine.Nonsingular u t) : t^2 = oddRhs V.a₂ V.a₄ V.a₆ u := by
      simpa [ha',hb',oddRhs] using (Affine.equation_iff _ _).mp ht.1
    have hv := eqn v huv
    have hv' := eqn (m*(x-u)-y) h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv'.trans hv.symm) with hn|hn
    · exact ⟨Q,ht.trans (Affine.Point.some.injEq .. |>.mpr ⟨rfl,hn⟩)⟩
    · refine ⟨-Q,?_⟩
      rw [map_neg,neg_sub_neg,←neg_sub,ht]
      apply neg_eq_iff_eq_neg.mpr
      rw [Affine.Point.neg_some]
      exact Affine.Point.some.injEq .. |>.mpr ⟨rfl,hn.trans (show V.toAffine.negY u v = -v by simp [Affine.negY,ha',hb']).symm⟩

end Finite

end SelmerRank.HigherRecord


