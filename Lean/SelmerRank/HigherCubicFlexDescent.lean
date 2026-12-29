import SelmerRank.HigherCubicFlexShape
import SelmerRank.HigherCubicShear

/-! The determinant-normalized short section obtained at a geometric
flex has coefficients in the original field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L

theorem cubic_section_value (A B : k) (w : Fin 3 → k) :
    cubicValue (cubicWeierstrassCoordinates A B) w = CubicFlex.form A B (w 0) (w 1) (w 2) := by
  simp [cubic_value,cubicWeierstrassCoordinates,CubicFlex.form]
  ring

theorem cubic_section_invariants (A B : k) :
    ternaryCubic_c4 (cubicWeierstrassCoordinates A B) = -48*A ∧
      ternaryCubic_c6 (cubicWeierstrassCoordinates A B) = -864*B := by
  have h : cubicWeierstrassCoordinates A B = fun i => -(1:k)*ternaryCubicWeierstrass A B i := by
    funext i
    fin_cases i <;> simp [cubicWeierstrassCoordinates,ternaryCubicWeierstrass]
  rw [h,ternaryCubic_c4_scale,ternaryCubic_c6_scale,
    ternaryCubic_c4_section,ternaryCubic_c6_section]
  norm_num

theorem cubic_section_normalized (a : Fin 10 → L) (g : Matrix (Fin 3) (Fin 3) L)
    (A B : L) (hg : g.det ≠ 0)
    (h : ∀ w : Fin 3 → L, cubicValue a (g *ᵥ w) = g.det * CubicFlex.form A B (w 0) (w 1) (w 2)) :
    -48*A = ternaryCubic_c4 a ∧ -864*B = ternaryCubic_c6 a := by
  let f := TernaryCubic.ofCoordinates a
  have he : f.transform g = CubicFlex.sectionModel A B := by
    apply TernaryCubic.eq_of_evalAt
    intro x y z
    rw [TernaryCubic.evalAt_transform,CubicFlex.section_eval]
    have hh := h ![x,y,z]
    rw [show g *ᵥ ![x,y,z] = ![g 0 0*x+g 0 1*y+g 0 2*z,g 1 0*x+g 1 1*y+g 1 2*z,
      g 2 0*x+g 2 1*y+g 2 2*z] by funext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]] at hh
    rw [show f.evalAt _ _ _ = _ from hh]
    simp [hg]
  have hi := cubic_invariants f g hg
  rw [he,CubicFlex.sectionModel,TernaryCubic.coordinates_ofCoordinates,
    show f = TernaryCubic.ofCoordinates a from rfl,TernaryCubic.coordinates_ofCoordinates,
    (cubic_section_invariants A B).1,(cubic_section_invariants A B).2] at hi
  exact hi

theorem cubic_flex_descends (a : Fin 10 → k) (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0)
    (hs : ∀ x : Fin 3 → L, x ≠ 0 → ¬cubicSingular (φ ∘ a) x) :
    ∃ (g : Matrix (Fin 3) (Fin 3) L) (A B : k), g.det ≠ 0 ∧
      ∀ w : Fin 3 → L, cubicValue (φ ∘ a) (g *ᵥ w) =
        g.det * CubicFlex.form (φ A) (φ B) (w 0) (w 1) (w 2) := by
  have h₂' : (2:L) ≠ 0 := by rw [←map_ofNat φ]; exact (map_ne_zero_iff _ (φ).injective).mpr h₂
  have h₃' : (3:L) ≠ 0 := by rw [←map_ofNat φ]; exact (map_ne_zero_iff _ (φ).injective).mpr h₃
  have h₄ : (-48:L) ≠ 0 := by
    rw [show (-48:L) = -(2^4*3) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h₂') h₃')
  have h₆ : (-864:L) ≠ 0 := by
    rw [show (-864:L) = -(2^5*3^3) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h₂') (pow_ne_zero _ h₃'))
  obtain ⟨g,A,B,hg,he⟩ := flex_normal_form _ h₂' h₃' hs
  obtain ⟨ha,hb⟩ := cubic_section_normalized _ _ _ _ hg he
  refine ⟨g,ternaryCubic_c4 a/(-48),ternaryCubic_c6 a/(-864),hg,?_⟩
  rw [map_div₀,map_div₀,ternaryCubic_c4_map,ternaryCubic_c6_map,map_neg,map_neg,
    map_ofNat,map_ofNat,show (fun i => φ (a i)) = φ ∘ a from rfl,←ha,←hb,
    mul_div_cancel_left₀ _ h₄,mul_div_cancel_left₀ _ h₆]
  exact he


end SelmerRank.HigherRecord
