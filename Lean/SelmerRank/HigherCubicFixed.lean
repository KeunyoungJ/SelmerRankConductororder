import SelmerRank.HigherCubicProper
import SelmerRank.HigherCubicLangTrans
import SelmerRank.HigherCubicSmooth

/-! Frobenius on the flex coordinates and descent of its fixed point. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix SelmerRank.CubicFlex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L
local notation "M" => Matrix (Fin 3) (Fin 3) L

theorem cubic_smooth_short (a : Fin 10 → k)
    (hs : ∀ x : Fin 3 → L, x ≠ 0 → ¬cubicSingular (φ ∘ a) x)
    (g : M) (A B : k) (hg : g.det ≠ 0) (h₂ : (2:L) ≠ 0)
    (he : ∀ w : Fin 3 → L, cubicValue (φ ∘ a) (g *ᵥ w) =
      g.det * form (φ A) (φ B) (w 0) (w 1) (w 2)) :
    ∀ x : L, rhs (φ A) (φ B) x = 0 → 3*x^2+φ A ≠ 0 := by
  intro x hx hd
  let w : Fin 3 → L := ![x,0,1]
  let s := cubicWeierstrassCoordinates (φ A) (φ B)
  have h (z : Fin 3 → L) : cubicValue (φ ∘ a) (g *ᵥ z) = g.det * cubicValue s z :=
    (he z).trans (congrArg (g.det * ·) (cubic_section_value _ _ z).symm)
  have hgrad : cubicGradient s w = 0 := by
    funext i
    fin_cases i <;> simp [s,w,cubic_gradient_entries,cubicWeierstrassCoordinates]
    · exact hd
    · unfold rhs at hx
      linear_combination 3*hx-x*hd
  have hi : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)
  apply hs (g *ᵥ w)
  · intro hz
    have hw : w = 0 := by
      rw [←one_mulVec w,←Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg),
        ←mulVec_mulVec,hz,mulVec_zero]
    exact one_ne_zero (congrFun hw 2)
  refine ⟨?_,?_⟩
  · rw [he]
    simpa [w,form,rhs] using congrArg (g.det * ·) hx
  funext i
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hi (Pi.single i 1)
  have ep (t : L) := h (w+t • u)
  simp only [mulVec_add,mulVec_smul,cubic_polar,hgrad,zero_dotProduct] at ep
  have hv : cubicGradient (φ ∘ a) (g *ᵥ w) ⬝ᵥ (g *ᵥ u) = 0 := by
    apply mul_left_cancel₀ h₂
    linear_combination ep 1 - ep (-1) - 2*h u
  simpa [hu] using hv

variable [Fintype k]

theorem cubic_frobenius_chart (a : Fin 10 → k) (g : M) (A B : k) (hg : g.det ≠ 0)
    (he : ∀ w : Fin 3 → L, cubicValue (φ ∘ a) (g *ᵥ w) =
      g.det * form (φ A) (φ B) (w 0) (w 1) (w 2)) :
    (g⁻¹ * g.map (σ).toRingHom).det ≠ 0 ∧
      cubicProper (φ A) (φ B) (g⁻¹ * g.map (σ).toRingHom) := by
  let s := cubicWeierstrassCoordinates (φ A) (φ B)
  have ha : (σ).toRingHom ∘ (φ ∘ a) = φ ∘ a := funext fun i => (σ).commutes (a i)
  have hb : (σ).toRingHom ∘ s = s := by
    funext i
    fin_cases i <;> first | exact map_one (σ).toRingHom | exact map_zero (σ).toRingHom | exact (σ).commutes A | exact (σ).commutes B | exact (map_neg (σ).toRingHom 1).trans (congrArg Neg.neg (map_one (σ).toRingHom))
  have hd : (g.map (σ).toRingHom).det = (σ).toRingHom g.det := (RingHom.map_det _ _).symm
  have hf (w : Fin 3 → L) :
      cubicValue (φ ∘ a) (g.map (σ).toRingHom *ᵥ w) =
        (g.map (σ).toRingHom).det * cubicValue s w := by
    choose z hz using fun i => (FiniteField.frobeniusAlgEquivOfAlgebraic k L).surjective (w i)
    have h : (σ).toRingHom ∘ z = w := funext hz
    have hc : cubicValue (φ ∘ a) ((σ).toRingHom ∘ (g *ᵥ z)) = (σ).toRingHom (cubicValue (φ ∘ a) (g *ᵥ z)) := by
      conv_lhs => rw [←ha]
      exact cubic_value_map _ _ _
    have hs : cubicValue s ((σ).toRingHom ∘ z) = (σ).toRingHom (cubicValue s z) := by
      conv_lhs => rw [←hb]
      exact cubic_value_map _ _ _
    have hm : g.map (σ).toRingHom *ᵥ ((σ).toRingHom ∘ z) = (σ).toRingHom ∘ (g *ᵥ z) := by
      funext i
      exact (RingHom.map_mulVec (σ).toRingHom g z i).symm
    rw [←h,hm,hc,he,hd,hs,map_mul,cubic_section_value]
  constructor
  · rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,hd]
    exact mul_ne_zero (inv_ne_zero hg) (map_ne_zero_iff _ (σ).injective |>.mpr hg)
  intro w
  apply mul_left_cancel₀ hg
  rw [←mul_assoc,←Matrix.det_mul,←mul_assoc,Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg),
    Matrix.one_mul,←hf]
  rw [cubic_section_value,←he,mulVec_mulVec,←mul_assoc,
    Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg),Matrix.one_mul]

theorem cubic_fixed_short (A B : k) (g : M) (hg : g.det ≠ 0)
    (he : cubicProper (φ A) (φ B) g) (h₂ : (2:L) ≠ 0) (h₃ : (3:L) ≠ 0)
    (ho : Fintype.card k % 2 = 1)
    (hs : ∀ x : L, rhs (φ A) (φ B) x = 0 → 3*x^2+φ A ≠ 0) :
    ∃ w : Fin 3 → L, w ≠ 0 ∧ form (φ A) (φ B) (w 0) (w 1) (w 2) = 0 ∧
      ∃ c : L, g *ᵥ (σ ∘ w) = c • w := by
  by_cases hz : g 2 1 = 0
  · obtain ⟨c,hc⟩ := cubic_proper_origin _ _ g hg he h₂ h₃ hz
    refine ⟨![0,1,0],fun h => one_ne_zero (congrFun h 1),by simp [form],c,?_⟩
    rw [hc,smul_mulVec,one_mulVec]
    congr 1
    funext i
    fin_cases i <;> simp
  obtain ⟨u,v,m,c,hv,hm,hm',hc⟩ := cubic_proper_factor _ _ g hg he h₂ h₃ hs hz
  obtain ⟨x,y,r,hy,hr⟩ := lang_fixed_point A B u v m h₂ ho hs hv hm hm'
  refine ⟨![x,y,1],fun h => one_ne_zero (congrFun h 2),?_,c*r,?_⟩
  · simp [form,hy,rhs]
  have hz' : σ ∘ ![x,y,1] = ![σ x,σ y,1] := by
    funext i
    fin_cases i <;> simp
  rw [hc,hz',smul_mulVec,hr,smul_smul]

theorem cubic_rational_point_direct (k : Type) [Field k] [Finite k] : SmoothCubicPoint k := by
  let : Fintype k := Fintype.ofFinite k
  intro h₂ h₃ a _ hs
  let p := algebraMap k (AlgebraicClosure k)
  have h₂' : (2:AlgebraicClosure k) ≠ 0 := by rw [←map_ofNat p]; exact (map_ne_zero_iff _ p.injective).mpr h₂
  have h₃' : (3:AlgebraicClosure k) ≠ 0 := by rw [←map_ofNat p]; exact (map_ne_zero_iff _ p.injective).mpr h₃
  have ho := FiniteField.odd_card_of_char_ne_two (F:=k) (fun he =>
    h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [he])))
  obtain ⟨g,A,B,hg,he⟩ := cubic_flex_descends a h₂ h₃ hs
  obtain ⟨hm,hp⟩ := cubic_frobenius_chart a g A B hg he
  obtain ⟨w,hw,hf,c,hc⟩ := cubic_fixed_short A B _ hm hp h₂' h₃' ho
    (cubic_smooth_short a hs g A B hg h₂' he)
  apply cubic_descent a (g *ᵥ w) _ (by rw [he,hf,mul_zero]) c
  · change (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom ∘ (g *ᵥ w) = c • (g *ᵥ w)
    have h : (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom ∘ (g *ᵥ w) = g.map (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom *ᵥ ((FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom ∘ w) := by
      funext i
      exact RingHom.map_mulVec (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom g w i
    rw [h,←Matrix.one_mul (g.map (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom),
      ←Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg),mul_assoc,←mulVec_mulVec,
      show (g⁻¹ * g.map (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom) *ᵥ
        ((FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom ∘ w) = c • w from hc,mulVec_smul]
  · intro hz
    apply hw
    rw [←one_mulVec w,←Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg),
      ←mulVec_mulVec,hz,mulVec_zero]

end SelmerRank.HigherRecord
