import SelmerRank.QuarticFiniteFieldSolubility
import Mathlib.FieldTheory.Finite.GaloisField

/-! The small-field case of the depressed quartic criterion.
The only residual cardinality below seven at tame places is five. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord

theorem depressed_five_test :
    ∀ c d e : ZMod 5, (∀ t : ZMod 5,
      let w := t^4 + c*t^2 + d*t + e
      (w = 0 ∨ w = 1 ∨ w = -1) ∧ (w = 0 → 4*t^3 + 2*c*t + d = 0)) →
      d = 0 ∧ c^2 = 4*e := by
  decide +kernel


variable {k : Type} [Field k] [Fintype k]

theorem depressed_five (hc : Fintype.card k = 5) (h₂ : ringChar k ≠ 2)
    (f : BinaryQuartic k) (ha : f.a₀ ≠ 0) (hb : f.a₁ = 0) (hns : ¬IsSquare f.a₀)
    (hn : ∀ t : k, f.affinePolynomial.eval t ≠ 0 → ¬IsSquare (f.affinePolynomial.eval t))
    (hr : ∀ t : k, f.affinePolynomial.eval t = 0 → f.affinePolynomial.derivative.eval t = 0) :
    f.a₃ = 0 ∧ f.a₂^2 - 4*f.a₀*f.a₄ = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ := FiniteField.ringEquivOfCardEq (K:=k) (K':=ZMod 5) (hc.trans (ZMod.card 5).symm)
  let c := f.a₂/f.a₀
  let d := f.a₃/f.a₀
  let e := f.a₄/f.a₀
  have h₀ (t : k) : f.affinePolynomial.eval t = f.a₀ * (t^4 + c*t^2 + d*t + e) := by
    simp [BinaryQuartic.affinePolynomial,hb,c,d,e]
    field_simp
  have h₁ (t : k) : f.affinePolynomial.derivative.eval t = f.a₀ * (4*t^3 + 2*c*t + d) := by
    simp [BinaryQuartic.affinePolynomial,hb,c,d,Polynomial.derivative_add,Polynomial.derivative_mul]
    field_simp
    ring
  have h := depressed_five_test (φ c) (φ d) (φ e) (by
    intro v
    obtain ⟨t,rfl⟩ := φ.surjective v
    let w := t^4 + c*t^2 + d*t + e
    rw [show φ t ^ 4 + φ c * φ t ^ 2 + φ d * φ t + φ e = φ w by simp [w]]
    refine ⟨?_,fun hz => ?_⟩
    · by_cases hz : w = 0
      · exact Or.inl (by rw [hz,map_zero])
      have hh : quadraticChar k w = 1 := by
        have ht := quadraticChar_neg_one_iff_not_isSquare.mpr (hn t (by rw [h₀]; exact mul_ne_zero ha hz))
        rw [h₀,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hns] at ht
        simpa [w] using ht
      have hw := (FiniteField.isSquare_iff h₂ hz).mp ((quadraticChar_one_iff_isSquare hz).mp hh)
      rw [hc] at hw
      have hw' : φ w ^ 2 = 1 := by simpa using congrArg φ hw
      exact Or.inr (sq_eq_one_iff.mp hw')
    · have hh := hr t (by rw [h₀]; exact mul_eq_zero_of_right _ (φ.injective (hz.trans (map_zero φ).symm)))
      rw [h₁] at hh
      have hx := (mul_eq_zero.mp hh).resolve_left ha
      simpa [map_ofNat] using congrArg φ hx)
  have hd : d = 0 := φ.injective (h.1.trans (map_zero φ).symm)
  have he : c^2 = 4*e := φ.injective (by simpa [map_ofNat] using h.2)
  refine ⟨(div_eq_zero_iff.mp hd).resolve_right ha,?_⟩
  unfold c e at he
  field_simp at he
  linear_combination he


theorem tame_card_more_four (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k)) :
    4 < Fintype.card k := by
  have h := Nat.cast_card_eq_zero k
  have hn : ringChar k ≠ 2 := by
    intro he
    have h' := (ringChar.spec k 2).mpr (by rw [he])
    exact h₂ (by exact_mod_cast h')
  have hq := FiniteField.odd_card_of_char_ne_two hn
  have hp : 1 < Fintype.card k := Fintype.one_lt_card
  by_contra! he
  rw [show Fintype.card k = 3 by omega] at h
  exact h₃ (by exact_mod_cast h)

theorem depressed_square (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k)) (hc : ringChar k ≠ 2)
    (f : BinaryQuartic k) (ha : f.a₀ ≠ 0) (hb : f.a₁ = 0) (hns : ¬IsSquare f.a₀)
    (hn : ∀ t : k, f.affinePolynomial.eval t ≠ 0 → ¬IsSquare (f.affinePolynomial.eval t))
    (hr : ∀ t : k, f.affinePolynomial.eval t = 0 → f.affinePolynomial.derivative.eval t = 0) :
    ∃ a b c α : k, f = (squareQuadraticQuartic a b c).scaleCoeffs α := by
  have hp := tame_card_more_four h₂ h₃
  have ho := FiniteField.odd_card_of_char_ne_two hc
  have h : f.a₃ = 0 ∧ f.a₂^2 - 4*f.a₀*f.a₄ = 0 := by
    by_cases hq : 6 < Fintype.card k
    · exact quartic_depressed_of_dvd f h₂ ha hb
        (nonsquare_quartic_dvd hc hq _ f.affinePolynomial_degree_le hn hr)
    · exact depressed_five (by omega) hc f ha hb hns hn hr
  refine ⟨1,0,f.a₂ / (2*f.a₀),f.a₀,?_⟩
  have he := h.2
  have hd := h.1
  cases f
  simp only [squareQuadraticQuartic,BinaryQuartic.scaleCoeffs]
  congr 1 <;> simp_all
  all_goals field_simp
  all_goals linear_combination -he

end SelmerRank.HigherRecord

