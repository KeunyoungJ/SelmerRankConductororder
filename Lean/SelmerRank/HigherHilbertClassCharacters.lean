import SelmerRank.HigherHilbertIntegralRepresentative
import SelmerRank.HigherHilbertCoordinateProduct

/-! A choice of compatible families of local characters indexed by squareclasses. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]
local notation "G" => Multiplicative (ZMod 2)

structure ClassCharacter (K : Type) [Field K] [NumberField K] where
  finite : FinitePrime K → Kˣ →* G
  arch : InfinitePlace K → Kˣ →* G

def ClassCharacter.Valid (q : SquareClasses K) (C : ClassCharacter K) : Prop :=
  (q = 1 ∧ (∀ v a, C.finite v a = 1) ∧ (∀ w a, C.arch w a = 1)) ∨
    ∃ d : Kˣ, squareClass d = q ∧ ∃ h : ∀ x : K, x^2 ≠ d.val,
      ∃ _ : NumberField (QuadraticField d h), QuadraticCharacters d h C.finite C.arch

theorem class_character_exists (hBW : BarroeroWidmerInput) (q : SquareClasses K) :
    ∃ C : ClassCharacter K, C.Valid q := by
  by_cases hq : q = 1
  · exact ⟨⟨fun _ => 1,fun _ => 1⟩,Or.inl ⟨hq,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  obtain ⟨d,hd,hi⟩ := integral_square_representative q
  have h := square_class_nonsquare d (hd.trans_ne hq)
  let : NumberField (QuadraticField d h) := NumberField.of_module_finite K _
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  obtain ⟨l,b,hC⟩ := quadratic_characters d h σ hσ hBW hi
  exact ⟨⟨l,b⟩,Or.inr ⟨d,hd,h,inferInstance,hC⟩⟩

theorem class_character_one (C : ClassCharacter K) (hC : C.Valid 1) :
    (∀ v a, C.finite v a = 1) ∧ (∀ w a, C.arch w a = 1) := by
  rcases hC with h|⟨d,hd,h,_⟩
  · exact h.2
  obtain ⟨x,hx⟩ := (square_class_one _).mp hd
  exact (h x.val (congrArg Units.val hx)).elim

theorem class_character_product (hBW : BarroeroWidmerInput)
    (C : SquareClasses K → ClassCharacter K) (hC : ∀ q, (C q).Valid q)
    (p q : SquareClasses K) (v : FinitePrime K) (a : Kˣ) :
    (C (p*q)).finite v a = (C p).finite v a * (C q).finite v a ∧
    ∀ w, (C (p*q)).arch w a = (C p).arch w a * (C q).arch w a := by
  by_cases hp : p = 1
  · subst p
    have h := class_character_one _ (hC 1)
    rw [one_mul q]
    simp [h.1,h.2]
  by_cases hq : q = 1
  · subst q
    have h := class_character_one _ (hC 1)
    rw [mul_one p]
    simp [h.1,h.2]
  by_cases hr : p*q = 1
  · have he : p = q := by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (squares K) q
      have hh : squareClass x * squareClass x = 1 := by
        rw [←map_mul,←pow_two]
        exact (square_class_one (x^2)).mpr ⟨x,rfl⟩
      have he' : p * squareClass x = squareClass x * squareClass x := hr.trans hh.symm
      exact (mul_inv_cancel_right p (squareClass x)).symm.trans
        ((congrArg (· * (squareClass x)⁻¹) he').trans (mul_inv_cancel_right _ _))
    subst p
    have h := class_character_one _ (hC 1)
    rw [hr,h.1]
    have h₂ : ∀ x : G, x*x = 1 := by decide
    exact ⟨(h₂ _).symm,fun w => (h.2 _ _).trans (h₂ _).symm⟩
  obtain ⟨d,hd,hd',nd,l⟩ := (hC p).resolve_left (fun e => hp e.1)
  obtain ⟨e,he,he',ne,b⟩ := (hC q).resolve_left (fun z => hq z.1)
  obtain ⟨z,hz,hz',nz,r⟩ := (hC (p*q)).resolve_left (fun z => hr z.1)
  have h := quadratic_squareclass_product d e z hd' he' hz' hBW (by rw [hz,hd,he]) l b r v a
  have h₂ : ∀ x y z : G, x*y*z = 1 → z = x*y := by decide
  exact ⟨h₂ _ _ _ h.1,fun w => h₂ _ _ _ (h.2 w)⟩

end SelmerRank.HigherRecord

