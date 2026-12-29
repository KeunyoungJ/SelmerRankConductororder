import SelmerRank.HigherHilbertClassCharacters
import SelmerRank.HigherHilbertProduct
import SelmerRank.GraphContactCount

/-! Removing the placewise ambiguity of the quadratic characters. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]
local notation "G" => Multiplicative (ZMod 2)

theorem binary_uniformity {X A : Type} [Mul X] [CommGroup A] (u : X → A →* G) (b : X → A → ZMod 2)
    (hu : ∀ x y a, u (x*y) a = u x a * u y a)
    (hb : ∀ x y a, b (x*y) a = b x a + b y a)
    (ha : ∀ x a c, b x (a*c) = b x a + b x c)
    (hz : ∀ x a, b x a = 0 → u x a = 1) (x : X) (a : A) :
    (u x a).toAdd = if ∃ y c, u y c ≠ 1 then b x a else 0 := by
  by_cases he : ∃ y c, u y c ≠ 1
  · rw [ite_eq_left he]
    obtain ⟨y,c,hc⟩ := he
    rcases binary_restriction (u x) (b x) (ha x) (hz x) with h|h
    · have h₁ : u (x*y) c ≠ 1 := by rw [hu,h,one_mul]; exact hc
      have h₂ := (binary_restriction (u (x*y)) (b (x*y)) (ha _) (hz _)).resolve_left
        (fun h' => h₁ (h' c))
      have h₃ := (binary_restriction (u y) (b y) (ha y) (hz y)).resolve_left
        (fun h' => hc (h' c))
      have he' := h₂ a
      rw [hu,h,one_mul,h₃,hb] at he'
      rw [h]
      exact (add_eq_right.mp he'.symm).symm
    · exact h a
  rw [ite_eq_right he,not_not.mp (fun h => he ⟨x,a,h⟩)]
  rfl

theorem class_character_zero (C : ClassCharacter K) (d a : Kˣ) (hC : C.Valid (squareClass d)) :
    (∀ v, finiteHilbertBit v d a = 0 → C.finite v a = 1) ∧
      ∀ w, archHilbertBit w d a = 0 → C.arch w a = 1 := by
  rcases hC with h|⟨e,he,_,_,hc⟩
  · exact ⟨fun v _ => h.2.1 v a,fun w _ => h.2.2 w a⟩
  have hh := hilbert_squareclass_equal e d he a
  exact ⟨fun v hz => hc.finite_zero v a ((hh.1 v).trans hz),
    fun w hz => hc.arch_zero w a ((hh.2 w).trans hz)⟩

theorem class_character_relation (C : ClassCharacter K) (q : SquareClasses K) (hC : C.Valid q) (a : Kˣ) :
    (∑ᶠ v, (C.finite v a).toAdd) + ∑ w, (C.arch w a).toAdd = 0 := by
  rcases hC with h|⟨_,_,_,_,hc⟩
  · simp [h.2.1,h.2.2]
  exact hc.relation a

theorem class_character_witness (C : ClassCharacter K) (q : SquareClasses K) (hC : C.Valid q)
    (hq : q ≠ 1) (S : Finset (FinitePrime K)) :
    ∃ v ∉ S, C.finite v (globalUniformizer v) ≠ 1 := by
  obtain ⟨_,_,_,_,hc⟩ := hC.resolve_left (fun h => hq h.1)
  exact hc.witness S


theorem hilbert_reciprocity_direct (hBW : BarroeroWidmerInput) : HilbertReciprocityInput K := by
  choose C hC using fun q : SquareClasses K => class_character_exists hBW q
  let l := fun v (d : Kˣ) => (C (squareClass d)).finite v
  let b := fun w (d : Kˣ) => (C (squareClass d)).arch w
  let good := fun v => ∃ d a, l v d a ≠ 1
  let goodArch := fun w => ∃ d a, b w d a ≠ 1
  have hl (v : FinitePrime K) (d a : Kˣ) :
      (l v d a).toAdd = if good v then finiteHilbertBit v d a else 0 := by
    apply binary_uniformity (l v) (finiteHilbertBit v)
    · intro x y a
      unfold l
      rw [map_mul]
      exact (class_character_product hBW C hC _ _ v a).1
    · intro x y a
      rw [hilbert_finite_symm v (x*y),hilbert_finite_mul,hilbert_finite_symm v a x,hilbert_finite_symm v a y]
    · exact hilbert_finite_mul v
    · exact fun x a => (class_character_zero _ x a (hC _)).1 v
  have hb (w : InfinitePlace K) (d a : Kˣ) :
      (b w d a).toAdd = if goodArch w then archHilbertBit w d a else 0 := by
    apply binary_uniformity (b w) (archHilbertBit w)
    · intro x y a
      unfold b
      rw [map_mul]
      obtain ⟨v⟩ := finitePrime_nonempty (K:=K)
      exact (class_character_product hBW C hC _ _ v a).2 w
    · intro x y a
      rw [hilbert_infinite_symm w (x*y),hilbert_infinite_mul,hilbert_infinite_symm w a x,
        hilbert_infinite_symm w a y]
    · exact hilbert_infinite_mul w
    · exact fun x a => (class_character_zero _ x a (hC _)).2 w
  have h : ∀ d a : Kˣ, (∑ᶠ v, if good v then finiteHilbertBit v d a else 0) +
      (∑ w, if goodArch w then archHilbertBit w d a else 0) = 0 := by
    intro d a
    simp_rw [←hl,←hb]
    exact class_character_relation _ _ (hC (squareClass d)) a
  have he : ∀ d : Kˣ, squareClass d ≠ 1 → ∀ T : Finset (FinitePrime K),
      ∃ v ∉ T, good v ∧ squareClass (finiteUnitsMap v d) ≠ 1 := by
    intro d hd T
    obtain ⟨v,hv,hv'⟩ := class_character_witness _ _ (hC (squareClass d)) hd T
    refine ⟨v,hv,⟨d,globalUniformizer v,hv'⟩,fun hs => hv' ?_⟩
    apply (class_character_zero _ d _ (hC _)).1 v
    obtain ⟨x,hx⟩ := (square_class_one _).mp hs
    rw [finiteHilbertBit,←hx,normBit_eq_zero]
    refine ⟨((finiteUnitsMap v (globalUniformizer v)).val+1)/2,
      (1-(finiteUnitsMap v (globalUniformizer v)).val)/(2*x.val),?_⟩
    rw [Units.val_pow_eq_pow_val]
    field_simp [x.ne_zero]
    ring
  obtain ⟨hf,ha⟩ := hilbert_good_everywhere good goodArch h he
  intro d a
  have h₁ := h d a
  simp_rw [ite_eq_left (hf _)] at h₁
  refine Eq.trans (congrArg₂ (· + ·) rfl ?_) h₁
  apply Finset.sum_congr rfl
  intro w _
  by_cases hr : w.IsReal
  · rw [ite_eq_left (ha w hr)]
  · rw [archHilbertBit_complex w (not_isReal_iff_isComplex.mp hr)]
    simp

end SelmerRank.HigherRecord

