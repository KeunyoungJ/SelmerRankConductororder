import SelmerRank.HigherRecoverSelmer

/-! The missed part of a tested orbit has three possible sources.
The last case keeps a genuine Selmer class of smaller order. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {K : Type} [Field K] [NumberField K]

theorem missed_class {G₀ G V₀ V : Type} [Group G₀] [Group G]
    [MulAction G₀ V₀] [MulAction G V]
    (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (D : ∀ p : Pair K, TranslationData (shortCurve p) m G₀ G V₀ V)
    (hb : ∀ p, Function.Injective (D p).base)
    (hfix : ∀ p s, (∀ σ, (D p).γ σ s = s) → s ∈ Set.range (D p).j)
    (x : Retained hC m U c S b X Z → V₀)
    (hx : ∀ i, ∃ t, Transporter (D i.1.val) (retainedCocycle m hC U c S b X Z i) (x i) t)
    (p : Pair K) (hp : p ∈ tested hC U c X Z)
    (y : V₀) (hy : ¬∃ i, y ∈ MulAction.orbit G₀ (x i))
    (h : ∃ a : SelmerClasses (shortCurve p) m, ∃ r : TorsionCocycle (shortCurve p) m,
      cocycleClass r = a.val ∧ ∃ t, Transporter (D p) r y t) :
    rationalTorsionException m (pairClass p) ∨ p ∈ omitted hC m U c S b X Z ∨
      ∃ a : SelmerClasses (shortCurve p) m, addOrderOf a ≠ m ∧
        ∃ r : TorsionCocycle (shortCurve p) m, cocycleClass r = a.val ∧ ∃ t, Transporter (D p) r y t := by
  by_cases ht : rationalTorsionException m (pairClass p)
  · exact Or.inl ht
  by_cases ho : p ∈ omitted hC m U c S b X Z
  · exact Or.inr (Or.inl ho)
  obtain ⟨a,r,hr,t,ht'⟩ := h
  refine Or.inr (Or.inr ⟨a,fun ha => hy ?_,r,hr,t,ht'⟩)
  exact recover_retained hC m U c S b X Z D hb hfix x hx p
    (tested_kept hC m U c S b X Z p hp ht ho) a ha r hr y t ht'

end SelmerRank.HigherRecord
