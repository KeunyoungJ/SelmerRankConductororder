import SelmerRank.HigherTransporter

/-! A tested pair outside the torsion and large-record sets is retained. -/
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {K : Type} [Field K] [NumberField K]

theorem tested_kept (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (p : Pair K) (hp : p ∈ tested hC U c X Z)
    (ht : ¬rationalTorsionException m (pairClass p))
    (hr : p ∉ omitted hC m U c S b X Z) :
    p ∈ kept hC m U c S b X Z := by
  obtain ⟨he,hU⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he,ht,hU⟩,hr⟩


theorem recover_retained {G₀ G V₀ V : Type} [Group G₀] [Group G]
    [MulAction G₀ V₀] [MulAction G V]
    (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (D : ∀ p : Pair K, TranslationData (shortCurve p) m G₀ G V₀ V)
    (hb : ∀ p, Function.Injective (D p).base)
    (hfix : ∀ p s, (∀ σ, (D p).γ σ s = s) → s ∈ Set.range (D p).j)
    (x : Retained hC m U c S b X Z → V₀)
    (hx : ∀ i, ∃ t, Transporter (D i.1.val) (retainedCocycle m hC U c S b X Z i) (x i) t)
    (p : Pair K) (hp : p ∈ kept hC m U c S b X Z)
    (a : SelmerClasses (shortCurve p) m) (ha : addOrderOf a = m)
    (r : TorsionCocycle (shortCurve p) m) (hr : cocycleClass r = a.val)
    (y : V₀) (t : G) (ht : Transporter (D p) r y t) :
    ∃ i, y ∈ MulAction.orbit G₀ (x i) := by
  let d := toPair m p
  let j : ↥(kept hC m U c S b X Z) := ⟨p,hp⟩
  let i : Retained hC m U c S b X Z := ⟨j,⟨d.symm a,
    (addOrderOf_injective d.symm.toAddMonoidHom d.symm.injective a).trans ha⟩⟩
  have he : retainedClass m hC U c S b X Z i = a := d.apply_symm_apply a
  have hq : cocycleClass (retainedCocycle m hC U c S b X Z i) = cocycleClass r :=
    (retained_class m hC U c S b X Z i).trans ((congrArg Subtype.val he).trans hr.symm)
  obtain ⟨u,hu⟩ := hx i
  obtain ⟨P,hP,hrel⟩ := Quotient.exact hq
  obtain ⟨g,hg,_⟩ := transporter_back (D p) hu ht (hb p) (hfix p) ⟨P,hP⟩ hrel
  exact ⟨i,g,hg.1⟩

end SelmerRank.HigherRecord
