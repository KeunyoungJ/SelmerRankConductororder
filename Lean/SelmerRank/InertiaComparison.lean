import SelmerRank.ValuationExtension
import Mathlib.NumberTheory.RamificationInertia.Galois

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Finite-level inertia restriction, the combination of Neukirch,
Algebraic Number Theory (1999), II §9, Propositions 9.6, 9.9 and 9.11,
at the embedding of Kbar into the algebraic closure of the completion.

A prime of L over v is selected compatibly with the embedding. Its
inertia group is in the restriction image of local absolute inertia.
This is an explicit background theorem input. -/
def InertiaRestrictionInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] [IsGalois K L]
    (v : FinitePrime K),
    ∃ (P : Ideal (𝓞 L)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧
      ∀ σ : P.inertia (L ≃ₐ[K] L),
        ∃ (A : AboveCompletion v) (τ : A.val.inertiaSubgroup (LocalField v)),
          (restriction (finitePlaceEmbedding v) τ.val.val).restrictNormal L = σ.val

theorem localInertiaCriterion_of_restriction (h : InertiaRestrictionInput K) :
    LocalInertiaCriterion K := by
  intro L hL hgal v hfix
  obtain ⟨P,hP,hPv,hsurj⟩ := h L v
  have htriv : ∀ σ : P.inertia (L ≃ₐ[K] L), σ = 1 := by
    intro σ
    obtain ⟨A,τ,hτ⟩ := hsurj σ
    have hf := hfix A τ
    apply Subtype.ext
    rw [← hτ]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change (algebraMap L (AlgebraicClosure K)) ((restriction (finitePlaceEmbedding v) τ.val.val).restrictNormal L x) = x.val
    rw [AlgEquiv.restrictNormal_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hf x.val x.property
  let : Subsingleton (P.inertia (L ≃ₐ[K] L)) :=
    ⟨fun σ σ' => (htriv σ).trans (htriv σ').symm⟩
  have hcard : Nat.card (P.inertia (L ≃ₐ[K] L)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨1⟩⟩
  have he := Ideal.card_inertia_eq_ramificationIdxIn (G := (L ≃ₐ[K] L)) v.asIdeal P
  have he1 : v.asIdeal.ramificationIdxIn (𝓞 L) = 1 := he.symm.trans hcard
  intro Q hQ hQv
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q (L ≃ₐ[K] L)]
  exact he1

end SelmerRank
