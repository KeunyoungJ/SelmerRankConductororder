import SelmerRank.ActualPrimaryDecomposition
import SelmerRank.ActualCorankFinite
import SelmerRank.QuadraticCorankAddition

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField TensorProduct

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem actualPrimaryCorankInput_withoutGeometricInput (hC : LocalConductorInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (p : ℕ) [Fact p.Prime] (hp : p≤5) :
    PrimaryCorankInput p (actualSelmerCorank p : IsoClass K→ℕ) := by
  intro E
  obtain ⟨d,A,hA,hAf,⟨eSha⟩,⟨e⟩⟩ := actualInfiniteSelmer_decomposition hC hred hI C hf E p hp
  refine ⟨d,A,hA,hAf,?_,⟨eSha⟩⟩
  unfold actualSelmerCorank
  rw [padicCorank_congr p e,padicCorank_padicProd_finite]

theorem actualSelmerDualTensor_finite_withoutGeometricInput (p : ℕ) [Fact p.Prime]
    (hC : LocalConductorInput K) (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hp : p≤5) (E : IsoClass K) :
    Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p (InfiniteSelmer (shortCurve E.out) p)) := by
  obtain ⟨d,A,_,_,_,⟨e⟩⟩ := actualInfiniteSelmer_decomposition hC hred hI C hf E p hp
  exact padicDualTensor_finite_of_equiv p e (padicDualTensor_padicProd_finite p _)

theorem pairSelmerDualTensor_finite_withoutGeometricInput (hC : LocalConductorInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ≤5)
    (p : Pair K) :
    Module.Finite ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] PadicCharacterDual ℓ (InfiniteSelmer (shortCurve p) ℓ)) :=
  padicDualTensor_finite_of_equiv ℓ (pairInfiniteSelmerEquiv p ℓ)
    (actualSelmerDualTensor_finite_withoutGeometricInput ℓ hC hred hI C hf hℓ (pairClass p))

variable (d : Kˣ) (h : ∀ r : K, r^2≠(d:K)) (p : Pair K) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "LQ" => QuadraticField d h
local notation "χ" => quadraticGaloisCharacter d
local notation "CW" => shortCurve p
local notation "CV" => shortCurve (twistPair d p)

set_option backward.isDefEq.respectTransparency.types false in
theorem quadraticCorank_addition_withoutGeometricInput [NumberField LQ]
    (hC : LocalConductorInput K) (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hℓ : ℓ≤5) :
    actualSelmerCorank ℓ (pairClass (baseChangePair (L:=LQ) p))=
      actualSelmerCorank ℓ (pairClass p)+actualSelmerCorank ℓ (pairClass (twistPair d p)) := by
  obtain ⟨τ,hτ⟩ := quadraticGaloisCharacter_nontrivial d h
  let f := (infiniteQuadraticSum d h p ℓ).toAddMonoidHom
  let g := (infiniteQuadraticTrace d h p ℓ τ hτ).toAddMonoidHom
  have h₁ : g.comp f=nsmulAddMonoidHom 2 := by
    apply AddMonoidHom.ext
    intro x
    exact infiniteQuadraticTrace_sum d h p ℓ τ hτ x
  have h₂ : f.comp g=nsmulAddMonoidHom 2 := by
    apply AddMonoidHom.ext
    intro x
    exact infiniteQuadraticSum_trace d h p ℓ τ hτ x
  have he := padicCorank_eq_of_composites ℓ f g 2 (by decide) h₁ h₂
  have hG₁ := pairSelmerDualTensor_finite_withoutGeometricInput hC hred hI C hf ℓ hℓ p
  have hG₂ := pairSelmerDualTensor_finite_withoutGeometricInput hC hred hI C hf ℓ hℓ (twistPair d p)
  change padicCorank ℓ (InfiniteSelmer CW ℓ × InfiniteSelmer CV ℓ)=
    padicCorank ℓ (InfiniteSelmer (CW⁄LQ) ℓ) at he
  rw [padicCorank_prod ℓ hG₁ hG₂] at he
  rw [actualSelmerCorank_pair,actualSelmerCorank_pair,actualSelmerCorank_pair,shortCurve_baseChangePair]
  exact he.symm

end SelmerRank
