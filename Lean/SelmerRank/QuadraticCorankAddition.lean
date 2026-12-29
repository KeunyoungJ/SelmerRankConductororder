import SelmerRank.InfiniteSelmerChange
import SelmerRank.QuadraticInfiniteSelmer
import SelmerRank.ActualCorankFinite

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField TensorProduct

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def pairInfiniteSelmerEquiv (p : Pair K) (ℓ : ℕ) :
    InfiniteSelmer (shortCurve p) ℓ ≃+ InfiniteSelmer (shortCurve (pairClass p).out) ℓ := by
  have he : (scale K 2).r (pairClass p).out p := Quotient.exact (Quotient.out_eq (pairClass p))
  let H := (short_equiv_iff (pairClass p).out p).mpr he
  let C := Classical.choose H
  have hC := Classical.choose_spec H
  have e := infiniteSelmerChangeEquiv (shortCurve (pairClass p).out) C ℓ
  rw [hC] at e
  exact e

theorem actualSelmerCorank_pair (p : Pair K) (ℓ : ℕ) [Fact ℓ.Prime] :
    actualSelmerCorank ℓ (pairClass p) = padicCorank ℓ (InfiniteSelmer (shortCurve p) ℓ) :=
  (padicCorank_congr ℓ (pairInfiniteSelmerEquiv p ℓ)).symm

theorem pairSelmerDualTensor_finite (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≤ 5)
    (p : Pair K) :
    Module.Finite ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] PadicCharacterDual ℓ (InfiniteSelmer (shortCurve p) ℓ)) :=
  padicDualTensor_finite_of_equiv ℓ (pairInfiniteSelmerEquiv p ℓ)
    (actualSelmerDualTensor_finite ℓ hC hred hI hG C hf hℓ (pairClass p))

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

def baseChangePair (p : Pair K) : Pair L :=
  ⟨(algebraMap K L p.val.1,algebraMap K L p.val.2),by
    have h := (algebraMap K L).injective.ne p.property
    simpa [map_add,map_mul,map_pow,map_ofNat,map_zero] using h⟩

theorem shortCurve_baseChangePair (p : Pair K) :
    shortCurve (baseChangePair (L:=L) p) = (shortCurve p)⁄L := by
  ext <;> simp [baseChangePair,shortCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]

variable (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K)) (p : Pair K) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "LQ" => QuadraticField d h
local notation "χ" => quadraticGaloisCharacter d
local notation "CW" => shortCurve p
local notation "CV" => shortCurve (twistPair d p)

/-- Actual corank additivity for a nonsquare quadratic twist. The
two composites on infinite Selmer groups are multiplication by two,
so the character dual tensors are isomorphic after inverting two. -/
theorem quadraticCorank_addition [NumberField LQ]
    (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hℓ : ℓ ≤ 5) :
    actualSelmerCorank ℓ (pairClass (baseChangePair (L:=LQ) p)) =
      actualSelmerCorank ℓ (pairClass p) + actualSelmerCorank ℓ (pairClass (twistPair d p)) := by
  obtain ⟨τ,hτ⟩ := quadraticGaloisCharacter_nontrivial d h
  let f := (infiniteQuadraticSum d h p ℓ).toAddMonoidHom
  let g := (infiniteQuadraticTrace d h p ℓ τ hτ).toAddMonoidHom
  have h₁ : g.comp f = nsmulAddMonoidHom 2 := by
    apply AddMonoidHom.ext
    intro x
    exact infiniteQuadraticTrace_sum d h p ℓ τ hτ x
  have h₂ : f.comp g = nsmulAddMonoidHom 2 := by
    apply AddMonoidHom.ext
    intro x
    exact infiniteQuadraticSum_trace d h p ℓ τ hτ x
  have he := padicCorank_eq_of_composites ℓ f g 2 (by decide) h₁ h₂
  have hG₁ := pairSelmerDualTensor_finite hC hred hI hG C hf ℓ hℓ p
  have hG₂ := pairSelmerDualTensor_finite hC hred hI hG C hf ℓ hℓ (twistPair d p)
  change padicCorank ℓ (InfiniteSelmer CW ℓ × InfiniteSelmer CV ℓ) =
    padicCorank ℓ (InfiniteSelmer (CW⁄LQ) ℓ) at he
  rw [padicCorank_prod ℓ hG₁ hG₂] at he
  rw [actualSelmerCorank_pair,actualSelmerCorank_pair,actualSelmerCorank_pair,shortCurve_baseChangePair]
  exact he.symm

end SelmerRank
