import SelmerRank.CorankIsogeny
import SelmerRank.SquareTwistParity

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical TensorProduct NumberField

namespace SelmerRank

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem padicDualTensor_finite_of_equiv (e : G ≃+ H)
    (hH : Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p H)) :
    Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) := by
  let _ := hH
  exact Module.Finite.of_surjective _ ((characterDualCongr p e).baseChange ℤ_[p] ℚ_[p] _ _).symm.surjective

theorem padicDualTensor_padicProd_finite (d : ℕ) [Finite G] :
    Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p ((Fin d → PadicDivisible p) × G)) := by
  let e := (characterDualProd (G:=Fin d → PadicDivisible p) (H:=G) p).trans
    (LinearEquiv.prodCongr (characterDualPadicPi p d) (LinearEquiv.refl _ _))
  let e' := (e.baseChange ℤ_[p] ℚ_[p] _ _).trans (TensorProduct.prodRight ℤ_[p] ℚ_[p] ℚ_[p]
    (Fin d → ℤ_[p]) (PadicCharacterDual p G))
  let : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p G) := finite_dual_tensor_zero p
  exact Module.Finite.of_surjective _ e'.symm.surjective

variable {K : Type} [Field K] [NumberField K]

theorem actualSelmerDualTensor_finite (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hp : p ≤ 5) (E : IsoClass K) :
    Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] PadicCharacterDual p (InfiniteSelmer (shortCurve E.out) p)) := by
  obtain ⟨d,A,_,_,_,⟨e⟩⟩ := infiniteSelmer_decomposition hC hred hI hG C hf E p hp
  exact padicDualTensor_finite_of_equiv p e (padicDualTensor_padicProd_finite p _)

variable {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hG hf hGood hKT in
theorem actualRankWithoutShaGoal_of_nonsquare_parity
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerCorankNonsquare (actualTwoCorank (K:=K)))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ :=
  actualRankWithoutShaGoal_of_actual_corank R H hBW hA hR hP hred hI hG C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅ hc₄ hc₅ (KramerTunnellNonsquare.to_all R hKTall)
    (KramerCorankNonsquare.to_all _ hK) hGM

end SelmerRank
