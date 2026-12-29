import SelmerRank.HigherPfaffianIrreducibility
import SelmerRank.HigherPfaffianFisherOrbit
import SelmerRank.HigherFiveDiscriminant

/-! A single integral discriminant on degree-five models suffices
for the geometric and local inputs. Compare its value with the
determinant formula before passing to the actual conductor sample. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField MvPolynomial Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel WeilPairAction

variable {K : Type} [Field K] [NumberField K]

/-- The integral degree-five invariant pair, together with the
geometric open-locus section and local point results on the same
discriminant. The section is written as a matrix of linear forms. -/
def FisherFiveData (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (c4 c6 Δ : MvPolynomial (Fin 50) ℤ), Δ ≠ 0 ∧ c4^3 - c6^2 = MvPolynomial.C 1728 * Δ ∧
    (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], ∀ x : Fin 50 → F,
      pfaffianInvariantEval Δ x ≠ 0 →
        ∃ (A B : F) (g h : Mat 5 F), g.det*h.det^2 ≠ 0 ∧
          (g.det*h.det^2)^12 * pfaffianInvariantEval Δ x = -16*(4*A^3 + 27*B^2) ∧
          ∀ u, h.transpose * pfaffianForm x (g *ᵥ u) * h = fisherFiveSection A B u) ∧
    (∀ v : FinitePrime K, v ∉ wildPlaces K → ∀ x : Fin 50 → LocalIntegers v,
      let y := (LocalIntegers v).subtype ∘ x
      pfaffianInvariantEval Δ y ≠ 0 →
      residueThreshold 1 ≤ localValuation v (pfaffianInvariantEval Δ y) →
      ∃ t : Fin 5 → LocalField v, t ≠ 0 ∧ pfaffianCurvePoint (pfaffianCoordinateModel y) t)

theorem fisher_discriminant_eq (hInv : FisherPfaffianRelativeInvariantInput)
    (Δ : MvPolynomial (Fin 50) ℤ)
    (he : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], ∀ x : Fin 50 → F,
      pfaffianInvariantEval Δ x ≠ 0 →
        ∃ (A B : F) (g h : Mat 5 F), g.det*h.det^2 ≠ 0 ∧
          (g.det*h.det^2)^12 * pfaffianInvariantEval Δ x = -16*(4*A^3 + 27*B^2) ∧
          ∀ u, h.transpose * pfaffianForm x (g *ᵥ u) * h = fisherFiveSection A B u)
    (hn : Δ ≠ 0) :
    pfaffianDiscriminantPolynomial = MvPolynomial.C 32 * Δ := by
  let F := AlgebraicClosure ℚ
  let φ := Int.castRingHom F
  have hi : Function.Injective (MvPolynomial.map (σ:=Fin 50) φ) :=
    MvPolynomial.map_injective _ (Int.cast_injective (α:=F))
  have hne : MvPolynomial.map φ Δ ≠ 0 :=
    fun hz => hn (hi (hz.trans (map_zero _).symm))
  apply hi
  rw [map_mul,MvPolynomial.map_C,map_ofNat]
  exact fisher_five_discriminant hInv _ hne (he F)


theorem fisher_integral_pair (hInv : FisherPfaffianRelativeInvariantInput)
    (c4 c6 Δ : MvPolynomial (Fin 50) ℤ) (h : c4^3 - c6^2 = MvPolynomial.C 1728 * Δ)
    (he : pfaffianDiscriminantPolynomial = MvPolynomial.C 32 * Δ) :
    Nonempty PfaffianNormalizedPair := by
  apply pfaffianNormalizedPair_nonempty hInv (pfaffian_irreducible hInv)
  refine ⟨c4,c6,1,Or.inl rfl,?_⟩
  rw [h,he,←mul_assoc,←map_mul]
  norm_num

theorem fisher_uses_normalization (N : PfaffianNormalizedPair)
    (Δ : MvPolynomial (Fin 50) ℤ) (he : pfaffianDiscriminantPolynomial = MvPolynomial.C 32 * Δ)
    (v : FinitePrime K) (x : Fin 50 → LocalField v) :
    fiveNormalizedDiscriminant v N x = pfaffianInvariantEval Δ x := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  apply mul_left_cancel₀ (show (32:LocalField v) ≠ 0 by norm_num)
  rw [five_discriminant_scale,←pfaffianDiscriminantPolynomial_eval,he]
  unfold pfaffianInvariantEval
  rw [map_mul,MvPolynomial.map_C,map_mul,MvPolynomial.eval_C,map_ofNat]

theorem fisher_five_data (hInv : FisherPfaffianRelativeInvariantInput) (h : FisherFiveData K) :
    FisherPfaffianDiscriminantInput ∧ FisherFiveOpenOrbit ∧
      ∃ N : PfaffianNormalizedPair, ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N := by
  obtain ⟨c4,c6,Δ,hn,hc,ho,hl⟩ := h
  have he := fisher_discriminant_eq hInv Δ ho hn
  obtain ⟨N⟩ := fisher_integral_pair hInv c4 c6 Δ hc he
  refine ⟨pfaffian_irreducible hInv,?_,N,?_⟩
  · intro F _ _ _
    have hi : Function.Injective (MvPolynomial.map (σ:=Fin 50) (Int.castRingHom F)) :=
      MvPolynomial.map_injective _ (Int.cast_injective (α:=F))
    exact ⟨_,fun hz => hn (hi (hz.trans (map_zero _).symm)),ho F⟩
  · intro v hv x
    rw [fisher_uses_normalization N Δ he]
    exact hl v hv x

end SelmerRank.HigherRecord
