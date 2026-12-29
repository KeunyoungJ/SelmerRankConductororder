import SelmerRank.HigherFisherDiscriminant

/-! The weight four and six formulas give the normalization required on
the geometric section. The local point statement uses the same polynomial
before extension of the coefficient field. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open NumberField MvPolynomial Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel WeilPairAction

variable {K : Type} [Field K] [NumberField K]

/-- The geometric and arithmetic assertions with the discriminant
specified by the relation between the two integral invariants. -/
def FisherFiveFormula (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (c4 c6 Δ : MvPolynomial (Fin 50) ℤ), Δ ≠ 0 ∧ c4^3 - c6^2 = MvPolynomial.C 1728 * Δ ∧
    (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], ∀ x : Fin 50 → F,
      pfaffianInvariantEval Δ x ≠ 0 →
        ∃ (A B : F) (g h : Mat 5 F), g.det*h.det^2 ≠ 0 ∧
          ∀ u, h.transpose * pfaffianForm x (g *ᵥ u) * h = fisherFiveSection A B u) ∧
    (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], ∀ (x : Fin 50 → F)
      (g h : Mat 5 F), g.det*h.det^2 ≠ 0 →
      pfaffianInvariantEval c4 (pfaffianVectorTransform x g h) =
        (g.det*h.det^2)^4 * pfaffianInvariantEval c4 x ∧
      pfaffianInvariantEval c6 (pfaffianVectorTransform x g h) =
        (g.det*h.det^2)^6 * pfaffianInvariantEval c6 x) ∧
    (∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], ∀ A B : F,
      pfaffianInvariantEval c4 (SectionKernel.pfaffianSection A B) = -48*A ∧
      pfaffianInvariantEval c6 (SectionKernel.pfaffianSection A B) = -864*B) ∧
    (∀ v : FinitePrime K, v ∉ wildPlaces K → ∀ x : Fin 50 → LocalIntegers v,
      let y := (LocalIntegers v).subtype ∘ x
      pfaffianInvariantEval Δ y ≠ 0 →
      residueThreshold 1 ≤ localValuation v (pfaffianInvariantEval Δ y) →
      ∃ t : Fin 5 → LocalField v, t ≠ 0 ∧ pfaffianCurvePoint (pfaffianCoordinateModel y) t)

theorem fisher_formula_eval {F : Type} [Field F] [CharZero F]
    {c4 c6 Δ : MvPolynomial (Fin 50) ℤ} (he : c4^3 - c6^2 = MvPolynomial.C 1728 * Δ)
    (x : Fin 50 → F) :
    pfaffianInvariantEval c4 x ^ 3 - pfaffianInvariantEval c6 x ^ 2 =
      1728 * pfaffianInvariantEval Δ x := by
  unfold pfaffianInvariantEval
  have h := congrArg (fun p => eval x (MvPolynomial.map (Int.castRingHom F) p)) he
  simp only [map_sub,map_mul,map_pow,map_ofNat] at h
  exact h

theorem fisher_formula_data (h : FisherFiveFormula K) : FisherFiveData K := by
  obtain ⟨c4,c6,Δ,hn,he,ho,hr,hs,hl⟩ := h
  refine ⟨c4,c6,Δ,hn,he,?_,hl⟩
  intro F _ _ _ x hx
  obtain ⟨A,B,g,b,hχ,hM⟩ := ho F x hx
  refine ⟨A,B,g,b,hχ,?_,hM⟩
  obtain ⟨h₄,h₆⟩ := hr F x g b hχ
  rw [fisher_five_transform x A B g b hM,(hs F A B).1] at h₄
  rw [fisher_five_transform x A B g b hM,(hs F A B).2] at h₆
  apply mul_left_cancel₀ (show (1728:F) ≠ 0 by norm_num)
  rw [mul_left_comm,←fisher_formula_eval he]
  linear_combination -((g.det*b.det^2)^4 * pfaffianInvariantEval c4 x)^2 * h₄ -
    ((g.det*b.det^2)^4 * pfaffianInvariantEval c4 x) * (-48*A) * h₄ -
    (-48*A)^2 * h₄ + ((g.det*b.det^2)^6 * pfaffianInvariantEval c6 x + -864*B) * h₆

end SelmerRank.HigherRecord

