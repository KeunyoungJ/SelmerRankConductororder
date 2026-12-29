import SelmerRank.EvaluationImageHeight

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField

namespace SelmerRank
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {W : Scheme.{0}} {F K E : Type} [Field F] [Field K] [Field E]
variable {I : Type} {n : ℕ} (A : CartierAtlas W F I n)

theorem fieldAtlasLiftAt_ker {P : fieldBase K ⟶ W} {Q : fieldBase E ⟶ W}
    (h : P (IsLocalRing.closedPoint K) = Q (IsLocalRing.closedPoint E)) (i : I)
    (hp : P (IsLocalRing.closedPoint K) ∈ Set.range (A.incl i))
    (hq : Q (IsLocalRing.closedPoint E) ∈ Set.range (A.incl i)) :
    RingHom.ker (fieldAtlasLiftAt A P i hp).eval = RingHom.ker (fieldAtlasLiftAt A Q i hq).eval := by
  let p := fieldAtlasLiftAt A P i hp
  let q := fieldAtlasLiftAt A Q i hq
  have hp' := congrArg (fun f : fieldBase K ⟶ W => f (IsLocalRing.closedPoint K)) p.fac
  have hq' := congrArg (fun f : fieldBase E ⟶ W => f (IsLocalRing.closedPoint E)) q.fac
  have hi : IsOpenImmersion (A.incl i) := A.immersion i
  have he : PrimeSpectrum.comap p.eval (IsLocalRing.closedPoint K) =
      PrimeSpectrum.comap q.eval (IsLocalRing.closedPoint E) := by
    apply (A.incl i).isOpenEmbedding.injective
    exact hp'.trans (h.trans hq'.symm)
  have hk := congrArg PrimeSpectrum.asIdeal he
  change Ideal.comap p.eval (IsLocalRing.maximalIdeal K) =
    Ideal.comap q.eval (IsLocalRing.maximalIdeal E) at hk
  rw [IsLocalRing.maximalIdeal_eq_bot,IsLocalRing.maximalIdeal_eq_bot] at hk
  exact hk

variable [NumberField K] [NumberField E]

theorem fieldSystemHeight_sameSupport {C : Type} [Finite C] (L : A.System C)
    (P : fieldBase K ⟶ W) (Q : fieldBase E ⟶ W)
    (h : P (IsLocalRing.closedPoint K) = Q (IsLocalRing.closedPoint E)) :
    fieldSystemHeight L P / Module.finrank ℚ K =
      fieldSystemHeight L Q / Module.finrank ℚ E := by
  obtain ⟨i,hi⟩ := A.cover (P (IsLocalRing.closedPoint K))
  have hq := h ▸ hi
  let p := fieldAtlasLiftAt A P i hi
  let q := fieldAtlasLiftAt A Q i hq
  rw [fieldSystemHeight_eq L p,fieldSystemHeight_eq L q]
  exact evaluationHeight_ker p.eval q.eval (fieldAtlasLiftAt_ker A h i hi hq) (L.entry i)

theorem fieldDifferenceHeight_sameSupport (L : A.Difference)
    (P : fieldBase K ⟶ W) (Q : fieldBase E ⟶ W)
    (h : P (IsLocalRing.closedPoint K) = Q (IsLocalRing.closedPoint E)) :
    fieldDifferenceHeight L P / Module.finrank ℚ K =
      fieldDifferenceHeight L Q / Module.finrank ℚ E := by
  unfold fieldDifferenceHeight
  rw [sub_div,sub_div,fieldSystemHeight_sameSupport A L.pos P Q h,
    fieldSystemHeight_sameSupport A L.neg P Q h]

/-- Absolute height on the support, defined on all K-rational supports. -/
def supportDifferenceHeight (K : Type) [Field K] [NumberField K] (L : A.Difference) (w : W) : ℝ :=
  if h : ∃ P : fieldBase K ⟶ W, P (IsLocalRing.closedPoint K) = w then
    fieldDifferenceHeight L h.choose / Module.finrank ℚ K else 0

theorem supportDifferenceHeight_eq (L : A.Difference) (P : fieldBase K ⟶ W) :
    supportDifferenceHeight A K L (P (IsLocalRing.closedPoint K)) =
      fieldDifferenceHeight L P / Module.finrank ℚ K := by
  unfold supportDifferenceHeight
  rw [dite_eq_left ⟨P,rfl⟩]
  exact fieldDifferenceHeight_sameSupport A L _ _ (Exists.choose_spec (⟨P,rfl⟩ : ∃ Q : fieldBase K ⟶ W,
    Q (IsLocalRing.closedPoint K) = P (IsLocalRing.closedPoint K)))

theorem supportDifferenceHeight_subfield (L : A.Difference) (E : IntermediateField ℚ K)
    (P : fieldBase E ⟶ W) :
    supportDifferenceHeight A K L (P (IsLocalRing.closedPoint E)) =
      fieldDifferenceHeight L P / Module.finrank ℚ E := by
  rw [← extendFieldPoint_support E P,supportDifferenceHeight_eq]
  exact fieldDifferenceHeight_sameSupport A L (extendFieldPoint E P) P (extendFieldPoint_support E P)

theorem supportDifferenceHeight_mul_degree (L : A.Difference) (P : fieldBase K ⟶ W) :
    (Module.finrank ℚ K:ℝ)*supportDifferenceHeight A K L (P (IsLocalRing.closedPoint K)) =
      fieldDifferenceHeight L P := by
  rw [supportDifferenceHeight_eq,mul_comm]
  exact div_mul_cancel₀ _ (by exact_mod_cast Module.finrank_pos.ne')

end SelmerRank
