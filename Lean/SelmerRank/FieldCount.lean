import SelmerRank.FinalTransfer
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

/-- Subfields are counted as embedded subfields of a fixed algebraic closure,
as in the Alpöge–Anonymous statement, rather than up to isomorphism. -/
abbrev AbsoluteSubfield :=
  {L : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ L}

instance (L : AbsoluteSubfield) : NumberField L.val :=
  @NumberField.mk _ _ inferInstance L.property

def fieldDegree (L : AbsoluteSubfield) : ℕ := Module.finrank ℚ L.val

def supportedDiscriminant (M : ℕ) (L : AbsoluteSubfield) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr L.val → p ∣ M

def degreeSupport (d M : ℕ) : Set AbsoluteSubfield :=
  {L | fieldDegree L = d ∧ supportedDiscriminant M L}

def boundedSupport (D M : ℕ) : Set AbsoluteSubfield :=
  {L | fieldDegree L ≤ D ∧ supportedDiscriminant M L}

/-- The exact degree/support component of CountsFiveExponentials. C is the
constant in the permitted source statement. Its proof is an external input. -/
def FieldCountInput (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d g M : ℕ, 0 < M →
    (degreeSupport d M).Finite ∧
      ((degreeSupport d M).ncard : ℝ) ≤ (C d g : ℝ)*(M : ℝ)^(1/(g+1 : ℝ))

theorem boundedSupport_succ (D M : ℕ) :
    boundedSupport (D+1) M = boundedSupport D M ∪ degreeSupport (D+1) M := by
  ext L
  simp only [boundedSupport,degreeSupport,Set.mem_ofPred_eq,Set.mem_union]
  constructor
  · rintro ⟨h,hS⟩
    by_cases he : fieldDegree L = D+1
    · exact Or.inr ⟨he,hS⟩
    · exact Or.inl ⟨by omega,hS⟩
  · rintro (⟨h,hS⟩ | ⟨h,hS⟩) <;> exact ⟨by omega,hS⟩

theorem bounded_field_count (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (D g M : ℕ) (hM : 0 < M) :
    (boundedSupport D M).Finite ∧
      ((boundedSupport D M).ncard : ℝ) ≤
        ((∑ d ∈ Finset.range (D+1), (C d g : ℝ)))*(M : ℝ)^(1/(g+1 : ℝ)) := by
  induction D with
  | zero =>
    have heq : boundedSupport 0 M = degreeSupport 0 M := by
      ext L
      simp [boundedSupport,degreeSupport]
    rw [heq]
    simpa using hf 0 g M hM
  | succ D ih =>
    obtain ⟨hfin,hbound⟩ := ih
    obtain ⟨hfin',hbound'⟩ := hf (D+1) g M hM
    rw [boundedSupport_succ]
    refine ⟨hfin.union hfin',?_⟩
    have hc : ((boundedSupport D M ∪ degreeSupport (D+1) M).ncard : ℝ) ≤
        ((boundedSupport D M).ncard : ℝ)+((degreeSupport (D+1) M).ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le (boundedSupport D M) (degreeSupport (D+1) M)
    rw [Finset.sum_range_succ,add_mul]
    linarith

/-- Formula eq:field-count follows with a single constant uniform in M. -/
theorem bounded_field_count_epsilon (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (D : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℕ, 0 < M →
      (boundedSupport D M).Finite ∧ ((boundedSupport D M).ncard : ℝ) ≤ B*(M : ℝ)^ε := by
  obtain ⟨g,hg⟩ := exists_nat_gt (1/ε)
  have hg' : 1/(g+1 : ℝ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h₁ := (div_lt_iff₀ he).mp hg
    nlinarith
  refine ⟨∑ d ∈ Finset.range (D+1), (C d g : ℝ),by positivity,?_⟩
  intro M hM
  obtain ⟨hfin,hbound⟩ := bounded_field_count C hf D g M hM
  refine ⟨hfin,hbound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hg'

/-- An injective code consisting of a field and one of finitely many
homomorphism codes gives both finiteness and the cardinal bound. -/
theorem finite_encoded_classes {α : Type} {D M B : ℕ}
    (hfields : (boundedSupport D M).Finite)
    (encode : α → boundedSupport D M × Fin B) (hi : Function.Injective encode) :
    Finite α ∧ Nat.card α ≤ (boundedSupport D M).ncard * B := by
  let : Finite (boundedSupport D M) := hfields.to_subtype
  refine ⟨Finite.of_injective encode hi,?_⟩
  have hc := Nat.card_le_card_of_injective encode hi
  rwa [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin] at hc

variable {K : Type} [Field K] [NumberField K] (F : Family K)

/-- H, lem:field: once the cocycle construction and ramification proof give
the injective encoding, the small individual Selmer bound follows uniformly
in the conductor. D, A and B are the fixed degree, prime-support multiplier
and code-count bound. -/
theorem individual_selmer_of_encoding (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (m D A B : ℕ) (hA : 0 < A) (hN : ∀ E, 0 < F.norm E)
    (encode : ∀ E, F.selmer m E → boundedSupport D (A*F.norm E) × Fin B)
    (hi : ∀ E, Function.Injective (encode E)) :
    (∀ E, Finite (F.selmer m E)) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ E, selmerSize F m E ≤ C₀*(F.norm E : ℝ)^ε := by
  have hfin (E : IsoClass K) := (bounded_field_count C hf D 1 (A*F.norm E)
    (Nat.mul_pos hA (hN E))).1
  refine ⟨fun E => (finite_encoded_classes (hfin E) (encode E) (hi E)).1,?_⟩
  intro ε he
  obtain ⟨C₀,hC₀,hBound⟩ := bounded_field_count_epsilon C hf D ε he
  refine ⟨C₀*(B : ℝ)*(A : ℝ)^ε,by positivity,?_⟩
  intro E
  obtain ⟨_,hcard⟩ := finite_encoded_classes (hfin E) (encode E) (hi E)
  have hh : selmerSize F m E ≤ ((boundedSupport D (A*F.norm E)).ncard : ℝ)*(B : ℝ) := by
    exact_mod_cast hcard
  refine hh.trans ?_
  have hb := mul_le_mul_of_nonneg_right (hBound _ (Nat.mul_pos hA (hN E))).2
    (show 0 ≤ (B : ℝ) by positivity)
  push_cast at hb
  rw [Real.mul_rpow (by positivity : 0 ≤ (A : ℝ)) (by positivity : 0 ≤ (F.norm E : ℝ))] at hb
  nlinarith

end SelmerRank
