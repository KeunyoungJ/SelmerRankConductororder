import SelmerRank.HigherPfaffianCartanWeight
import SelmerRank.HigherValuationCartan

/-! A unit discriminant forces the diagonal parts of an integral transporter to be units after rescaling by the central kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

theorem trace_supported_unit {R : Type} [CommRing R] [IsLocalRing R]
    (P : MvPolynomial (Fin 50) ℤ) (x : Fin 50 → R)
    (h : IsUnit (pfaffianInvariantEval P x)) :
    ∃ m ∈ P.support, ∀ i ∈ m.support, IsUnit (x i) := by
  classical
  unfold pfaffianInvariantEval at h
  rw [MvPolynomial.eval_map] at h
  change IsUnit (MvPolynomial.eval₂Hom (Int.castRingHom R) x P) at h
  rw [P.as_sum,map_sum] at h
  by_contra! hn
  rw [← IsLocalRing.notMem_maximalIdeal] at h
  apply h
  apply Ideal.sum_mem
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  obtain ⟨i,hi,hx⟩ := hn m hm
  change ¬ IsUnit _
  intro hmul
  have hp := isUnit_of_mul_isUnit_right hmul
  exact hx ((isUnit_pow_iff (Finsupp.mem_support_iff.mp hi)).mp
    (IsUnit.prod_iff.mp hp i hi))

variable (O : ValuationSubring F)

def traceVal (z : Fˣ) : Additive O.ValueGroupˣ :=
  - Additive.ofMul (Units.map (⟨⟨O.valuation, map_one _⟩,map_mul _⟩ : F →* O.ValueGroup) z)

theorem trace_val_mul (z w : Fˣ) : traceVal O (z * w) = traceVal O z + traceVal O w := by
  unfold traceVal
  rw [map_mul, ← neg_add]
  rfl

theorem trace_val_prod (p : N → Fˣ) : traceVal O (∏ i,p i) = ∑ i,traceVal O (p i) := by
  let f : Fˣ →* Multiplicative (Additive O.ValueGroupˣ) :=
    ⟨⟨fun z => Multiplicative.ofAdd (traceVal O z), by simp [traceVal]⟩,
      fun a b => congrArg Multiplicative.ofAdd (trace_val_mul O a b)⟩
  exact congrArg Multiplicative.toAdd (map_prod f p Finset.univ)

theorem trace_val_zero (z : Fˣ) : traceVal O z = 0 ↔ O.valuation z.val = 1 := by
  rw [traceVal, neg_eq_zero]
  exact Units.val_eq_one.symm

theorem trace_val_nonneg (z : Fˣ) : 0 ≤ traceVal O z ↔ z.val ∈ O := by
  rw [traceVal, neg_nonneg, ← O.valuation_le_one_iff]
  exact Units.val_le_val.symm

theorem trace_val_lift (z : Fˣ) (hz : traceVal O z = 0) :
    ∃ u : Oˣ, algebraMap O F u.val = z.val := by
  obtain ⟨u,hu⟩ := (O.valuation_eq_iff z.val 1).mp
    (by rw [(trace_val_zero O z).mp hz,map_one])
  exact ⟨u, by rw [mul_one] at hu; exact hu⟩


theorem trace_val_diagonal (x y : Fin 50 → O) (hx : IsUnit (pfaffianDiscriminant x))
    (p q : N → Fˣ) (hd : O.valuation ((∏ i,p i).val * (∏ i,q i).val ^ 2) = 1)
    (he : pfaffianVectorTransform (algebraMap O F ∘ x)
      (diagonal fun i => (p i).val) (diagonal fun i => (q i).val) = algebraMap O F ∘ y) :
    (∀ i, traceVal O (p i * q 0 ^ 2) = 0) ∧
    (∀ i, traceVal O (q i * (q 0)⁻¹) = 0) := by
  have hs := (trace_val_zero O ((∏ i,p i) * (∏ i,q i) ^ 2)).mpr hd
  rw [pow_two, trace_val_mul, trace_val_mul, trace_val_prod, trace_val_prod,
    ← two_nsmul] at hs
  rw [← pfaffianDiscriminantPolynomial_eval] at hx
  obtain ⟨m,hm,hu⟩ := trace_supported_unit pfaffianDiscriminantPolynomial x hx
  obtain ⟨hp,hq⟩ := trace_weight_group (traceVal O ∘ p) (traceVal O ∘ q) hs m hm (by
    intro i hi
    let j := pfaffianTorusIndex i
    let z := p j.1 * q j.2.1 * q j.2.2
    change 0 ≤ traceVal O (p j.1) + traceVal O (q j.2.1) + traceVal O (q j.2.2)
    rw [← trace_val_mul, ← trace_val_mul,trace_val_nonneg,← O.valuation_le_one_iff]
    have hy : z.val * (x i : F) = (y i : F) := by
      rw [show z.val = (p j.1).val * (q j.2.1).val * (q j.2.2).val from rfl]
      exact (pfaffianVectorTransform_diagonal _ _ _ i).symm.trans (congrFun he i)
    have hv := O.valuation_le_one (y i)
    rw [← hy,map_mul, (O.valuation_eq_one_iff _).mp (hu i hi),mul_one] at hv
    exact hv)
  change ∀ i, traceVal O (p i) = traceVal O (p 0) at hp
  change ∀ i, traceVal O (q i) = traceVal O (q 0) at hq
  simp only [hp,hq,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hs
  have h0 : traceVal O (p 0) + 2 • traceVal O (q 0) = 0 := by
    apply ((nsmul_eq_zero_iff (n := 5)).mp ?_).resolve_right (by decide)
    rw [nsmul_add, smul_comm (5:ℕ) (2:ℕ)]
    exact hs
  constructor
  · intro i
    rw [pow_two,trace_val_mul,trace_val_mul,hp,← two_nsmul,h0]
  · intro i
    rw [trace_val_mul,hq,← trace_val_mul,mul_inv_cancel]
    exact (trace_val_zero O 1).mpr (map_one _)

end SelmerRank.HigherRecord
