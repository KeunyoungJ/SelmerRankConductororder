import SelmerRank.HigherRetainedWeight
import SelmerRank.QuarticPlaceUniformPrecision
import SelmerRank.ActualBadCosetProducts

/-! The low-discriminant conditions sufficient for the good-place
weight. Only order one needs projective integrality as an extra input. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherLocalModels
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem good_scale (n : ℕ) (hn : n ≠ 0) (h : coeffOrder v ((n:K)^12) = 0) :
    localNatOrder v (n:LocalIntegers v) = 0 := by
  have ho : coeffOrder v (n:K) = 0 := by
    rw [coeffOrder_pow v (Nat.cast_ne_zero.mpr hn)] at h
    omega
  have he := localNatOrder_natCast_val v n hn
  rw [←map_natCast (algebraMap K (LocalField v)) n,
    localValuation_algebraMap_exp v (Nat.cast_ne_zero.mpr hn),ho,neg_zero,residueThreshold,
    WithZero.exp_injective.eq_iff] at he
  omega

def LowFour (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K), v ∉ wildPlaces K → ∀ x : Fin 20 → LocalIntegers v,
    quadricDiscriminant x ≠ 0 → localNatOrder v (quadricDiscriminant x) ≤ 1 →
    solubleFour ((LocalIntegers v).subtype ∘ x) ∧
    (localNatOrder v (quadricDiscriminant x) = 1 →
      ∀ (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)),
        g.det*h.det = 1 → localVectorIntegral v (quadricVectorTransform ((LocalIntegers v).subtype ∘ x) g h) →
        localProjectiveMatrixRel v 1 h)

def LowFive (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K), v ∉ wildPlaces K → ∀ x : Fin 50 → LocalIntegers v,
    pfaffianDiscriminant x ≠ 0 → localNatOrder v (pfaffianDiscriminant x) ≤ 1 →
    solubleFive ((LocalIntegers v).subtype ∘ x) ∧
    (localNatOrder v (pfaffianDiscriminant x) = 1 →
      ∀ (g h : Matrix (Fin 5) (Fin 5) (LocalField v)), g.det*h.det^2 = 1 →
        localVectorIntegral v (pfaffianVectorTransform ((LocalIntegers v).subtype ∘ x) g h) →
        localProjectiveMatrixRel v 1 g ∧ localProjectiveMatrixRel v 1 h)

theorem good_four (hL : LowFour K) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S)
    (hv : v ∉ S) (x : Fin 20 → LocalIntegers v) (hx : quadricDeltaStarData.eval x ≠ 0)
    (ho : localNatOrder v (quadricDeltaStarData.eval x) ≤ 1) : localFour v a x = 1 := by
  have h₀ := low_content quadricDeltaStarInvariantPair v x hx ho
  have h24 : localNatOrder v 24 = 0 := good_scale v 24 (by decide) (by
    push_cast
    exact (wild_factor S hS v hv).1)
  have ha := contentAt_zero_of_not_mem a v (fun h => hv (hC h))
  rw [quadricDeltaStarData_eval] at hx ho
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  rw [localNatOrder_mul_of_ne_zero v _ _ h₁ h₂] at ho
  obtain ⟨hs,hp⟩ := hL v (fun h => hv (hS h)) x h₂ (by omega)
  have hc : Nat.card (admissibleQuadricCosets v x) = 1 := by
    by_cases h : localNatOrder v (quadricDiscriminant x) = 0
    · apply admissibleQuadricCosets_good_card v QuadricTorus.finite
      · rw [quadricIntegralPolynomialValue_eq_disc]
        exact h₂
      · rw [quadricDiscriminantOrder,quadricIntegralPolynomialValue_eq_disc]
        exact h
    exact quadric_low_card v x h₂ (by omega) (hp (by omega))
  rw [localFour,placeWeight,h24,ha,Int.toNat_zero,zero_add,ite_eq_left ⟨by rw [quadricDeltaStarData_eval]; exact hx,h₀,hs⟩,
    hc,Nat.cast_one,div_one]

theorem good_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hL : LowFive K) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S)
    (hv : v ∉ S) (x : Fin 50 → LocalIntegers v) (hx : (pfaffianScaledDiscriminantData hD).eval x ≠ 0)
    (ho : localNatOrder v ((pfaffianScaledDiscriminantData hD).eval x) ≤ 1) : localFive v hD N₀ a x = 1 := by
  have h₀ := low_content (pfaffianActualInvariantPair hD N₀) v x hx ho
  have h6 : localNatOrder v 6 = 0 := good_scale v 6 (by decide) (by
    push_cast
    exact (wild_factor S hS v hv).2)
  have ha := contentAt_zero_of_not_mem a v (fun h => hv (hC h))
  rw [pfaffianScaledDiscriminantData_eval] at hx ho
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  rw [localNatOrder_mul_of_ne_zero v _ _ h₁ h₂] at ho
  obtain ⟨hs,hp⟩ := hL v (fun h => hv (hS h)) x h₂ (by omega)
  have hc : Nat.card (admissiblePfaffianCosets v x) = 1 := by
    by_cases h : localNatOrder v (pfaffianDiscriminant x) = 0
    · apply admissiblePfaffianCosets_good_card v PfaffianTorus.finite hInv
      · rw [pfaffianIntegralPolynomialValue_eq_disc]
        exact h₂
      · rw [pfaffianDiscriminantOrder,pfaffianIntegralPolynomialValue_eq_disc]
        exact h
    exact pfaffian_low_card v x (hp (by omega))
  rw [localFive,placeWeight,h6,ha,Int.toNat_zero,zero_add,ite_eq_left ⟨by rw [pfaffianScaledDiscriminantData_eval]; exact hx,h₀,hs⟩,
    hc,Nat.cast_one,div_one]


end SelmerRank.HigherRecord
