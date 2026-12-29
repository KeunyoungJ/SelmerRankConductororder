import SelmerRank.HigherLowResolvent
import SelmerRank.HigherRecordThreshold
import SelmerRank.HigherRetainedSample

/-! The local product on the active primes, including the exceptional
places, gives the selected weight for the record upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherLocalModels
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}

def localProduct (S : Finset (FinitePrime K)) (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) :=
  ∏ v ∈ S ∪ T, w v (x v)

theorem product_range (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (h : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) :
    0 ≤ localProduct S w x T ∧ localProduct S w x T ≤ 1 :=
  ⟨Finset.prod_nonneg fun v _ => (h v _).1,
    Finset.prod_le_one₀ (fun v _ => (h v _).1) (fun v _ => (h v _).2)⟩

theorem product_exact (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (x : AdelicVectors K (n+1))
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite)
    (h : ∀ v, v ∉ S → localNatOrder v (D.eval (x v)) ≤ 1 → w v (x v) = 1) :
    localProduct S w x (D.activePrimes S x) = ∏ᶠ v, w v (x v) := by
  rw [localProduct]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  have hs : v ∉ S := fun e => hn (Finset.mem_union_left _ e)
  apply hv
  apply h v hs
  by_contra! he
  have hd : x v ∈ D.deepRegion v 2 := (localResidueIdeal_iff v _ _).mpr (Or.inr he)
  exact hn (Finset.mem_union_right _ ((D.activePrimes_mem S x hfin v).mpr ⟨hd,hs⟩))

theorem low_content {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)
    (v : FinitePrime K) (x : Fin (n+1) → LocalIntegers v)
    (hx : D.eval x ≠ 0) (ho : localNatOrder v (D.eval x) ≤ 1) :
    content I v 0 x := by
  refine ⟨?_,fun h => ?_⟩
  · simp [IntegralInvariantDiscriminant.localVectorDepth,localResidueIdeal_iff]
  · have h' := I.localVectorDepth_order v _ x hx h
    omega


theorem low_four (v : FinitePrime K) (a : IntegralContent K)
    (ha : contentAt a v = 0) (h24 : localNatOrder v 24 = 0)
    (x : Fin 20 → LocalIntegers v) (hx : quadricDeltaStarData.eval x ≠ 0)
    (ho : localNatOrder v (quadricDeltaStarData.eval x) ≤ 1)
    (hs : solubleFour ((LocalIntegers v).subtype ∘ x))
    (hp : ∀ (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)),
      g.det*h.det = 1 → localVectorIntegral v (quadricVectorTransform ((LocalIntegers v).subtype ∘ x) g h) →
      localProjectiveMatrixRel v 1 h) : localFour v a x = 1 := by
  have hc := low_content quadricDeltaStarInvariantPair v x hx ho
  rw [localFour,placeWeight,h24,ha,Int.toNat_zero,zero_add,ite_eq_left ⟨hx,hc,hs⟩]
  rw [quadricDeltaStarData_eval] at hx ho
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  rw [localNatOrder_mul_of_ne_zero v _ _ h₁ h₂] at ho
  rw [quadric_low_card v x h₂ (by omega) hp,Nat.cast_one,div_one]

theorem low_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (v : FinitePrime K) (a : IntegralContent K)
    (ha : contentAt a v = 0) (h6 : localNatOrder v 6 = 0)
    (x : Fin 50 → LocalIntegers v) (hx : (pfaffianScaledDiscriminantData hD).eval x ≠ 0)
    (ho : localNatOrder v ((pfaffianScaledDiscriminantData hD).eval x) ≤ 1)
    (hs : solubleFive ((LocalIntegers v).subtype ∘ x))
    (hp : ∀ (g h : Matrix (Fin 5) (Fin 5) (LocalField v)), g.det*h.det^2 = 1 →
      localVectorIntegral v (pfaffianVectorTransform ((LocalIntegers v).subtype ∘ x) g h) →
      localProjectiveMatrixRel v 1 g ∧ localProjectiveMatrixRel v 1 h) : localFive v hD N₀ a x = 1 := by
  have hc := low_content (pfaffianActualInvariantPair hD N₀) v x hx ho
  rw [localFive,placeWeight,h6,ha,Int.toNat_zero,zero_add,ite_eq_left ⟨hx,hc,hs⟩,
    pfaffian_low_card v x hp,Nat.cast_one,div_one]

end SelmerRank.HigherRecord
