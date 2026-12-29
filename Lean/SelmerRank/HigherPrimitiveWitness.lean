import SelmerRank.HigherShellHaar
import SelmerRank.HigherConductorCut

/-! Recover the primitive pairs on the positive locus of the
weighted vector law, with their actual finite conductor index. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherLocalComparison HigherWeilNormalized QuarticPoint
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hb : b ≠ 0)
    (a : IntegralContent K) (v : FinitePrime K)
local instance witnessFinite (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hb in
theorem conductor_dilation (x : Fin (n+1) → LocalIntegers v)
    (p : Fin 2 → LocalField v)
    (hA : p 0 = I.evalA (castIntegral v _ x) / (b:LocalField v)^4)
    (hB : p 1 = I.evalB (castIntegral v _ x) / (b:LocalField v)^6)
    (q : LocalIntegers v × LocalIntegers v) (hq : conductorPair I b a v x q) :
    quarticPairDilation v (localUniformizerPow v (contentAt a v).toNat)⁻¹ p = quarticIntegralPairCast v q := by
  let u := localUniformizerPow v (contentAt a v).toNat
  have hn : (b:LocalField v) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have he : p = quarticPairDilation v u (quarticIntegralPairCast v q) := by
    rw [quarticPairDilation_apply]
    funext i
    fin_cases i
    · change p 0 = _
      rw [hA]
      change I.evalA (fun i => (LocalIntegers v).subtype (x i)) / _ = u^4 * (q.1:LocalField v)
      rw [←I.evalA_map]
      change ((I.evalA x : LocalIntegers v):LocalField v) / _ = _
      rw [hq.1,conductorScale,mul_pow,mul_assoc]
      field_simp
      exact mul_comm _ _
    · change p 1 = _
      rw [hB]
      change I.evalB (fun i => (LocalIntegers v).subtype (x i)) / _ = u^6 * (q.2:LocalField v)
      rw [←I.evalB_map]
      change ((I.evalB x : LocalIntegers v):LocalField v) / _ = _
      rw [hq.2,conductorScale,mul_pow,mul_assoc]
      field_simp
      exact mul_comm _ _
  rw [he]
  exact quarticPairDilation_leftInverse v u (localUniformizerPow_nonzero v _) _

variable (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (p : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → Fin 2 → LocalField v)

include hb in
theorem primitive_witness
    (hw : ∀ v x, D.eval x ≠ 0 → localNatOrder v (D.eval x) ≤ 1 → v ∉ S → w v x = 1)
    (hw' : ∀ v x, w v x ≠ 0 → content I v (localNatOrder v b + (contentAt a v).toNat) x)
    (hA : ∀ v x, p v x 0 = I.evalA (castIntegral v _ x) / (b:LocalField v)^4)
    (hB : ∀ v x, p v x 1 = I.evalB (castIntegral v _ x) / (b:LocalField v)^6)
    (y : AdelicVectors K (n+1)) (hy : RegularVector D y)
    (h : localProduct S w y (D.activePrimes S y) ≠ 0) :
    ∃ q : FiniteLocalSpace K, (∀ v, q v ∈ localGoodPair v) ∧
      (∀ v, conductorPair I b a v (y v) (q v)) ∧ normalized a p y = quarticFinitePairCast q := by
  have h₁ (v) : w v (y v) ≠ 0 := by
    by_cases hv : v ∈ S ∪ D.activePrimes S y
    · exact (Finset.prod_ne_zero_iff.mp h) v hv
    · have hs : v ∉ S := fun he => hv (Finset.mem_union_left _ he)
      have ho : localNatOrder v (D.eval (y v)) ≤ 1 := by
        by_contra! hν
        exact hv (Finset.mem_union_right _ ((D.activePrimes_mem S y hy.2 v).mpr
          ⟨(localResidueIdeal_iff v 2 _).mpr (.inr hν),hs⟩))
      rw [hw v _ (hy.1 v) ho hs]
      exact one_ne_zero
  choose q hq he using fun v => conductorPair_exists I b hb a v (y v) (hy.1 v) (hw' v _ (h₁ v))
  exact ⟨q,hq,he,funext fun v => conductor_dilation I b hb a v (y v) _ (hA v _) (hB v _) _ (he v)⟩


include hb in
theorem primitive_index (hC : LocalConductorInput K) (hS : wildPlaces K ⊆ S)
    (y : AdelicVectors K (n+1)) (hy : RegularVector D y)
    (q : FiniteLocalSpace K) (hq : ∀ v, q v ∈ localGoodPair v)
    (he : ∀ v, conductorPair I b a v (y v) (q v)) :
    ∃ i : PositiveSieveIndex K, q ∈ quotientIndexEvent hC i := by
  have hf : {v | localQuotientVector hC q v ≠ 0}.Finite := by
    apply (S ∪ D.activePrimes S y).finite_toSet.subset
    intro v hv
    by_contra hn
    exact hv (conductorPair_unselected I b hb a v hC S hS y hy q hq he hn)
  obtain ⟨i,hi⟩ := quotientVector_hasIndex hC q hf
  exact ⟨i,(quotientIndexEvent_iff hC i _).mpr ⟨hq,hi⟩⟩

end SelmerRank.HigherRecord
