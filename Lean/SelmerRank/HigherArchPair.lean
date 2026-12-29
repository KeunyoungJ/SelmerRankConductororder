import SelmerRank.HigherWindowTests

/-! Compare an archimedean invariant pair with the rational
invariants of a point of the lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherWeilLattice QuarticPoint QuarticArchChart
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed
local instance archChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem vectorCoords_injective {d : ℕ} : Function.Injective (vectorCoords (K:=K) (d:=d)) :=
  (coords d K).injective.comp (tupleEquiv d K).symm.injective

theorem rational_arch_pair (p : ArchPair K) (hp : archRegular p) (z : Fin 2 → K)
    (he : ∀ v : InfinitePlace K, (algebraMap K v.Completion) ∘ z = mixedPair p v) :
    ∃ l : Pair K, z 0 = l.val.1 ∧ z 1 = l.val.2 ∧ archPairOf l = p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hz : regular z := by
    intro h
    have h' := mixedPair_regular hp v
    rw [←he v] at h'
    apply h'
    change 4 * (algebraMap K v.Completion (z 0))^3 + 27 * (algebraMap K v.Completion (z 1))^2 = 0
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg (algebraMap K v.Completion) h
  refine ⟨⟨(z 0,z 1),hz⟩,rfl,rfl,Prod.ext ?_ ?_⟩
  · exact archCompletionOfMixed_ext (fun w => (archCompletionOfMixed_rational w (z 0)).trans (congrFun (he w) 0))
  · exact archCompletionOfMixed_ext (fun w => (archCompletionOfMixed_rational w (z 1)).trans (congrFun (he w) 1))

theorem arch_label (c : ℕ) (I : (Fin (n+1) → K) → Fin 2 → K)
    (f : Labels K (n+1) c → ArchPair K → ℝ)
    (p : ArchPair K) (hp : archRegular p) (y : Fin (n+1) → K)
    (he : ∀ v : InfinitePlace K, (algebraMap K v.Completion) ∘ I y = mixedPair p v) :
    (∃ l : Pair K, I y 0 = l.val.1 ∧ I y 1 = l.val.2) ∧
      ∀ l, cut c I f l y = f l p := by
  obtain ⟨l,hl,hb,hp'⟩ := rational_arch_pair p hp (I y) he
  exact ⟨⟨l,hl,hb⟩,fun j => by rw [cut_eq c I f j y l ⟨hl,hb⟩,hp']⟩


theorem arch_invariant_four (y : Fin 20 → K) (p : ArchPair K)
    (h : ∀ v : InfinitePlace K, invFour (embed y v) = mixedPair p v) :
    ∀ v : InfinitePlace K, (algebraMap K v.Completion) ∘ invFour y = mixedPair p v := by
  intro v
  rw [←h v]
  funext i
  fin_cases i
  · change algebraMap K v.Completion (quadricDeltaStarInvariantPair.evalA y / 331776) = quadricDeltaStarInvariantPair.evalA (embed y v) / 331776
    rw [map_div₀,map_ofNat,quadricDeltaStarInvariantPair.evalA_map]
    rfl
  · change algebraMap K v.Completion (quadricDeltaStarInvariantPair.evalB y / 191102976) = quadricDeltaStarInvariantPair.evalB (embed y v) / 191102976
    rw [map_div₀,map_ofNat,quadricDeltaStarInvariantPair.evalB_map]
    rfl

theorem arch_invariant_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (y : Fin 50 → K) (p : ArchPair K)
    (h : ∀ v : InfinitePlace K, invFive hD N₀ (embed y v) = mixedPair p v) :
    ∀ v : InfinitePlace K, (algebraMap K v.Completion) ∘ invFive hD N₀ y = mixedPair p v := by
  intro v
  rw [←h v]
  funext i
  fin_cases i
  · change algebraMap K v.Completion ((pfaffianActualInvariantPair hD N₀).evalA y / 1296) = (pfaffianActualInvariantPair hD N₀).evalA (embed y v) / 1296
    rw [map_div₀,map_ofNat,(pfaffianActualInvariantPair hD N₀).evalA_map]
    rfl
  · change algebraMap K v.Completion ((pfaffianActualInvariantPair hD N₀).evalB y / 46656) = (pfaffianActualInvariantPair hD N₀).evalB (embed y v) / 46656
    rw [map_div₀,map_ofNat,(pfaffianActualInvariantPair hD N₀).evalB_map]
    rfl

end SelmerRank.HigherRecord
