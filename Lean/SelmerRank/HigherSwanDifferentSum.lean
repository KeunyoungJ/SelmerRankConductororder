import SelmerRank.HigherSwanDyadicModel

/-! Counting the jumps in the nodal denominator by the sizes of the higher groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem swan_jump_sum {A : Type} [Fintype A] (z : A) (k : A → ℕ) (n : ℕ)
    (hk : ∀ i, i ≠ z → k i ≤ n) :
    (∑ i ∈ Finset.univ.erase z, (k i+1)) + (n+1) =
      Fintype.card A + ∑ j ∈ Finset.range n, (Finset.univ.filter fun i => i = z ∨ j < k i).card := by
  let f := fun (j : ℕ) (i : A) => if i = z ∨ j < k i then 1 else 0
  have he (j : ℕ) : (Finset.univ.filter fun i => i = z ∨ j < k i).card =
      ∑ i, f j i := by
    rw [←Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  have hf (i : A) (hi : i ∈ Finset.univ.erase z) :
      (∑ j ∈ Finset.range n, f j i) = k i := by
    have h := (Finset.mem_erase.mp hi).1
    have h' : (Finset.range n).filter (fun j => i = z ∨ j < k i) = Finset.range (k i) := by
      ext j
      simp [h]
      have ht := hk i h
      omega
    simp only [f]
    rw [←Finset.sum_filter,h']
    simp
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ z),Finset.sum_congr rfl hf]
  have hc : (Finset.univ.erase z).card + 1 = Fintype.card A := by
    rw [Finset.card_erase_add_one (Finset.mem_univ z),Finset.card_univ]
  rw [Finset.sum_add_distrib]
  simp only [f,true_or,ite_true,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_range,Nat.cast_id]
  rw [←hc]
  ac_rfl

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))

theorem swan_jump_spec (n : ℕ) (hn : ∀ σ ∈ localLowerGroup v L (n+1), σ = 1) :
    ∃ k : I → ℕ, (∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (k i) ∧
      i.val ∉ localLowerGroup v L (k i+1)) ∧ ∀ i, i ≠ 1 → k i ≤ n := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  have h (i : I) : ∃ m, i ≠ 1 → i.val ∈ localLowerGroup v L m ∧ i.val ∉ localLowerGroup v L (m+1) := by
    by_cases he : i = 1
    · exact ⟨0,fun h' => (h' he).elim⟩
    obtain ⟨m,hm⟩ := swan_jump v L π hπ hJ i he
    exact ⟨m,fun _ => hm⟩
  choose k hk using h
  refine ⟨k,hk,fun i hi => ?_⟩
  by_contra h'
  have ht := local_lower_subgroup_le v L (n+1) (k i) (by omega) (hk i hi).1
  exact hi (Subtype.ext (hn _ ht))


theorem swan_jump_count (k : I → ℕ) (hk : ∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (k i) ∧
    i.val ∉ localLowerGroup v L (k i+1)) (j : ℕ) :
    (Finset.univ.filter fun i : I => i = 1 ∨ j < k i).card =
      Nat.card (localLowerGroup v L (j+1)) := by
  let H := lowerSubgroup v L (j+1)
  let P := fun i : I => i = 1 ∨ j < k i
  have hp (i : I) : P i ↔ i.val ∈ localLowerGroup v L (j+1) := by
    by_cases e : i = 1
    · subst i
      exact iff_of_true (Or.inl rfl) (lowerSubgroup v L (j+1)).one_mem
    simp only [P,e,false_or]
    refine ⟨fun h => local_lower_subgroup_le v L _ _ h (hk i e).1,fun h => ?_⟩
    by_contra hh
    exact (hk i e).2 (local_lower_subgroup_le v L _ _ (by omega) h)
  let e : {i : I // P i} ≃ H :=
    ⟨fun i => ⟨i.val.val,(hp _).mp i.property⟩,fun i =>
      ⟨⟨i.val,local_lower_subgroup_le v L 0 (j+1) (Nat.zero_le _) i.property⟩,(hp _).mpr i.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  change (Finset.univ.filter P).card = Nat.card H
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype P]


theorem swan_different_sum (n : ℕ) (hn : ∀ σ ∈ localLowerGroup v L (n+1), σ = 1) :
    ∃ k : I → ℕ, (∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (k i) ∧
      i.val ∉ localLowerGroup v L (k i+1)) ∧
      (∑ i ∈ Finset.univ.erase 1, (k i+1)) + (n+1) =
        Nat.card I + ∑ j ∈ Finset.range n, Nat.card (localLowerGroup v L (j+1)) := by
  obtain ⟨k,hk,h⟩ := swan_jump_spec v L n hn
  refine ⟨k,hk,?_⟩
  rw [Nat.card_eq_fintype_card]
  have he := swan_jump_sum 1 k n h
  refine Eq.trans ?_ (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => swan_jump_count v L k hk j))
  convert he using 3
  all_goals first | (ext i; simp) | congr 3

end SelmerRank.HigherRecord
