import SelmerRank.SieveIndexTerms

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sieveChoices (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    Finset (Σ _ : Finset (FinitePrime K), Finset (FinitePrime K)) :=
  (sievePositive hC E c).powerset.sigma (fun I => (sieveBad hC E c \ I).powerset)

theorem sieveChoices_mem (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (p : Σ _ : Finset (FinitePrime K), Finset (FinitePrime K)) :
    p ∈ sieveChoices hC E c ↔ p.1 ⊆ sievePositive hC E c ∧ p.2 ⊆ sieveBad hC E c \ p.1 := by
  simp [sieveChoices]

theorem sieveChoices_index_norm (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (p : Σ _ : Finset (FinitePrime K), Finset (FinitePrime K)) (hp : p ∈ sieveChoices hC E c) :
    signedSieveNorm (sieveIndexOf (quotientExponent hC E) p.1 p.2) = sieveTermNorm hC E p.1 p.2 := by
  obtain ⟨hi,hj⟩ := (sieveChoices_mem hC E c p).mp hp
  exact sieveIndexOf_norm _ _ _ (fun v hv => Nat.pos_of_ne_zero ((mem_sievePositive _ _ _ _).mp (hi hv)).2)
    (Finset.disjoint_left.mpr fun _ hv hw => (Finset.mem_sdiff.mp (hj hw)).2 hv)

theorem pairSieveTruncated_fixed_index (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (Y : ℝ) (test : Finset (FinitePrime K) → ℝ) :
    pairSieveTruncated hC E c Y test =
      ∑ a ∈ signedSieveCutoff K Y,
        if sieveIndexCompatible hC E c a then (-1:ℝ)^(sieveIndexNegative a).card*test (sieveIndexPositive a) else 0 := by
  let T := (sieveChoices hC E c).filter (fun p => sieveTermNorm hC E p.1 p.2 ≤ Y)
  let U := (signedSieveCutoff K Y).filter (sieveIndexCompatible hC E c)
  have hT : pairSieveTruncated hC E c Y test =
      ∑ p ∈ T, (-1:ℝ)^p.2.card*test p.1 := by
    unfold T
    rw [Finset.sum_filter,sieveChoices,Finset.sum_sigma]
    rfl
  rw [hT,← Finset.sum_filter]
  change _ = ∑ a ∈ U, (-1:ℝ)^(sieveIndexNegative a).card*test (sieveIndexPositive a)
  symm
  apply Finset.sum_bij (fun (a : LocalExponentList K) _ =>
    (⟨sieveIndexPositive a,sieveIndexNegative a⟩ : Σ _ : Finset (FinitePrime K), Finset (FinitePrime K)))
  · intro a ha
    obtain ⟨haY,hcomp⟩ := Finset.mem_filter.mp ha
    obtain ⟨hi,hj,he⟩ := sieveIndexCompatible_spec hC E c a hcomp
    let p : Σ _ : Finset (FinitePrime K), Finset (FinitePrime K) := ⟨sieveIndexPositive a,sieveIndexNegative a⟩
    have hp := (sieveChoices_mem hC E c p).mpr ⟨hi,hj⟩
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    rw [← sieveChoices_index_norm hC E c p hp,← he]
    exact (mem_signedSieveCutoff Y a).mp haY
  · intro a ha b hb hab
    have he := (sieveIndexCompatible_spec hC E c a (Finset.mem_filter.mp ha).2).2.2
    have he' := (sieveIndexCompatible_spec hC E c b (Finset.mem_filter.mp hb).2).2.2
    have hp := congrArg Sigma.fst hab
    have hn := congrArg (fun p : Σ _ : Finset (FinitePrime K), Finset (FinitePrime K) => p.2) hab
    change sieveIndexPositive a = sieveIndexPositive b at hp
    change sieveIndexNegative a = sieveIndexNegative b at hn
    rw [he,he',hp,hn]
  · intro p hp
    obtain ⟨hp',hpY⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := (sieveChoices_mem hC E c p).mp hp'
    let a := sieveIndexOf (quotientExponent hC E) p.1 p.2
    have hf : ∀ v ∈ p.1, 0 < quotientExponent hC E v := fun v hv =>
      Nat.pos_of_ne_zero ((mem_sievePositive _ _ _ _).mp (hi hv)).2
    have hd : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun _ hv hw => (Finset.mem_sdiff.mp (hj hw)).2 hv
    refine ⟨a,Finset.mem_filter.mpr ⟨(mem_signedSieveCutoff Y a).mpr ?_,
      sieveIndexOf_compatible hC E c _ _ hi hj⟩,?_⟩
    · rw [sieveChoices_index_norm hC E c p hp']
      exact hpY
    · rw [sieveIndexOf_positive _ _ _ hf,sieveIndexOf_negative _ _ _ hf hd]
  · intro a ha
    rfl

end SelmerRank
