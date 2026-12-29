import SelmerRank.ArchHilbert
import SelmerRank.QuarticLowDiscSolubility
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Norm equations over finite residue fields and at archimedean places. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem hilbert_arch_index {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (d : Kˣ) :
    (quadraticNorms (archUnitsMap w d)).index ∣ 2 := by
  rw [Subgroup.index_dvd_two_iff]
  refine ⟨-1,fun a => ?_⟩
  rw [←normBit_eq_zero,←normBit_eq_zero]
  rcases w.isReal_or_isComplex with hw|hw
  · let e := Completion.ringEquivRealOfIsReal hw
    rw [← normBit_ringEquiv e,← normBit_ringEquiv e _ a,realNormBit,realNormBit]
    by_cases ha : 0 ≤ e (a.val)
    · exact Or.inr (by simp [not_lt.mpr ha])
    · left
      simp [not_lt.mpr (neg_nonneg.mpr (le_of_not_ge ha))]
  · exact Or.inr (by rw [←normBit_ringEquiv (Completion.ringEquivComplexOfIsComplex hw),
      complexNormBit])

section Residue
variable {k : Type} [Field k] [Fintype k]

theorem hilbert_square_count :
    Fintype.card k < 2 * (Finset.univ.image (fun x : k => x^2)).card := by
  let s := Finset.univ.erase (0:k)
  let f := fun x : k => x^2
  have hs : s.card ≤ 2 * (s.image f).card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp ha
    have hsub : s.filter (fun x => f x = a) ⊆ {b,-b} := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2.trans hb.symm
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp h
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hi : s.image f ⊂ Finset.univ.image f := by
    refine ⟨Finset.image_subset_iff.mpr (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)),?_⟩
    intro h
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f (Finset.mem_univ 0)))
    exact (Finset.mem_erase.mp hb).1 (sq_eq_zero_iff.mp (hb'.trans (zero_pow (by decide))))
  have ht := Finset.card_lt_card hi
  have hcard : s.card = Fintype.card k - 1 := by simp [s]
  rw [hcard] at hs
  change Fintype.card k < 2 * (Finset.univ.image f).card
  omega

theorem hilbert_residue_norm (a d : k) (hd : d ≠ 0) :
    ∃ x y : k, x^2 - d*y^2 = a := by
  let s := Finset.univ.image (fun x : k => x^2)
  let f := fun z : k => a + d*z
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hd (add_left_cancel h)
  have hc : (s.image f).card = s.card := Finset.card_image_of_injective _ hf
  have h := hilbert_square_count (k:=k)
  have hn : (s ∩ s.image f).Nonempty := by
    by_contra hn
    have ht := Finset.card_union_add_card_inter s (s.image f)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,hc] at ht
    have hg := Finset.card_le_univ (s ∪ s.image f)
    change Fintype.card k < 2*s.card at h
    omega
  obtain ⟨z,hz⟩ := hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hz
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h₁
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h₂
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hu
  exact ⟨x,y,by rw [hx,←he,←hy]; unfold f; ring⟩

theorem hilbert_residue_square_pair (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare a ∨ IsSquare b ∨ IsSquare (a*b) := by
  by_cases hx : IsSquare a
  · exact Or.inl hx
  by_cases hy : IsSquare b
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ((quadraticChar_one_iff_isSquare (mul_ne_zero ha hb)).mp ?_))
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy]
  norm_num

end Residue
end SelmerRank.HigherRecord

