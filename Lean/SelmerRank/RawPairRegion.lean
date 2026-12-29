import SelmerRank.ArchConductorVolume
import SelmerRank.RawPairSieve

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Filter Set
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawPairRegion (a : IntegralContent K) (Z : ℝ) : Set (Pair K) :=
  {p | p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
    contentIdeal p ≤ (a.val:NFFractionalIdeal K) ∧ pairHeightAt a p < Z}

theorem archPairOf_injective : Function.Injective (archPairOf : Pair K → ArchPair K) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (mixedEmbedding_injective K (congrArg Prod.fst h)) (mixedEmbedding_injective K (congrArg Prod.snd h))

theorem rawPairRegion_finite (a : IntegralContent K) (Z : ℝ) : (rawPairRegion a Z).Finite := by
  by_cases hZ : 0 < Z
  · have hA : 0 < excessNorm a := zero_lt_one.trans_le (excessNorm_one_le a)
    obtain ⟨R,hR,hbound⟩ := archShell_box_bound (K := K) (show 0 < Z*(excessNorm a)^12 by positivity)
    let I : (NFFractionalIdeal K)ˣ := Units.mk0 ((a.val^4 : Ideal (𝓞 K)):NFFractionalIdeal K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ (nonZeroDivisors.ne_zero a.property)))
    let J : (NFFractionalIdeal K)ˣ := Units.mk0 ((a.val^6 : Ideal (𝓞 K)):NFFractionalIdeal K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ (nonZeroDivisors.ne_zero a.property)))
    let S := Metric.closedBall (0 : mixedSpace K) R
    have hs : (S ∩ (idealLattice K I : Set (mixedSpace K))).Finite := by
      rw [← span_idealLatticeBasis]
      exact ZSpan.setFinite_inter (fractionalIdealLatticeBasis K I) Metric.isBounded_closedBall
    have ht : (S ∩ (idealLattice K J : Set (mixedSpace K))).Finite := by
      rw [← span_idealLatticeBasis]
      exact ZSpan.setFinite_inter (fractionalIdealLatticeBasis K J) Metric.isBounded_closedBall
    apply ((hs.prod ht).preimage archPairOf_injective.injOn).subset
    intro p hp
    obtain ⟨ha,hb,hr,hc,hH⟩ := hp
    have hh : archPairOf p ∈ archShell (Z*(excessNorm a)^12) univ := by
      refine ⟨⟨archRegular_pair p ha hb,(archUnitRegion_pair p).mpr hr⟩,?_,mem_univ _⟩
      rw [archPairHeight_pair]
      exact (div_lt_iff₀ (pow_pos hA 12)).mp hH
    have hnorm := hbound _ hh
    change max ‖(archPairOf p).1‖ ‖(archPairOf p).2‖ ≤ R at hnorm
    have hcoeff := (pair_integral_iff_content p a).mpr hc
    exact ⟨⟨by simpa [S,Metric.mem_closedBall,dist_zero_right] using (le_max_left _ _).trans hnorm,
        (mem_idealLattice K I).mpr ⟨p.val.1,hcoeff.1,rfl⟩⟩,
      ⟨by simpa [S,Metric.mem_closedBall,dist_zero_right] using (le_max_right _ _).trans hnorm,
        (mem_idealLattice K J).mpr ⟨p.val.2,hcoeff.2,rfl⟩⟩⟩
  · have he : rawPairRegion a Z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hH : 0 ≤ pairHeightAt a p := by
        rw [pairHeightAt,← archPairHeight_pair]
        positivity [archPairHeight_nonneg (archPairOf p)]
      exact (not_lt_of_ge (le_of_not_gt hZ)) (hH.trans_lt hp.2.2.2.2)
    rw [he]
    exact finite_empty

def rawPairs (a : IntegralContent K) (Z : ℝ) : Finset (Pair K) :=
  (rawPairRegion_finite a Z).toFinset

theorem mem_rawPairs (a : IntegralContent K) (Z : ℝ) (p : Pair K) :
    p ∈ rawPairs a Z ↔ p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
      contentIdeal p ≤ (a.val:NFFractionalIdeal K) ∧ pairHeightAt a p < Z :=
  Set.Finite.mem_toFinset _

def excessContent (a : IntegralContent K) (p : Pair K) : IntegralContent K :=
  if h : contentIdeal p ≤ (a.val:NFFractionalIdeal K) then (exists_excess_content p a h).choose else 1

theorem excessContent_spec (a : IntegralContent K) (p : Pair K)
    (h : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) :
    contentIdeal p = (a.val:NFFractionalIdeal K)*((excessContent a p).val:NFFractionalIdeal K) := by
  rw [excessContent,dite_eq_left h]
  exact (exists_excess_content p a h).choose_spec

theorem excessContent_one_iff (a : IntegralContent K) (p : Pair K)
    (h : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) :
    excessContent a p = 1 ↔ contentIdeal p = (a.val:NFFractionalIdeal K) := by
  have he := excessContent_spec a p h
  constructor
  · intro h1
    simpa [h1] using he
  · intro h1
    have hA : (a.val:NFFractionalIdeal K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero a.property)
    rw [h1] at he
    have hC := mul_left_cancel₀ hA ((mul_one (a.val:NFFractionalIdeal K)).trans he)
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective' (S := (𝓞 K)⁰) (P := K) le_rfl
    simpa using hC.symm

end SelmerRank
