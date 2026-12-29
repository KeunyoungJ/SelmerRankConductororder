import SelmerRank.ArchCoordinates
import SelmerRank.BarroeroWidmer

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module
open scoped NumberField Classical Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

instance (a m : IntegralContent K) : DiscreteTopology (coordinateLattice a m) :=
  inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ (pairIntegralLattice a m) (archCoordinates K).symm.toLinearMap))

instance (a m : IntegralContent K) : IsZLattice ℝ (coordinateLattice a m) :=
  inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ (pairIntegralLattice a m) (archCoordinates K).symm.toLinearMap))

theorem coordinateLattice_subset (a m : IntegralContent K) :
    coordinateLattice a m ≤ coordinateLattice a 1 := by
  intro x hx
  change (archCoordinates K).symm x ∈ pairIntegralLattice a m at hx
  change (archCoordinates K).symm x ∈ pairIntegralLattice a 1
  rw [pairIntegralLattice_mem] at hx ⊢
  obtain ⟨⟨u,hu,he⟩,v,hv,hf⟩ := hx
  refine ⟨⟨u,?_,he⟩,v,?_,hf⟩
  · have hh : ((a^4*m).val:NFFractionalIdeal K) ≤ ((a^4*1).val:NFFractionalIdeal K) := by
      apply (FractionalIdeal.coeIdeal_le_coeIdeal' (𝓞 K)⁰ le_rfl).mpr
      simp only [mul_one,Submonoid.coe_mul]
      exact Ideal.mul_le_left
    exact hh hu
  · have hh : ((a^6*m).val:NFFractionalIdeal K) ≤ ((a^6*1).val:NFFractionalIdeal K) := by
      apply (FractionalIdeal.coeIdeal_le_coeIdeal' (𝓞 K)⁰ le_rfl).mpr
      simp only [mul_one,Submonoid.coe_mul]
      exact Ideal.mul_le_left
    exact hh hv

theorem coordinateLattice_separation (a : IntegralContent K) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ (m : IntegralContent K) (x : ArchCoordIndex K → ℝ),
      x ∈ coordinateLattice a m → x ≠ 0 → d ≤ euclideanCoordinateNorm x := by
  let L := coordinateLattice a 1
  have ho : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_singleton_iff.mp ho
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro m x hx hx0
  let y : L := ⟨x,coordinateLattice_subset a m hx⟩
  have hn : ε ≤ ‖x‖ := by
    by_contra! hn
    apply hx0
    exact congrArg Subtype.val (h y (by simpa [dist_zero_right] using hn))
  exact (min_le_left ε 1).trans (hn.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).mpr
    (fun i => by simpa only [Real.norm_eq_abs,euclideanCoordinateNorm] using euclideanCoordinateNorm_ge x i)))

end SelmerRank
