import SelmerRank.QuarticArchSmallWindow
import SelmerRank.QuarticCoefficientTopology

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical MatrixGroups NumberField Topology Pointwise ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

local instance archWindowBoundCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

local instance archWindowBoundNormed (v : InfinitePlace K) : NontriviallyNormedField v.Completion where
  toNormedField := inferInstance
  non_trivial := ⟨2,by rw [quarticArchWindow_norm_two]; norm_num⟩

def quarticArchWindowBasisImage (g : QuarticArchGroup K) (v : InfinitePlace K) (j : Fin 5) :
    Fin 5→v.Completion :=
  (g v • BinaryQuartic.ofCoeffs (Pi.single j 1)).coeffs

theorem quarticArchWindowBasisImage_continuous : Continuous (quarticArchWindowBasisImage (K:=K)) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro j
  exact (quarticCoefficientProjectiveAction_continuous_fixed
    (BinaryQuartic.ofCoeffs (Pi.single j 1))).comp (continuous_apply v)

theorem quarticArchWindowBasisImage_action (g : QuarticArchGroup K) (r : QuarticArchSpace K)
    (v : InfinitePlace K) (i : Fin 5) :
    ((g • r) v).coeffs i=∑ j,quarticArchWindowBasisImage g v j i*(r v).coeffs j := by
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (g v).unop
  have he : op (ProjGenLinGroup.mk G)=g v := unop_injective hG
  change (g v • r v).coeffs i=_
  simp only [quarticArchWindowBasisImage,←he,quarticProjective_smul_mk]
  have h := congrFun (quarticTransformMatrix_mulVec G.val (r v).coeffs) i
  simp only [Matrix.mulVec,dotProduct,quarticTransformMatrix,quarticDirectionTransform,
    BinaryQuartic.ofCoeffs_coeffs] at h
  exact h.symm

theorem quarticArchCompact_action_bound (W : Set (QuarticArchGroup K)) (hW : IsCompact W) :
    ∃ C : ℝ,0<C ∧ ∀ g∈W,∀ (r : QuarticArchSpace K) (D : ℝ),
      (∀ v i,‖(r v).coeffs i‖≤D) → ∀ v i,‖((g • r) v).coeffs i‖≤C*D := by
  obtain ⟨B,hB⟩ := hW.exists_bound_of_continuousOn quarticArchWindowBasisImage_continuous.continuousOn
  let A := max 1 B
  have hA : 0<A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨5*A,by positivity,?_⟩
  intro g hg r D hD v i
  rw [quarticArchWindowBasisImage_action]
  calc
    _ ≤ ∑ j,‖quarticArchWindowBasisImage g v j i*(r v).coeffs j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 5,A*D := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      refine mul_le_mul ?_ (hD v j) (norm_nonneg _) hA.le
      exact (norm_le_pi_norm (quarticArchWindowBasisImage g v j) i).trans
        ((norm_le_pi_norm (quarticArchWindowBasisImage g v) j).trans
          ((norm_le_pi_norm (quarticArchWindowBasisImage g) v).trans ((hB g hg).trans (le_max_right _ _))))
    _ = _ := by simp [mul_assoc]

theorem quarticArchSmallWindowOrbit_bound :
    ∃ C : ℝ,0<C ∧ ∀ (r : QuarticArchSpace K) (D : ℝ),
      (∀ v i,‖(r v).coeffs i‖≤D) → ∀ f∈quarticArchSmallWindowOrbit r,∀ v i,‖(f v).coeffs i‖≤C*D := by
  obtain ⟨C,hC,h⟩ := quarticArchCompact_action_bound (K:=K) _ quarticArchSmallWindow_compact
  refine ⟨C,hC,?_⟩
  rintro r D hD _ ⟨g,hg,rfl⟩
  exact h g hg r D hD

end SelmerRank


