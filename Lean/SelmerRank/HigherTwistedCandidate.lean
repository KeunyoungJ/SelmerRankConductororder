import SelmerRank.HigherErrorPowers
import SelmerRank.CubicWeilValue

/-! A common finite box for the residue cylinders and the archimedean
orbit windows. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory Set Metric
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite HigherSiegel
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
    (t : Data d K) (I : CubicWeilFinite.Ideals d K)
    (hI : ∀ x : Fin d → K, (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ x))) ↔
      (fun i => mixedEmbedding K (x i)) ∈ lattice I)

theorem coords_embed (x : Fin d → K) : vectorCoords (embed x) = embedding x := by
  have h : tupleEquiv d K (fun i => mixedEmbedding K (x i)) = embed x :=
    by
      funext v i
      change QuarticPoint.archCompletionOfMixed v (mixedEmbedding K (x i)) = algebraMap K v.Completion (x i)
      exact QuarticPoint.archCompletionOfMixed_rational v (x i)
  rw [vectorCoords,←h,Equiv.symm_apply_apply]
  rfl

def globalRecord (x : GlobalTwistedVectors (twist t)) : AdelicVectors K d :=
  (twistedVectorEquiv (twist t)).symm (twistedDiagonal _ x)

variable {n : ℕ} (t : Data (n+1) K) in
theorem global_record (x : GlobalTwistedVectors (twist t))
    (S : Finset (FinitePrime K)) (J : NonzeroIntegralIdeal K) (c : ℕ) :
    labelResidue S J c (globalRecord t x) =
      twistedGlobalResidue (twist t) (places S J) (orders S J c) x := rfl

include hI in
theorem candidate_box (R : ℝ) (hR : 0 ≤ R) :
    ∃ T : Finset (GlobalTwistedVectors (twist t)), ∀ y,
      y ∈ T ↔ ∀ i, |embedding y.val i| ≤ R := by
  let L := realLattice I
  let F := fun y : GlobalTwistedVectors (twist t) => embedding y.val
  have hi : Function.Injective F := fun _ _ e => Subtype.ext (embedding_injective e)
  have h : {y : GlobalTwistedVectors (twist t) | ∀ i, |embedding y.val i| ≤ R}.Finite := by
    refine ((CubicWeilValue.latticeBox_finite L ⌈R⌉₊).preimage
      (f:=F) hi.injOn).subset (fun y hy => ?_)
    refine ⟨mem_closedBall.mpr ?_,(coordinates t I hI y).property⟩
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hR).mpr (fun i => by rw [Real.norm_eq_abs]; exact hy i)
      |>.trans (Nat.le_ceil _)
  exact ⟨h.toFinset,fun _ => h.mem_toFinset⟩

variable {n : ℕ} (t : Data (n+1) K) in
theorem projected_count_eq (S : Finset (FinitePrime K)) (J : NonzeroIntegralIdeal K) (c : ℕ)
    (r : Residues S J c (n+1)) (U : Set (Index (n+1) K → ℝ))
    (T : Finset (GlobalTwistedVectors (twist t))) (hT : ∀ x, embedding x.val ∈ U → x ∈ T) :
    (Nat.card {x : GlobalTwistedVectors (twist t) //
      twistedGlobalResidue (twist t) (places S J) (orders S J c) x = r ∧ embedding x.val ∈ U}:ℝ) =
    ∑ x ∈ T, if labelResidue S J c (globalRecord t x) = r ∧ embedding x.val ∈ U then (1:ℝ) else 0 := by
  let P := fun x : GlobalTwistedVectors (twist t) =>
    labelResidue S J c (globalRecord t x) = r ∧ embedding x.val ∈ U
  let A := T.filter P
  have h : {x // P x} ≃ ↥A :=
    ⟨fun x => ⟨x.val,Finset.mem_filter.mpr ⟨hT _ x.property.2,x.property⟩⟩,
      fun y => ⟨y.val,(Finset.mem_filter.mp y.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  change (Nat.card {x // P x}:ℝ) = ∑ x ∈ T, if P x then 1 else 0
  rw [Nat.card_congr h,Nat.card_eq_fintype_card,←Finset.sum_filter]
  simp [A]

end SelmerRank.HigherRecord
