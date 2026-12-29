import SelmerRank.HigherOrrGreedy

/-! Heights of integral rows measured after applying a block of
archimedean matrices, and the Northcott property of this height. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix Module Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherWeilLattice HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def orrMixedRow (a : Fin m → 𝓞 K) : Space m K := fun j => mixedEmbedding K (a j : K)

theorem orr_mixed_row_injective : Function.Injective (orrMixedRow (K:=K) (m:=m)) :=
  fun _ _ h => funext fun j => integerArchEmbedding_injective (congrFun h j)

theorem orr_mixed_row_mem (a : Fin m → 𝓞 K) :
    orrMixedRow a ∈ lattice (fun _ => (1 : (NFFractionalIdeal K)ˣ)) := by
  rw [lattice_mem]
  refine ⟨orrRow a,fun i => ?_,rfl⟩
  rw [Units.val_one,FractionalIdeal.mem_one_iff]
  exact ⟨a i,rfl⟩

def rowOperator (X : Matrices m K) (hX : ∀ v, (X v).det ≠ 0) : RegularMatrix m K :=
  ⟨fun v => (X v)ᵀ,fun v => by rw [det_transpose]; exact hX v⟩

def rowHeight (X : Matrices m K) (hX : ∀ v, (X v).det ≠ 0) (a : Fin m → 𝓞 K) : ℝ :=
  ‖matrixEquiv (rowOperator X hX) (orrMixedRow a)‖

theorem orr_height_northcott {E ι V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Finite ι] (b : Basis ι ℝ E) (f : V → E) (hf : Function.Injective f)
    (hm : ∀ a, f a ∈ Submodule.span ℤ (Set.range b)) (g : E ≃L[ℝ] E) :
    Northcott (fun a => ‖g (f a)‖) := by
  refine ⟨fun c => ?_⟩
  have h := (g.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 c)).isBounded
  apply ((ZSpan.setFinite_inter b h).preimage hf.injOn).subset
  intro a ha
  refine ⟨?_,hm a⟩
  change g (f a) ∈ Metric.closedBall 0 c
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ha

theorem row_height_northcott (X : Matrices m K) (hX : ∀ v, (X v).det ≠ 0) :
    Northcott (rowHeight X hX) := by
  let I : Ideals m K := fun _ => 1
  refine orr_height_northcott (basis I) orrMixedRow orr_mixed_row_injective
    (fun a => ?_) (matrixEquiv (rowOperator X hX))
  rw [basis_span]
  exact orr_mixed_row_mem a

theorem orr_row_apply (X : Matrices m K) (hX : ∀ v, (X v).det ≠ 0) (a : Fin m → 𝓞 K)
    (v : InfinitePlace K) :
    tupleEquiv m K (matrixEquiv (rowOperator X hX) (orrMixedRow a)) v =
      (fun i => algebraMap K v.Completion (a i:K)) ᵥ* X v := by
  change tupleEquiv m K (operator (rowOperator X hX).val (orrMixedRow a)) v = _
  rw [operator_apply]
  change (X v)ᵀ *ᵥ _ = _
  rw [mulVec_transpose]
  congr 1
  funext i
  exact QuarticPoint.archCompletionOfMixed_rational _ _


theorem orr_row_norm [NeZero m] (X : Matrices m K) (hX : ∀ v, (X v).det ≠ 0) (a : Fin m → 𝓞 K) (R : ℝ) :
    rowHeight X hX a ≤ R ↔
      ∀ (v : InfinitePlace K) (j : Fin m),
        ‖((fun i => algebraMap K v.Completion (a i:K)) ᵥ* X v) j‖ ≤ R := by
  let Y := matrixEquiv (rowOperator X hX) (orrMixedRow a)
  have he (v : InfinitePlace K) (j : Fin m) :
      ‖((fun i => algebraMap K v.Completion (a i:K)) ᵥ* X v) j‖ = normAtPlace v (Y j) := by
    rw [←orr_row_apply X hX a v]
    exact QuarticPoint.archCompletionOfMixed_norm _ _
  change ‖Y‖ ≤ R ↔ _
  constructor
  · intro h v j
    rw [he]
    have ht := (norm_le_pi_norm Y j).trans h
    rw [norm_eq_sup'_normAtPlace] at ht
    exact (Finset.le_sup' _ (Finset.mem_univ v)).trans ht
  · intro h
    have hl : 0 ≤ R := (norm_nonneg _).trans (h (Classical.arbitrary _) 0)
    apply (pi_norm_le_iff_of_nonneg hl).mpr
    intro j
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.sup'_le _ _ fun v _ => (he v j).symm.trans_le (h v j)

end SelmerRank.HigherRecord
