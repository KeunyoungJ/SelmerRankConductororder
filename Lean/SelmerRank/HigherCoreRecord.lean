import SelmerRank.HigherPointwiseRecord
import SelmerRank.HigherProjectedDiscrepancy

/-! Finite box cutoffs for the actual beta lattice on the full
compact core. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open HigherRecord
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K]

theorem candidate {d : ℕ} (P : (Fin d → K) → Prop) (R : ℝ)
    (h : {y : Fin d → K | P y ∧ ∀ i, ‖mixedEmbedding K (y i)‖ ≤ R}.Finite) :
    ∃ B : Finset (Fin d → K), ∀ y, y ∈ B ↔ P y ∧ ∀ i, ‖mixedEmbedding K (y i)‖ ≤ R :=
  ⟨h.toFinset,fun _ => h.mem_toFinset⟩

section Four
open QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.adelicAction

theorem core_support_four (D : ∀ q : Class K, CoverFour q)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (q : Class K) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∃ B : Finset (Fin 20 → K),
        (∀ y, y ∈ B ↔ integralFour q y ∧
          ∀ i, ‖mixedEmbedding K (y i)‖ ≤ C * Z^(boxExponent 24 (Module.finrank ℚ K) ε)) ∧
        ∀ g ∈ bodyCoreFour D Z ε q, ∀ y, integralFour q y →
          Translate actFour W H (Real.log Z/24) g y → y ∈ B := by
  obtain ⟨C,hC,h⟩ := supportFour q (D q).B
    (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i)) W hw H hH
  refine ⟨C,hC,fun Z ε hz he => ?_⟩
  obtain ⟨B,hB⟩ := candidate (integralFour q) _ (h Z ε hz he).1
  exact ⟨B,hB,fun g hg y hy ht => (hB y).mpr ⟨hy,(h Z ε hz he).2 g hg y ht⟩⟩

end Four
section Five
open PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.adelicAction

theorem core_support_five (D : ∀ q : Class K, CoverFive q)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (q : Class K) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∃ B : Finset (Fin 50 → K),
        (∀ y, y ∈ B ↔ integralFive q y ∧
          ∀ i, ‖mixedEmbedding K (y i)‖ ≤ C * Z^(boxExponent 60 (Module.finrank ℚ K) ε)) ∧
        ∀ g ∈ bodyCoreFive D Z ε q, ∀ y, integralFive q y →
          Translate actFive W H (Real.log Z/60) g y → y ∈ B := by
  obtain ⟨C,hC,h⟩ := supportFive q (D q).B
    (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i)) W hw H hH
  refine ⟨C,hC,fun Z ε hz he => ?_⟩
  obtain ⟨B,hB⟩ := candidate (integralFive q) _ (h Z ε hz he).1
  exact ⟨B,hB,fun g hg y hy ht => (hB y).mpr ⟨hy,(h Z ε hz he).2 g hg y ht⟩⟩

end Five

end SelmerRank.HigherSiegel
