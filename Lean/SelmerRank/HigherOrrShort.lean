import SelmerRank.HigherOrrMinkowski
import SelmerRank.HigherOrrGram

/-! A row shorter than the j-th greedy minimum has zero j-th
coordinate after rotating to the triangular basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix Module
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherWeilLattice HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 K)
local notation "G" => ArchBlock K n
local notation "T" => Matrices (n+1) K

def orrPlaceRow (v : InfinitePlace K) (y : Fin (n+1) → K) : Fin (n+1) → v.Completion :=
  fun i => algebraMap K v.Completion (y i)

def orrHeight (X : G) : (Fin (n+1) → 𝓞 K) → ℝ :=
  rowHeight (fun v => (X v).val) (fun v => (GeneralLinearGroup.det (X v)).ne_zero)

theorem orr_height_rows (X : G) : ∃ B : M, B.det ≠ 0 ∧ GreedyRows (orrHeight X) B ∧
    Monotone (fun i => orrHeight X (B i)) := by
  let : Northcott (orrHeight X) := row_height_northcott _ _
  exact orr_greedy_rows _

theorem orr_height_positive (X : G) (a : Fin (n+1) → 𝓞 K) (ha : a ≠ 0) :
    0 < orrHeight X a := by
  apply norm_pos_iff.mpr
  intro he
  exact ha (orr_mixed_row_injective ((matrixEquiv _).injective
    (he.trans (by rw [show orrMixedRow (0 : Fin (n+1) → 𝓞 K) = 0 by funext j; simp [orrMixedRow],map_zero]))))

theorem orr_greedy_zero (X C : G) (B : M) (hB : GreedyRows (orrHeight X) B)
    (v : InfinitePlace K) (hL : (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val).IsLowerTriangular)
    (a : Fin (n+1) → 𝓞 K) (j : Fin (n+1)) (ha : orrHeight X a < orrHeight X (B j)) :
    (orrPlaceRow v (orrRow a) ᵥ* ((X v).val * ((C v)⁻¹).val)) j = 0 := by
  have he := hB.2 j a ha
  generalize orrRow a = y at he ⊢
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [mul_assoc] at hL
    exact hL hi
  | zero => rw [show orrPlaceRow v 0 = 0 by funext i; exact map_zero _,zero_vecMul]; rfl
  | add x y hx hy hx' hy' =>
    have he : orrPlaceRow v (x+y) = orrPlaceRow v x + orrPlaceRow v y := by
      funext i
      exact map_add _ _ _
    rw [he,add_vecMul,Pi.add_apply,hx',hy',add_zero]
  | smul t x hx hx' =>
    have he : orrPlaceRow v (t • x) = algebraMap K v.Completion t • orrPlaceRow v x := by
      funext i
      exact map_mul _ _ _
    rw [he,smul_vecMul,Pi.smul_apply,hx',smul_zero]


omit [NumberField K] in
theorem orr_unit_entry (v : InfinitePlace K) (C : GL (Fin (n+1)) v.Completion)
    (hc : C ∈ orrUnitaryGroup v (n+1)) (i j : Fin (n+1)) : ‖C.val i j‖ ≤ 1 := by
  have h := unitary_row_sum v C hc i
  have he : ‖C.val i j‖^2 ≤ 1 := h ▸ Finset.single_le_sum
    (f:=fun j => ‖C.val i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

theorem orr_short_zero (X C : G) (B : M) (hB : GreedyRows (orrHeight X) B)
    (hL : ∀ v, (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val).IsLowerTriangular)
    (hc : ∀ v, C v ∈ orrUnitaryGroup v (n+1))
    (a : Fin (n+1) → 𝓞 K)
    (h : ∀ v j, ‖(orrPlaceRow v (orrRow a) ᵥ* ((X v).val * ((C v)⁻¹).val)) j‖ ≤
      orrHeight X (B j) / (2*((n+1:ℕ):ℝ))) : a = 0 := by
  by_contra ha
  let r := orrHeight X a
  have hr : 0 < r := orr_height_positive X a ha
  have hm : 0 < ((n+1:ℕ):ℝ) := by positivity
  have he : orrHeight X a ≤ r/2 := by
    apply (orr_row_norm _ _ a _).mpr
    intro v i
    let z := orrPlaceRow v (orrRow a) ᵥ* ((X v).val * ((C v)⁻¹).val)
    have hz (j : Fin (n+1)) : ‖z j‖ ≤ r / (2*((n+1:ℕ):ℝ)) := by
      by_cases h' : orrHeight X (B j) ≤ r
      · exact (h v j).trans (div_le_div_of_nonneg_right h' (by positivity))
      · rw [show z j = 0 from orr_greedy_zero X C B hB v (hL v) a j (lt_of_not_ge h'),norm_zero]
        positivity
    have he : z ᵥ* (C v).val = orrPlaceRow v (orrRow a) ᵥ* (X v).val := by
      unfold z
      rw [vecMul_vecMul,mul_assoc,show ((C v)⁻¹).val * (C v).val = 1 from (C v).inv_val,mul_one]
    change ‖(orrPlaceRow v (orrRow a) ᵥ* (X v).val) i‖ ≤ _
    rw [←he,vecMul_apply,dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (n+1), r/(2*((n+1:ℕ):ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (orr_unit_entry v (C v) (hc v) j i)).trans (hz j)
      _ = r/2 := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
  change r ≤ r/2 at he
  linarith

end SelmerRank.HigherRecord
