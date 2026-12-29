import SelmerRank.HigherOrrScaleBound
import SelmerRank.HigherOrrBox

/-! The determinant-one lower triangular factor is confined to a compact set by a uniform entry bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticArchChart.completionProper
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 K)
local notation "G" => ArchBlock K n
local notation "T" => Matrices (n+1) K

theorem orr_lower_closed {F : Type} [NormedField F] :
    IsClosed (lowerGroup (n+1) F : Set (GL (Fin (n+1)) F)) := by
  let Z (i j : Fin (n+1)) := {g : GL (Fin (n+1)) F | g.val i j = 0}
  have he : (lowerGroup (n+1) F : Set (GL (Fin (n+1)) F)) =
      ⋂ i, ⋂ j, ⋂ _ : i < j, Z i j := by
    ext g
    simp only [Set.mem_iInter]
    rfl
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val : Continuous (Units.val : GL (Fin (n+1)) F → Matrix (Fin (n+1)) (Fin (n+1)) F))))
    continuous_const

def orrCompact (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) : Set (ArchBlock K n) :=
  Set.pi Set.univ fun v => (lowerGroup (n+1) v.Completion : Set _) ∩ specialBox _ _ R

theorem orr_compact (R : ℝ) : IsCompact (orrCompact K n R) :=
  isCompact_univ_pi fun _ => (special_box_compact R).inter_left orr_lower_closed

theorem orr_lower_entry (X C : G) (B : M) (hc : ∀ v, C v ∈ orrUnitaryGroup v (n+1))
    (v : InfinitePlace K) (i j : Fin (n+1)) :
    ‖(orrArchMatrix B v * (X v).val * ((C v)⁻¹).val) i j‖ ≤
      (n+1:ℕ) * orrHeight X (B i) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin (n+1), orrHeight X (B i) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      have hu := orr_unit_entry v _ ((orrUnitaryGroup v (n+1)).inv_mem (hc v)) k j
      refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_
      exact (orr_row_norm (fun w => (X w).val) (fun w => (GeneralLinearGroup.det (X w)).ne_zero)
        (B i) _).mp le_rfl v k
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]


theorem orr_inverse_bound (K : Type) [Field K] [NumberField K] (R : ℝ) (hR : 0 ≤ R) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ (b : 𝓞 K), (∀ v : InfinitePlace K, ‖algebraMap K v.Completion (b:K)‖ ≤ R) →
      ∀ v : InfinitePlace K, ‖(algebraMap K v.Completion (b:K))⁻¹‖ ≤ t := by
  let S := (integralArchBox (K:=K) R) ×ˢ (Set.univ : Set (InfinitePlace K))
  have hf : S.Finite := (integralArchBox_finite R hR).prod Set.finite_univ
  let f (p : 𝓞 K × InfinitePlace K) := ‖(algebraMap K p.2.Completion (p.1:K))⁻¹‖
  obtain ⟨t,ht⟩ := (hf.image f).bddAbove
  refine ⟨max 1 t,le_max_left _ _,fun b hb v => le_trans (ht ?_) (le_max_right _ _)⟩
  exact ⟨(b,v),⟨norm_mixed _ _ hb,Set.mem_univ _⟩,rfl⟩


def orrFactor (X C : G) (B : M) (hB : B.det ≠ 0)
    (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i) : G :=
  blockMap K n (orrNormalizedRows B hB) * X * C⁻¹ * (fun v => orrDiagonal v q hq)⁻¹

theorem orr_factor_det (X C : G) (B : M) (hB : B.det ≠ 0)
    (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i) (hp : ∏ i, q i = 1)
    (hx : ∀ v, GeneralLinearGroup.det (X v) = 1)
    (hc : ∀ v, GeneralLinearGroup.det (C v) = 1) (v : InfinitePlace K) :
    GeneralLinearGroup.det (orrFactor X C B hB q hq v) = 1 := by
  have hd : GeneralLinearGroup.det (orrDiagonal v q hq) = 1 := by
    apply Units.ext
    change (diagonal (fun i => quarticArchReal v (q i))).det = 1
    rw [det_diagonal,←map_prod,hp,map_one]
  change GeneralLinearGroup.det
    (GeneralLinearGroup.map (algebraMap K v.Completion) (orrNormalizedRows B hB) *
      X v * (C v)⁻¹ * (orrDiagonal v q hq)⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,GeneralLinearGroup.map_det,
    orr_normalized_det,hx,hc,hd,map_one]
  simp

theorem orr_factor_entry (X C : G) (B : M) (hB : B.det ≠ 0)
    (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i) (v : InfinitePlace K) (i j : Fin (n+1)) :
    (orrFactor X C B hB q hq v).val i j =
      (if i = Fin.last n then (algebraMap K v.Completion (algebraMap (𝓞 K) K B.det))⁻¹ else 1) *
        (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val) i j *
        (quarticArchReal v (q j))⁻¹ := by
  let f := algebraMap K v.Completion
  let t := orrRowDet B hB
  let a (i : Fin (n+1)) := if i = Fin.last n then (t⁻¹).val else 1
  change (((diagonal a * (B.map (algebraMap (𝓞 K) K))).map f * (X v).val *
    ((C v)⁻¹).val * ((orrDiagonal v q hq)⁻¹).val) i j) = _
  have hd : ((orrDiagonal v q hq)⁻¹).val = diagonal (fun k => (quarticArchReal v (q k))⁻¹) := by
    let z := orrDiagonal v q hq
    apply z.isUnit.mul_left_cancel
    refine z.val_inv.trans ?_
    change 1 = diagonal (fun k => quarticArchReal v (q k)) * _
    rw [diagonal_mul_diagonal]
    apply Matrix.ext
    intro l m
    have hz := (map_ne_zero_iff _ (quarticArchReal v).injective).mpr (hq l).ne'
    by_cases he : l = m
    · subst m
      rw [Matrix.one_apply_eq,diagonal_apply_eq,mul_inv_cancel₀ hz]
    · rw [Matrix.one_apply_ne he,diagonal_apply_ne _ he]
  rw [Matrix.map_mul,diagonal_map (map_zero f),hd]
  change (diagonal (fun k => f (a k)) * orrArchMatrix B v * (X v).val * ((C v)⁻¹).val *
    diagonal (fun k => (quarticArchReal v (q k))⁻¹)) i j = _
  rw [mul_diagonal,mul_assoc (diagonal (fun k => f (a k))),mul_assoc (diagonal (fun k => f (a k))),diagonal_mul]
  by_cases he : i = Fin.last n
  · rw [show a i = (algebraMap (𝓞 K) K B.det)⁻¹ from (ite_eq_left he).trans rfl,ite_eq_left he,map_inv₀]
  · rw [show a i = 1 from ite_eq_right he,ite_eq_right he,map_one]


theorem orr_factor_mem (X C : G) (B : M) (hB : B.det ≠ 0)
    (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i) (hp : ∏ i, q i = 1)
    (hx : ∀ v, GeneralLinearGroup.det (X v) = 1)
    (hc : ∀ v, GeneralLinearGroup.det (C v) = 1)
    (hL : ∀ v, (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val).IsLowerTriangular)
    (t R : ℝ) (ht : 1 ≤ t)
    (hb : ∀ v : InfinitePlace K, ‖(algebraMap K v.Completion (algebraMap (𝓞 K) K B.det))⁻¹‖ ≤ t)
    (h : ∀ v i j, ‖(orrArchMatrix B v * (X v).val * ((C v)⁻¹).val) i j‖ ≤ R * q j) :
    orrFactor X C B hB q hq ∈ orrCompact K n (t * R) := by
  refine fun v _ => ⟨?_,orr_factor_det X C B hB q hq hp hx hc v,fun i j => ?_⟩
  · intro i j hij
    change i < j at hij
    rw [orr_factor_entry,(hL v) hij,mul_zero,zero_mul]
  · rw [orr_factor_entry,norm_mul,norm_mul,norm_inv,quarticArchReal_norm,abs_of_pos (hq j)]
    have hs : ‖(if i = Fin.last n then
        (algebraMap K v.Completion (algebraMap (𝓞 K) K B.det))⁻¹ else 1)‖ ≤ t := by
      split
      · exact hb v
      · simpa using ht
    rw [←div_eq_mul_inv,div_le_iff₀ (hq j),mul_assoc t R]
    exact mul_le_mul hs (h v i j) (norm_nonneg _) (zero_le_one.trans ht)

end SelmerRank.HigherRecord
