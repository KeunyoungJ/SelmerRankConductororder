import SelmerRank.HigherOrrCompact
import SelmerRank.HigherOrrResidues
import SelmerRank.HigherOrrRound

/-! Reduction in SL over a number field via greedy independent rows, a simultaneous integral lower reduction, and finite residue classes. -/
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

theorem orr_reduce_factor (X C : G) (B : M) (hB : B.det ≠ 0)
    (hx : ∀ v, GeneralLinearGroup.det (X v) = 1)
    (hc : ∀ v, GeneralLinearGroup.det (C v) = 1)
    (hu : ∀ v, C v ∈ orrUnitaryGroup v (n+1))
    (hL : ∀ v, (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val).IsLowerTriangular)
    (A : ℝ) (ha : 1 ≤ A)
    (hA : ∀ z : ∀ v : InfinitePlace K, v.Completion, ∃ a : 𝓞 K,
      ∀ v, ‖z v + algebraMap K v.Completion (a:K)‖ ≤ A)
    (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i) (hp : ∏ i, q i = 1)
    (R : ℝ) (hr : ∀ i, orrHeight X (B i) ≤ R * q i)
    (t : ℝ) (ht : 1 ≤ t)
    (hb : ∀ v : InfinitePlace K, ‖(algebraMap K v.Completion (algebraMap (𝓞 K) K B.det))⁻¹‖ ≤ t) :
    ∃ D : M, ∃ hD : D.det ≠ 0, D.det = B.det ∧
      orrFactor X C D hD q hq ∈ orrCompact K n (t * (A * ((n+1:ℕ) * R))) := by
  let L : T := fun v => orrArchMatrix B v * (X v).val * ((C v)⁻¹).val
  have h₀ (v : InfinitePlace K) : ∀ j, L v j j ≠ 0 := by
    apply (hL v).det_ne_zero_iff.mp
    rw [det_mul,orr_arch_det X B hx v]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K v.Completion).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hB))
      (GeneralLinearGroup.det (C v)⁻¹).ne_zero
  obtain ⟨E,he,h⟩ := orr_lower_reduction L hL h₀ A ha hA
  have hd : (E*B).det = B.det := by rw [det_mul,he,one_mul]
  have hmat (v : InfinitePlace K) : orrArchMatrix (E*B) v * (X v).val * ((C v)⁻¹).val =
      orrArchMatrix E v * L v := by rw [orr_arch_matrix_mul,mul_assoc (orrArchMatrix E v) (orrArchMatrix B v),
        mul_assoc (orrArchMatrix E v) (orrArchMatrix B v * (X v).val)]
  refine ⟨E*B,hd.trans_ne hB,hd,orr_factor_mem X C _ _ q hq hp hx hc ?_ t _ ht ?_ ?_⟩
  · intro v
    rw [hmat]
    exact (h v).1
  · rw [hd]
    exact hb
  · intro v i j
    rw [hmat,mul_assoc A,mul_assoc ((n+1:ℕ):ℝ)]
    refine ((h v).2.2 i j).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans ha))
    exact (orr_lower_entry X C B hu v j j).trans (mul_le_mul_of_nonneg_left (hr j) (by positivity))


theorem orr_factor_restore (X C : G) (D : M) (hD : D.det ≠ 0)
    (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i)
    (γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K)) (d : GL (Fin (n+1)) K)
    (he : (orrNormalizedRows D hD)⁻¹ = SpecialLinearGroup.mapGL K γ * d) :
    X = blockMap K n (SpecialLinearGroup.mapGL K γ) *
      (blockMap K n d * (orrFactor X C D hD q hq * (fun v => orrDiagonal v q hq) * C)) := by
  rw [←mul_assoc,←map_mul,←he,map_inv,orrFactor,inv_mul_cancel_right,inv_mul_cancel_right,
    inv_mul_cancel_left]

theorem orr_sl_direct (K : Type) [Field K] [NumberField K] (n : ℕ) : OrrSL K n := by
  obtain ⟨A,ha,hA⟩ := orr_arch_round K
  obtain ⟨P,hp,hP⟩ := orr_height_product K n
  let S := Fintype.card (Equiv.Perm (Fin (n+1))) * P
  let R := P^(((n+1:ℕ):ℝ)⁻¹)
  have hs : 0 ≤ S := by unfold S; positivity
  obtain ⟨t,ht,hT⟩ := orr_inverse_bound K S hs
  obtain ⟨D,hD,hrep⟩ := orr_bounded_representatives (K:=K) (n:=n) S hs
  refine ⟨D,orrCompact K n (t * (A * ((n+1:ℕ) * R))),1,zero_lt_one,orr_compact _,hD,
    fun w hw v => ⟨(hw v (Set.mem_univ _)).1,(hw v (Set.mem_univ _)).2.1⟩,?_⟩
  intro X hx
  obtain ⟨B,hB,hg,hm⟩ := orr_height_rows X
  choose L C hL hu hc he using fun v => orr_gram_special v (orrArchMatrix B v * (X v).val)
  have htri (v : InfinitePlace K) :
      (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val).IsLowerTriangular := by
    rw [he v,mul_assoc,show (C v).val * ((C v)⁻¹).val = 1 from (C v).val_inv,mul_one]
    exact hL v
  have hprod := hP X C B hx hc hu hg htri
  have hb (v : InfinitePlace K) : ‖algebraMap K v.Completion (algebraMap (𝓞 K) K B.det)‖ ≤ S :=
    (orr_row_det_bound X B hx v).trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  obtain ⟨q,hq,hqprod,hqratio,hqbound⟩ := orr_normalize_heights _ (fun i =>
    orr_height_positive X (B i) fun he' => hB (det_eq_zero_of_row_eq_zero i (congrFun he'))) hm P hprod
  obtain ⟨B',hB',hd,hw⟩ := orr_reduce_factor X C B hB hx hc hu htri A ha hA q hq hqprod R hqbound
    t ht (hT B.det hb)
  obtain ⟨γ,d,hd',he'⟩ := hrep B' hB' (by rw [hd]; exact hb)
  exact ⟨γ,d,hd',_,hw,q,hq,hqprod,hqratio,C,fun v => ⟨hu v,hc v⟩,
    orr_factor_restore X C B' hB' q hq γ d he'⟩

end SelmerRank.HigherRecord
