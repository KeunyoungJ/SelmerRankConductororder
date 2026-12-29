import SelmerRank.HigherOrrRound

/-! A simultaneous lower triangular row operation, changing only
entries on or below the designated subdiagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 K)
local notation "T" => HigherWeilLattice.Matrices (n+1) K

def orrGap (d : ℕ) (a : Fin (n+1) → Fin (n+1) → 𝓞 K) : M :=
  1 + Matrix.of fun i j => if i.val = j.val + d then a i j else 0

omit [NumberField K] in
theorem orr_gap_det (d : ℕ) (hd : 0 < d) (a : Fin (n+1) → Fin (n+1) → 𝓞 K) :
    (orrGap d a).det = 1 := by
  rw [det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [orrGap,hd.ne']
  · intro i j h
    change i < j at h
    simp [orrGap,one_apply_ne h.ne,show i.val ≠ j.val+d by omega]

def orrArchMatrix (B : M) : T :=
  fun v => B.map ((algebraMap K v.Completion).comp (algebraMap (𝓞 K) K))

omit [NumberField K] in
theorem orr_arch_matrix_mul (B C : M) (v : InfinitePlace K) :
    orrArchMatrix (B*C) v = orrArchMatrix B v * orrArchMatrix C v :=
  map_mul ((algebraMap K v.Completion).comp (algebraMap (𝓞 K) K)).mapMatrix _ _

omit [NumberField K] in
theorem orr_gap_apply (d : ℕ) (a : Fin (n+1) → Fin (n+1) → 𝓞 K)
    (L : T) (v : InfinitePlace K) (hL : (L v).IsLowerTriangular)
    (i j : Fin (n+1)) (h : i.val ≤ j.val + d) :
    (orrArchMatrix (orrGap d a) v * L v) i j = L v i j +
      if i.val = j.val + d then algebraMap K v.Completion (a i j : K) * L v j j else 0 := by
  let e := (algebraMap K v.Completion).comp (algebraMap (𝓞 K) K)
  change ((1 + Matrix.of fun i j => if i.val = j.val + d then a i j else 0).map e * L v) i j = _
  let D : M := Matrix.of fun i j => if i.val = j.val + d then a i j else 0
  have hd : (1 + D).map e = 1 + D.map e := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.add_apply,map_add]
    rw [show e ((1 : M) i j) = (1 : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion) i j by
      simp [Matrix.one_apply]]
  rw [hd,add_mul,one_mul,Matrix.add_apply,mul_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · by_cases he : i.val = j.val + d
    · simp [e,D,he]
    · rw [Matrix.map_apply,show D i j = 0 by simp [D,he],map_zero,zero_mul,ite_eq_right he]
  · intro k _ hk
    by_cases he : i.val = k.val+d
    · have hk' : k < j := by omega
      rw [show L v k j = 0 from hL hk',mul_zero]
    · simp [D,he]
  · simp


omit [NumberField K] in
theorem orr_gap_round (d : ℕ) (hd : 0 < d) (L : T) (hL : ∀ v, (L v).IsLowerTriangular)
    (h₀ : ∀ v j, L v j j ≠ 0) (A : ℝ)
    (hA : ∀ z : ∀ v : InfinitePlace K, v.Completion, ∃ a : 𝓞 K,
      ∀ v, ‖z v + algebraMap K v.Completion (a:K)‖ ≤ A)
    (h : ∀ v i j, i.val < j.val+d → ‖L v i j‖ ≤ A*‖L v j j‖) :
    ∃ E : M, E.det = 1 ∧ ∀ v,
      (orrArchMatrix E v * L v).IsLowerTriangular ∧
      (∀ j, (orrArchMatrix E v * L v) j j = L v j j) ∧
      ∀ i j, i.val < j.val+(d+1) → ‖(orrArchMatrix E v * L v) i j‖ ≤ A * ‖L v j j‖ := by
  choose a ha using fun i j => hA (fun v => L v i j / L v j j)
  refine ⟨orrGap d a,orr_gap_det d hd a,fun v => ⟨?_,?_,?_⟩⟩
  · intro i j hij
    change i < j at hij
    rw [orr_gap_apply d a L v (hL v) i j (by omega),show L v i j = 0 from hL v hij,
      ite_eq_right (by omega),add_zero]
  · intro j
    rw [orr_gap_apply d a L v (hL v) j j (by omega),ite_eq_right (by omega),add_zero]
  · intro i j hij
    rw [orr_gap_apply d a L v (hL v) i j (by omega)]
    split
    · have he := mul_le_mul_of_nonneg_right (ha i j v) (norm_nonneg (L v j j))
      rw [←norm_mul,add_mul,div_mul_cancel₀ _ (h₀ v j)] at he
      exact he
    · rw [add_zero]
      exact h v i j (by omega)


omit [NumberField K] in
theorem orr_lower_reduction (L : T) (hL : ∀ v, (L v).IsLowerTriangular)
    (h₀ : ∀ v j, L v j j ≠ 0) (A : ℝ) (ha : 1 ≤ A)
    (hA : ∀ z : ∀ v : InfinitePlace K, v.Completion, ∃ a : 𝓞 K,
      ∀ v, ‖z v + algebraMap K v.Completion (a:K)‖ ≤ A) :
    ∃ E : M, E.det = 1 ∧ ∀ v, (orrArchMatrix E v * L v).IsLowerTriangular ∧
      (∀ j, (orrArchMatrix E v * L v) j j = L v j j) ∧
      ∀ i j, ‖(orrArchMatrix E v * L v) i j‖ ≤ A * ‖L v j j‖ := by
  have h (d : ℕ) : ∃ E : M, E.det = 1 ∧ ∀ v, (orrArchMatrix E v * L v).IsLowerTriangular ∧
      (∀ j, (orrArchMatrix E v * L v) j j = L v j j) ∧
      ∀ i j, i.val < j.val+(d+1) → ‖(orrArchMatrix E v * L v) i j‖ ≤ A * ‖L v j j‖ := by
    induction d with
    | zero =>
      refine ⟨1,det_one,fun v => ?_⟩
      rw [show orrArchMatrix (1:M) v = 1 from map_one
        ((algebraMap K v.Completion).comp (algebraMap (𝓞 K) K)).mapMatrix,one_mul]
      refine ⟨hL v,fun _ => rfl,fun i j hij => ?_⟩
      by_cases he : i = j
      · rw [he]
        exact le_mul_of_one_le_left (norm_nonneg _) ha
      · rw [show L v i j = 0 from hL v (show i < j by omega),norm_zero]
        exact mul_nonneg (zero_le_one.trans ha) (norm_nonneg _)
    | succ d ih =>
      obtain ⟨E,hE,h⟩ := ih
      let U : T := fun v => orrArchMatrix E v * L v
      have hU (v : InfinitePlace K) (j : Fin (n+1)) : U v j j ≠ 0 :=
        ((h v).2.1 j).trans_ne (h₀ v j)
      have hb (v : InfinitePlace K) (i j : Fin (n+1)) (hi : i.val < j.val + (d+1)) :
          ‖U v i j‖ ≤ A * ‖U v j j‖ := by
        rw [show U v j j = L v j j from (h v).2.1 j]
        exact (h v).2.2 i j hi
      obtain ⟨D,hD,h'⟩ := orr_gap_round (d+1) (by omega) U (fun v => (h v).1) hU A hA hb
      refine ⟨D * E,by rw [det_mul,hD,hE,mul_one],fun v => ?_⟩
      rw [orr_arch_matrix_mul,mul_assoc]
      refine ⟨(h' v).1,fun j => ((h' v).2.1 j).trans ((h v).2.1 j),fun i j hij => ?_⟩
      rw [←(h v).2.1 j]
      exact (h' v).2.2 i j hij
  obtain ⟨E,hE,h⟩ := h n
  exact ⟨E,hE,fun v => ⟨(h v).1,(h v).2.1,fun i j => (h v).2.2 i j (by omega)⟩⟩

end SelmerRank.HigherRecord
