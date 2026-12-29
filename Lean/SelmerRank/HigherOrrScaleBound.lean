import SelmerRank.HigherOrrProductBound

/-! Bounds for the determinant and the positive diagonal coordinates
of the reduced row matrix. -/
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

theorem orr_det_bound {F : Type} [NormedField F] (X : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (r : Fin (n+1) → ℝ) (h : ∀ i j, ‖X i j‖ ≤ r i) :
    ‖X.det‖ ≤ Fintype.card (Equiv.Perm (Fin (n+1))) * (∏ i, r i) := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin (n+1)), ∏ i, r i := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul,norm_prod]
      have hs : ‖(↑(Equiv.Perm.sign σ) : F)‖ = 1 := by
        rcases Int.units_eq_one_or σ.sign with hσ|hσ <;> simp [hσ]
      rw [hs,one_mul]
      rw [← Equiv.prod_comp σ r]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact h (σ i) i
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [NumberField K] in
theorem orr_arch_det (X : G) (B : M) (hX : ∀ v, GeneralLinearGroup.det (X v) = 1)
    (v : InfinitePlace K) :
    (orrArchMatrix B v * (X v).val).det =
      algebraMap K v.Completion (algebraMap (𝓞 K) K B.det) := by
  rw [det_mul,show (X v).val.det = 1 from congrArg Units.val (hX v),mul_one]
  exact (RingHom.map_det ((algebraMap K v.Completion).comp (algebraMap (𝓞 K) K)) B).symm

theorem orr_row_det_bound (X : G) (B : M) (hX : ∀ v, GeneralLinearGroup.det (X v) = 1)
    (v : InfinitePlace K) :
    ‖algebraMap K v.Completion (algebraMap (𝓞 K) K B.det)‖ ≤
      Fintype.card (Equiv.Perm (Fin (n+1))) * (∏ i, orrHeight X (B i)) := by
  rw [←orr_arch_det X B hX v]
  refine orr_det_bound _ (fun i => orrHeight X (B i)) (fun i j => ?_)
  exact (orr_row_norm (fun w => (X w).val) (fun w => (GeneralLinearGroup.det (X w)).ne_zero) (B i) _).mp le_rfl v j

theorem orr_normalize_heights (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (hm : Monotone r) (A : ℝ) (h : ∏ i, r i ≤ A) :
    ∃ q : Fin (n+1) → ℝ, (∀ i, 0 < q i) ∧ (∏ i, q i = 1) ∧
      (∀ i : Fin n, 1 ≤ q i.succ / q i.castSucc) ∧ ∀ i, r i ≤ A^(((n+1:ℕ):ℝ)⁻¹) * q i := by
  let P := ∏ i, r i
  let t := P^(((n+1:ℕ):ℝ)⁻¹)
  have hp : 0 < P := Finset.prod_pos fun i _ => hr i
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^(n+1) = P := Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _)
  refine ⟨fun i => r i / t,fun i => div_pos (hr i) ht,?_,fun i => ?_,fun i => ?_⟩
  · rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ht']
    exact div_self hp.ne'
  · rw [one_le_div (div_pos (hr _) ht)]
    exact div_le_div_of_nonneg_right (hm (Fin.castSucc_le_succ i)) ht.le
  · rw [mul_div_assoc',le_div_iff₀ ht,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le h (by positivity)) (hr i).le

end SelmerRank.HigherRecord
