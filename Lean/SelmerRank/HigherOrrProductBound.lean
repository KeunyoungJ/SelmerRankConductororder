import SelmerRank.HigherOrrShort

/-! Apply Minkowski after rescaling each coordinate by its own
greedy minimum, and recover a uniform bound for their product. -/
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

def orrScaled (X C : G) (r : Fin (n+1) → ℝ) : T :=
  fun v => ((X v).val * ((C v)⁻¹).val * diagonal (fun i => quarticArchReal v (r i)⁻¹))ᵀ

omit [NumberField K] in
theorem orr_scaled_det (X C : G) (r : Fin (n+1) → ℝ)
    (hx : ∀ v, GeneralLinearGroup.det (X v) = 1) (hc : ∀ v, GeneralLinearGroup.det (C v) = 1)
    (v : InfinitePlace K) :
    (orrScaled X C r v).det = quarticArchReal v (∏ i, r i)⁻¹ := by
  have he : (X v).val.det = 1 := congrArg Units.val (hx v)
  have hf : ((C v)⁻¹).val.det = 1 := congrArg Units.val
    (show GeneralLinearGroup.det ((C v)⁻¹) = 1 by rw [map_inv,hc,inv_one])
  rw [orrScaled,det_transpose,det_mul,det_mul,he,hf,one_mul,one_mul,det_diagonal,
    ←map_prod,Finset.prod_inv_distrib]

theorem orr_scaled_action (X C : G) (r : Fin (n+1) → ℝ) (a : Fin (n+1) → 𝓞 K)
    (v : InfinitePlace K) (j : Fin (n+1)) :
    act (orrScaled X C r) (tupleEquiv (n+1) K (orrMixedRow a)) v j =
      (orrPlaceRow v (orrRow a) ᵥ* ((X v).val * ((C v)⁻¹).val)) j * quarticArchReal v (r j)⁻¹ := by
  have he : tupleEquiv (n+1) K (orrMixedRow a) v = orrPlaceRow v (orrRow a) :=
    funext fun i => QuarticPoint.archCompletionOfMixed_rational _ _
  rw [act,orrScaled,he,mulVec_transpose,←vecMul_vecMul,vecMul_diagonal]

theorem orr_scaled_modulus (X C : G) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (hx : ∀ v, GeneralLinearGroup.det (X v) = 1) (hc : ∀ v, GeneralLinearGroup.det (C v) = 1) :
    modulus (orrScaled X C r) = ((∏ j, r j) ^ finrank ℚ K)⁻¹ := by
  have hp : 0 < ∏ j, r j := Finset.prod_pos fun _ _ => hr _
  unfold modulus
  simp_rw [orr_scaled_det X C r hx hc,quarticArchReal_norm,abs_of_pos (inv_pos.mpr hp)]
  rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,inv_pow]


theorem orr_height_product (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X C : ArchBlock K n) (B : Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 K)),
      (∀ v, GeneralLinearGroup.det (X v) = 1) → (∀ v, GeneralLinearGroup.det (C v) = 1) →
      (∀ v, C v ∈ orrUnitaryGroup v (n+1)) → GreedyRows (orrHeight X) B →
      (∀ v, (orrArchMatrix B v * (X v).val * ((C v)⁻¹).val).IsLowerTriangular) →
      (∏ j, orrHeight X (B j)) ≤ A := by
  obtain ⟨c,hc,h⟩ := orr_arch_small (m:=n+1) K
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  refine ⟨(c⁻¹)^((d:ℝ)⁻¹),by positivity,fun X C B hx hC hu hB hL => ?_⟩
  let r := fun j => orrHeight X (B j)
  have hr (j : Fin (n+1)) : 0 < r j := by
    apply orr_height_positive X
    intro he
    have hf := hB.1.ne_zero j
    change orrRow (B j) ≠ 0 at hf
    rw [he,show orrRow (0 : Fin (n+1) → 𝓞 K) = 0 by funext i; simp [orrRow]] at hf
    exact hf rfl
  have hp : 0 < ∏ i, r i := Finset.prod_pos fun _ _ => hr _
  let U : RegularMatrix (n+1) K := ⟨orrScaled X C r,fun v => by
    rw [orr_scaled_det X C r hx hC]
    exact (map_ne_zero_iff _ (quarticArchReal_isometry v).injective).mpr (inv_ne_zero hp.ne')⟩
  have hm : c ≤ modulus (orrScaled X C r) := by
    apply h U
    intro a ha
    apply orr_short_zero X C B hB hL hu a
    intro v j
    have he := ha v j
    change ‖act (orrScaled X C r) _ v j‖ ≤ _ at he
    rw [orr_scaled_action,norm_mul,quarticArchReal_norm,abs_of_pos (inv_pos.mpr (hr j)),
      ←div_eq_mul_inv,div_le_iff₀ (hr j),mul_comm,one_div,←div_eq_mul_inv] at he
    exact he
  rw [orr_scaled_modulus X C r hr hx hC] at hm
  have hb : (∏ j, r j)^d ≤ c⁻¹ := by
    have hp' : 0 < (∏ j, r j)^d := pow_pos hp _
    have ht := (inv_le_inv₀ (inv_pos.mpr hp') hc).mpr hm
    rw [inv_inv] at ht
    exact ht
  have he := Real.rpow_le_rpow (by positivity) hb (inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Real.pow_rpow_inv_natCast hp.le hd.ne'] at he
  exact he

end SelmerRank.HigherRecord
