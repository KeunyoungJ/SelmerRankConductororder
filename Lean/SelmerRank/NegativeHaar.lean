import SelmerRank.NegativeSieve

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def negativeHaar (hC : LocalConductorInput K) (S J : Finset (FinitePrime K)) : ℝ :=
  if Disjoint S J then (-1:ℝ)^J.card*∏ v ∈ J, sieveNegativeMass hC v else 0

theorem negativeHaar_prod (hC : LocalConductorInput K) (S J : Finset (FinitePrime K)) :
    negativeHaar hC S J = ∏ v ∈ J, if v ∈ S then 0 else -sieveNegativeMass hC v := by
  by_cases hJ : Disjoint S J
  · rw [negativeHaar,ite_eq_left hJ]
    have he : ∀ v ∈ J, (if v ∈ S then 0 else -sieveNegativeMass hC v) = -sieveNegativeMass hC v :=
      fun v hv => ite_eq_right (fun hs => Finset.disjoint_left.mp hJ hs hv)
    rw [Finset.prod_congr rfl he,Finset.prod_neg]
  · rw [negativeHaar,ite_eq_right hJ]
    symm
    obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp hJ
    exact Finset.prod_eq_zero hv' (ite_eq_left hv)

theorem negativeHaar_hasSum (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    (S : Finset (FinitePrime K)) :
    HasSum (negativeHaar hC S) (∏' v : FinitePrime K, if v ∈ S then 1 else localDensity hC v 0) := by
  let f : FinitePrime K → ℝ := fun v => if v ∈ S then 0 else -sieveNegativeMass hC v
  have hf : Summable fun v => ‖f v‖ := by
    have h := weighted_negative_summable hC hSt (by norm_num : (0:ℝ)≤0) (by norm_num)
    simp only [Real.rpow_zero,one_mul] at h
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
    intro v
    by_cases hv : v ∈ S <;> simp [f,hv,Real.norm_eq_abs,abs_of_nonneg (sieveNegativeMass_nonneg hC hSt v),sieveNegativeMass_nonneg hC hSt]
  have h := (summable_finsetProd_of_summable_norm hf).hasSum
  change HasSum (fun J : Finset (FinitePrime K) => ∏ v ∈ J, f v) _ at h
  rw [← tprod_one_add (summable_finsetProd_of_summable_norm hf)] at h
  have he : (fun v : FinitePrime K => 1+f v) = fun v => if v ∈ S then 1 else localDensity hC v 0 := by
    funext v
    by_cases hv : v ∈ S <;> simp [f,hv,sieveNegativeMass]
  rw [he] at h
  exact h.congr_fun (fun J => negativeHaar_prod hC S J)

theorem negativeCutoff_tendsto : Tendsto (negativeCutoff K) atTop atTop := by
  apply tendsto_atTop.mpr
  intro T
  filter_upwards [eventually_ge_atTop (∑ J ∈ T, primeSetNorm J)] with Y hY J hJ
  exact (mem_negativeCutoff Y J).mpr ((Finset.single_le_sum (fun J _ => (primeSetNorm_pos J).le) hJ).trans hY)

theorem negativeHaar_limit (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    (S : Finset (FinitePrime K)) :
    Tendsto (fun Y : ℝ => ∑ J ∈ negativeCutoff K Y, negativeHaar hC S J) atTop
      (𝓝 (∏' v : FinitePrime K, if v ∈ S then 1 else localDensity hC v 0)) := by
  have h := negativeHaar_hasSum hC hSt S
  change Tendsto (fun T : Finset (Finset (FinitePrime K)) => ∑ J ∈ T, negativeHaar hC S J) atTop _ at h
  exact h.comp negativeCutoff_tendsto

end SelmerRank
