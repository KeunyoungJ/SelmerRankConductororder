import SelmerRank.SieveHaarCutoff
import Mathlib.Analysis.Normed.Ring.InfiniteProd

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def signedHaarLocal (hC : LocalConductorInput K) (s : ℝ) (v : FinitePrime K) (j : ℕ) : ℝ :=
  if j = 0 then -sieveNegativeMass hC v else weightedLocalDensity hC s v j

theorem abs_signedHaarLocal_le (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (v : FinitePrime K) (j : ℕ) :
    |signedHaarLocal hC s v j| ≤ weightedSignedLocal hC s v j := by
  cases j with
  | zero =>
    rw [signedHaarLocal,ite_eq_left rfl,abs_neg,abs_of_nonneg (sieveNegativeMass_nonneg hC hS v),weightedSignedLocal_zero]
    exact le_mul_of_one_le_left (sieveNegativeMass_nonneg hC hS v) (Real.one_le_rpow (primeNorm_one_le v) hs)
  | succ j => rw [signedHaarLocal,ite_eq_right (Nat.succ_ne_zero j),abs_of_nonneg (weightedLocalDensity_nonneg hC s v _),weightedSignedLocal_succ]

theorem signedHaarLocal_summable_abs (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (v : FinitePrime K) :
    Summable (fun j => |signedHaarLocal hC s v j|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_signedHaarLocal_le hC hS hs v)
    (weightedSignedLocal_summable hC hs' v)

theorem signedHaarLocal_sum (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (v : FinitePrime K) :
    (∑' j, signedHaarLocal hC s v j) = weightedLocalFactor hC s v-1 := by
  have h := ((signedHaarLocal_summable_abs hC hS hs hs' v).of_abs).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at h
  rw [← h,weightedLocalFactor_split hC hs']
  have he : (∑' j, signedHaarLocal hC s v (j+1)) = weightedLocalTail hC s v := by
    apply tsum_congr
    intro j
    simp [signedHaarLocal]
  rw [he,signedHaarLocal,ite_eq_left rfl,sieveNegativeMass]
  ring

theorem hasSum_pi_product_signed_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun j => |f i j|)) :
    HasSum (fun a : Fin n → ℕ => ∏ i, f i (a i)) (∏ i, ∑' j, f i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    have hg := ih g (fun i => hf i.succ)
    have hga : Summable (fun a : Fin n → ℕ => |∏ i, g i (a i)|) := by
      simp_rw [Finset.abs_prod]
      exact (hasSum_pi_product (fun i j => |g i j|) (fun i => hf i.succ) (fun _ _ => abs_nonneg _)).summable
    have hmul := (hf 0).of_abs.hasSum.mul hg (Summable.of_abs (by
      simp_rw [abs_mul]
      exact (hf 0).mul_of_nonneg hga (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)))
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
    refine hmul.congr_fun ?_
    intro a
    simp [Fin.prod_univ_succ,g,Fin.consEquiv]

theorem hasSum_pi_product_signed {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable (fun j => |f i j|)) :
    HasSum (fun a : ι → ℕ => ∏ i, f i (a i)) (∏ i, ∑' j, f i j) := by
  let e := (Fintype.equivFin ι).symm
  let g := fun i : Fin (Fintype.card ι) => f (e i)
  have h := hasSum_pi_product_signed_fin g (fun i => hf (e i))
  rw [← Fintype.prod_equiv e (fun i => ∑' j, g i j) (fun i => ∑' j, f i j) (fun _ => rfl)]
  apply (Equiv.piCongrLeft (fun _ : ι => ℕ) e).hasSum_iff.mp
  refine h.congr_fun ?_
  intro a
  symm
  apply Fintype.prod_equiv e
  intro i
  simp [g,Equiv.piCongrLeft]

def signedHaarCoefficient (hC : LocalConductorInput K) (s : ℝ) (a : LocalExponentList K) : ℝ :=
  ∏ v : a.1, signedHaarLocal hC s v (a.2 v)

theorem signedHaarCoefficient_abs_le (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (a : LocalExponentList K) :
    |signedHaarCoefficient hC s a| ≤ signedSieveWeight hC s a := by
  unfold signedHaarCoefficient signedSieveWeight
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun v _ => abs_signedHaarLocal_le hC hS hs v.val _)

theorem signedHaarCoefficient_abs_summable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun a => |signedHaarCoefficient hC s a|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (signedHaarCoefficient_abs_le hC hS hs)
    (signedSieveWeight_summable hC hS hs hs')

theorem signedHaarCoefficient_euler (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    (∑' a : LocalExponentList K, signedHaarCoefficient hC s a) =
      ∏' v : FinitePrime K, weightedLocalFactor hC s v := by
  have hsum := (signedHaarCoefficient_abs_summable hC hS hs hs').of_abs
  have hf (S : Finset (FinitePrime K)) : HasSum (fun a : S → ℕ => signedHaarCoefficient hC s ⟨S,a⟩)
      (∏ v ∈ S, (weightedLocalFactor hC s v-1)) := by
    have hh := hasSum_pi_product_signed (fun v : S => signedHaarLocal hC s v)
      (fun v => signedHaarLocal_summable_abs hC hS hs hs' v)
    simp_rw [signedHaarLocal_sum hC hS hs hs'] at hh
    change HasSum _ (∏ v ∈ S.attach, (weightedLocalFactor hC s v-1)) at hh
    rw [Finset.prod_attach S (fun v => weightedLocalFactor hC s v-1)] at hh
    exact hh
  rw [hsum.tsum_sigma' (fun S => (hf S).summable)]
  simp_rw [(hf _).tsum_eq]
  symm
  have hnorm : Summable (fun v : FinitePrime K => ‖weightedLocalFactor hC s v-1‖) := by
    simp only [Real.norm_eq_abs]
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (weightedSignedTail_summable hC hS hs hs')
    intro v
    rw [← signedHaarLocal_sum hC hS hs hs']
    have h := norm_tsum_le_tsum_norm (show Summable (fun j => ‖signedHaarLocal hC s v j‖) by
      simpa only [Real.norm_eq_abs] using signedHaarLocal_summable_abs hC hS hs hs' v)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (Summable.tsum_le_tsum (abs_signedHaarLocal_le hC hS hs v)
      (signedHaarLocal_summable_abs hC hS hs hs' v) (weightedSignedLocal_summable hC hs' v))
  have he := tprod_one_add (summable_finsetProd_of_summable_norm hnorm)
  simpa only [add_sub_cancel] using he

end SelmerRank
