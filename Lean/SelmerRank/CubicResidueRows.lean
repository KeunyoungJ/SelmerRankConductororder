import SelmerRank.CubicResidueLift

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem cubic_det_two_small_rows {R : Type} [CommRing R] (I : Ideal R)
    (M : Matrix (Fin 6) (Fin 6) R) (h3 : ∀ j, M 3 j ∈ I) (h4 : ∀ j, M 4 j ∈ I) :
    M.det ∈ I^2 := by
  rw [← Matrix.det_transpose,Matrix.det_apply',pow_two]
  apply Ideal.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (3:Fin 6)),
    ← Finset.mul_prod_erase _ _ (show (4:Fin 6) ∈ Finset.univ.erase 3 by decide),←mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (h3 _) (h4 _))

theorem cubic_det_proportional_rows (M : Matrix (Fin 6) (Fin 6) A) (c : k)
    (h3 : ∀ j, φ (M 3 j) = c * φ (M 0 j)) (h4 : ∀ j, φ (M 4 j) = c * φ (M 1 j)) :
    M.det ∈ localResidueIdeal v 2 := by
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R:=A) c
  let M' := M.updateRow 3 (M 3 + (-b) • M 0)
  let N := M'.updateRow 4 (M' 4 + (-b) • M' 1)
  have he : N.det = M.det := by
    rw [Matrix.det_updateRow_add_smul_self M' (by decide : (4:Fin 6) ≠ 1),
        Matrix.det_updateRow_add_smul_self M (by decide : (3:Fin 6) ≠ 0)]
  rw [←he]
  apply localResidueIdeal_sq_le v 1
  apply cubic_det_two_small_rows
  · intro j
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [N,M',Matrix.updateRow_apply,hb,h3]
  · intro j
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [N,M',Matrix.updateRow_apply,hb,h4]

theorem cubic_derivatives_scale (a : Fin 10 → F) (c : F) :
    ternaryCubicDerivatives (fun i => c * a i) = c • ternaryCubicDerivatives a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ternaryCubicDerivatives] <;> ring

theorem cubic_disc_hessian_proportional (a : Fin 10 → A) (c : k)
    (h : ternaryCubicHessianCoeffs (φ ∘ a) = fun i => c * φ (a i)) :
    ternaryCubicDiscriminant a ∈ localResidueIdeal v 2 := by
  have hm : ternaryCubicDerivatives (ternaryCubicHessianCoeffs (φ ∘ a)) =
      c • ternaryCubicDerivatives (φ ∘ a) := by
    rw [h]
    exact cubic_derivatives_scale _ _
  have hh : ∀ i j, φ (ternaryCubicDerivatives (ternaryCubicHessianCoeffs a) i j) =
      c * φ (ternaryCubicDerivatives a i j) := by
    rw [Function.comp_def,ternaryCubicHessianCoeffs_map,ternaryCubicDerivatives_map,
      ternaryCubicDerivatives_map] at hm
    exact fun i j => congrFun (congrFun hm i) j
  exact cubic_det_proportional_rows v (ternaryCubicDiscriminantMatrix a) c (hh 0) (hh 1)

end SelmerRank
