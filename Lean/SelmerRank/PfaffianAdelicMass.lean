import SelmerRank.WeilPairStabilizer
import SelmerRank.PfaffianAdelicAction
import SelmerRank.PfaffianWeilCalibration

/-! Arithmetic mass in the actual level-five group.
A right inverse to the invariant Jacobian gives an explicit bound on
the rational stabilizer through the augmented tangent determinant. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4700
set_option Elab.async false
noncomputable section
open NumberField Matrix MulAction
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.PfaffianAdelicAction
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilBeta WeilPairAdmissible
open PfaffianWeilCalibration PfaffianWeilTangent
attribute [local instance] action adelicAction

section Field
variable {F : Type} [Field F] [CharZero F]

theorem nonzero (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → F) (ha : pfaffianDiscriminant a ≠ 0) : a ≠ 0 := by
  intro hz
  subst a
  let u := Units.mk0 (2:F) (by norm_num)
  let g := PfaffianWeilGroup.diag u
  have hg : g.val.det = 2 := congrArg Units.val (diag_det u)
  have h := hInv F (0 : Fin 50 → F) g.val 1 g.det_ne_zero (by simp)
  rw [←pfaffianActionMatrix_field,mulVec_zero,hg,det_one,one_pow,mul_one] at h
  have hh : (2:F)^12 = 1 := mul_right_cancel₀ ha (h.symm.trans (one_mul _).symm)
  norm_num at hh

omit [CharZero F] in
theorem tangent_minor (a : Fin 50 → F) (U : Matrix (Fin 50) (Fin 2) F)
    (hU : (pfaffianAugment (pfaffianTangentMatrix a) U).det ≠ 0) :
    ∃ J : Fin 48 → Fin 50, ((pfaffianTangentMatrix a).submatrix J id).det ≠ 0 := by
  by_contra h
  have he : (1:F) * (pfaffianAugment (pfaffianTangentMatrix a) U).det =
      0 * ((0 : Matrix (Fin 2) (Fin 50) F) * U).det := by
    apply HigherWeilWedge.columns pfaffianAugmentIndex (pfaffianTangentMatrix a) 0 U 1 0
    intro i j
    rw [one_mul,zero_mul]
    change (pfaffianAugment (pfaffianTangentMatrix a) (pfaffianBasisColumns i j)).det = 0
    by_cases hij : i = j
    · subst j
      apply Matrix.det_zero_of_column_eq (show (Sum.inr 0 : Fin 48 ⊕ Fin 2) ≠ Sum.inr 1 by decide)
      intro l
      simp [pfaffianAugment,pfaffianBasisColumns]
    by_contra hn
    obtain ⟨J,hc,_⟩ := pfaffian_complement_projection i j hij
    exact h ⟨J,pfaffianAugment_projection _ i j hij J hc hn⟩
  rw [one_mul,zero_mul] at he
  exact hU he

theorem stabilizer_bound (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (a : Fin 50 → F) (ha : pfaffianDiscriminant a ≠ 0)
    (U : Matrix (Fin 50) (Fin 2) F) (hU : jac hD N₀ a * U = 1) :
    Finite (stabilizer (GroupFive F) a) ∧
      Nat.card (stabilizer (GroupFive F) a) ≤ 25 * 751 ^ 50 := by
  have hdet : (pfaffianAugment (pfaffianTangentMatrix a) U).det ≠ 0 := by
    rw [augment_det,jac_of_rightInverse hD N₀ hInv a U hU]
    exact mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr sectionJacobian_ne)
  obtain ⟨J,hJ⟩ := tangent_minor a U hdet
  exact WeilPairStabilizer.five_bound a (nonzero hInv a ha) J hJ

end Field

variable {K : Type} [Field K] [NumberField K]

def localWeight (a : Fin 50 → K) : ℝ :=
  ∏ᶠ w : FinitePrime K, (1:ℝ) / Nat.card (Local w (model a w))

def orbitMass (a : Fin 50 → K) : ℝ :=
  localWeight a * ∑ᶠ q : Orbits a,
    (1:ℝ) / Nat.card (stabilizer (betaSubgroup (phi K) (quotientU K) (beta q.1)) q.2.out.val)

theorem weight_eq (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0) :
    localWeight a = (1:ℝ) / Nat.card (Admissible a) := by
  rw [localWeight,(admissible_card hInv a ha).2.1,Nat.cast_finprod']
  simp only [one_div,finprod_inv_distrib]

theorem orbitMass_eq (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0)
    (hlocal : ∀ w : FinitePrime K, ∃ g : GroupFive (LocalField w), localVectorIntegral w (g • model a w))
    [Finite (stabilizer (GroupFive K) a)] :
    Finite (Orbits a) ∧ orbitMass a = (1:ℝ) / Nat.card (stabilizer (GroupFive K) a) := by
  obtain ⟨hf,hm⟩ := normalized_mass hInv a ha hlocal
  refine ⟨hf,?_⟩
  let : Fintype (Orbits a) := Fintype.ofFinite _
  rw [orbitMass,weight_eq hInv a ha,(admissible_card hInv a ha).2.1,finsum_eq_sum_of_fintype]
  exact hm

theorem orbitMass_of_rightInverse (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0)
    (hlocal : ∀ w : FinitePrime K, ∃ g : GroupFive (LocalField w), localVectorIntegral w (g • model a w))
    (U : Matrix (Fin 50) (Fin 2) K) (hU : jac hD N₀ a * U = 1) :
    Finite (Orbits a) ∧ orbitMass a = (1:ℝ) / Nat.card (stabilizer (GroupFive K) a) := by
  let := (stabilizer_bound hInv hD N₀ a ha U hU).1
  exact orbitMass_eq hInv a ha hlocal

end SelmerRank.PfaffianAdelicAction
