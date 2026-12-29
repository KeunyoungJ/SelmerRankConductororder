import SelmerRank.PfaffianAdelicMass

/-! Finiteness of the rational stabilizer descends from equivalence
with the explicit level-five section over any extension field.
Geometric equivalence is a hypothesis, independent of local arrival. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4700
set_option Elab.async false
noncomputable section
open NumberField Matrix MulAction
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.PfaffianAdelicAction
open PfaffianWeilGroup PfaffianWeilDiscrete WeilPairAdmissible
attribute [local instance] action adelicAction
variable {K F : Type} [Field K] [Field F]

theorem lift_injective (f : K →+* F) : Function.Injective (liftGroup f) := by
  intro g h he
  apply inv_mul_eq_one.mp
  apply coeff_separate
  funext i
  apply f.injective
  rw [←coeff_map,←coeff_map,map_mul,map_inv,he,inv_mul_cancel,map_one]

variable [CharZero F]

theorem stabilizer_section (A B : F) :
    Finite (stabilizer (GroupFive F) (SectionKernel.pfaffianSection A B)) ∧
    Nat.card (stabilizer (GroupFive F) (SectionKernel.pfaffianSection A B)) ≤ 25 * 751 ^ 50 := by
  obtain ⟨J,hJ⟩ := tangent_minor _ _ (pfaffianAugment_section_det_ne A B (by norm_num))
  apply WeilPairStabilizer.five_bound _ _ J hJ
  intro h
  have ht : pfaffianTangentMatrix (SectionKernel.pfaffianSection A B) = 0 := by
    rw [h]
    ext i j
    rw [←PfaffianWeilTangent.vec_chart]
    change matrixSpanTangent (pfaffianCoordinateMatrices (0:Fin 50 → F)) _ _ _ _ _ = 0
    have he : pfaffianCoordinateMatrices (0 : Fin 50 → F) = 0 := by
      rw [pfaffianCoordinateMatrices_sum]
      simp
    rw [he]
    simp [matrixSpanTangent]
  rw [ht] at hJ
  change (0 : Matrix (Fin 48) (Fin 48) F).det ≠ 0 at hJ
  exact hJ Matrix.det_zero

theorem stabilizer_descent [CharZero K] (f : K →+* F) (a : Fin 50 → K)
    (g : GroupFive F) (b : Fin 50 → F) (he : g • (f ∘ a) = b)
    [Finite (stabilizer (GroupFive F) b)] :
    Finite (stabilizer (GroupFive K) a) ∧
      Nat.card (stabilizer (GroupFive K) a) ≤ Nat.card (stabilizer (GroupFive F) b) := by
  let j : stabilizer (GroupFive K) a → stabilizer (GroupFive F) b := fun h =>
    ⟨g * liftGroup f h.val * g⁻¹,by
      change (g * liftGroup f h.val * g⁻¹) • b = b
      rw [←he,mul_smul,mul_smul,inv_smul_smul,←smul_map,h.property]⟩
  have hj : Function.Injective j := by
    intro x y h
    have h' : g * liftGroup f x.val * g⁻¹ = g * liftGroup f y.val * g⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (lift_injective f (mul_left_cancel (mul_right_cancel h')))
  exact ⟨Finite.of_injective j hj,Nat.card_le_card_of_injective j hj⟩

theorem stabilizer_of_section [CharZero K] (f : K →+* F) (a : Fin 50 → K)
    (g : GroupFive F) (A B : F) (he : g • (f ∘ a) = SectionKernel.pfaffianSection A B) :
    Finite (stabilizer (GroupFive K) a) ∧
      Nat.card (stabilizer (GroupFive K) a) ≤ 25 * 751 ^ 50 := by
  let := (stabilizer_section A B).1
  have h := stabilizer_descent f a g _ he
  exact ⟨h.1,h.2.trans (stabilizer_section A B).2⟩

theorem orbitMass_of_section [NumberField K] (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50 → K) (ha : pfaffianDiscriminant a ≠ 0)
    (hlocal : ∀ w : FinitePrime K, ∃ g : GroupFive (LocalField w), localVectorIntegral w (g • model a w))
    (f : K →+* F) (g : GroupFive F) (A B : F)
    (he : g • (f ∘ a) = SectionKernel.pfaffianSection A B) :
    Finite (Orbits a) ∧ orbitMass a = (1:ℝ) / Nat.card (stabilizer (GroupFive K) a) := by
  let := (stabilizer_of_section f a g A B he).1
  exact orbitMass_eq hInv a ha hlocal

end SelmerRank.PfaffianAdelicAction
