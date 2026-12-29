import SelmerRank.WeilPairStabilizer
import SelmerRank.QuadricAdelicAction

/-! Mass of one nonsingular rational level-four orbit, under local
integral arrival. Stabilizer finiteness follows from the pencil. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4700
set_option Elab.async false
noncomputable section
open NumberField Matrix MulAction
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.QuadricAdelicAction
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilBeta WeilPairAdmissible
attribute [local instance] action adelicAction

theorem nonzero {F : Type} [Field F] [CharZero F] (a : Fin 20 → F)
    (ha : quadricDiscriminant a ≠ 0) : a ≠ 0 := by
  intro hz
  subst a
  have h := quadricVectorTransform_relative_discriminant (0 : Fin 20 → F) 1 0 (by simp)
  rw [←quadricActionMatrix_field,mulVec_zero,Matrix.det_zero,mul_zero,zero_pow (by decide),zero_mul] at h
  exact ha h

theorem stabilizer_bound {F : Type} [Field F] [CharZero F] (a : Fin 20 → F)
    (ha : quadricDiscriminant a ≠ 0) :
    Finite (stabilizer (GroupFour F) a) ∧ Nat.card (stabilizer (GroupFour F) a) ≤ 64 :=
  WeilPairStabilizer.four_bound a (nonzero a ha) ha

variable {K : Type} [Field K] [NumberField K]

def localWeight (a : Fin 20 → K) : ℝ :=
  ∏ᶠ w : FinitePrime K, (1:ℝ) / Nat.card (Local w (model a w))

def orbitMass (a : Fin 20 → K) : ℝ :=
  localWeight a * ∑ᶠ q : Orbits a,
    (1:ℝ) / Nat.card (stabilizer (betaSubgroup (phi K) (quotientU K) (beta q.1)) q.2.out.val)

theorem weight_eq (a : Fin 20 → K) (ha : quadricDiscriminant a ≠ 0) :
    localWeight a = (1:ℝ) / Nat.card (Admissible a) := by
  rw [localWeight,(admissible_card a ha).2.1,Nat.cast_finprod']
  simp only [one_div,finprod_inv_distrib]

theorem orbitMass_eq (a : Fin 20 → K) (ha : quadricDiscriminant a ≠ 0)
    (hlocal : ∀ w : FinitePrime K, ∃ g : GroupFour (LocalField w), localVectorIntegral w (g • model a w)) :
    Finite (Orbits a) ∧ orbitMass a = (1:ℝ) / Nat.card (stabilizer (GroupFour K) a) := by
  let : Finite (stabilizer (GroupFour K) a) := (stabilizer_bound a ha).1
  obtain ⟨hf,hm⟩ := normalized_mass a ha hlocal
  refine ⟨hf,?_⟩
  let : Fintype (Orbits a) := Fintype.ofFinite _
  rw [orbitMass,weight_eq a ha,(admissible_card a ha).2.1,finsum_eq_sum_of_fintype]
  exact hm

end SelmerRank.QuadricAdelicAction
