import SelmerRank.CubicIdealSeries
import SelmerRank.CubicRayGeometry

/-! Passing the common main term and the power saving from ray classes
to classes of a quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank.CubicRayBridge
open CubicIdealSeries CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]
variable {H G : Type} [CommGroup H] [CommGroup G]

section Fibers
variable [Fintype H]

def fiber (g : H →* G) (i : G) : Finset H := Finset.univ.filter fun j => g j = i

@[simp] theorem mem_fiber (g : H →* G) (i : G) (j : H) : j ∈ fiber g i ↔ g j = i := by
  simp [fiber]

theorem fiber_card (g : H →* G) (hg : Function.Surjective g) (i : G) :
    (fiber g i).card = (fiber g 1).card := by
  obtain ⟨k,rfl⟩ := hg i
  apply Finset.card_bij' (fun j _ => k⁻¹*j) (fun j _ => k*j)
  · intro j hj
    simp [(mem_fiber _ _ _).mp hj]
  · intro j hj
    simp [(mem_fiber _ _ _).mp hj]
  · intro j _
    exact mul_inv_cancel_left k j
  · intro j _
    exact inv_mul_cancel_left k j

theorem classCount_sum (R : Finset (FinitePrime K)) (f : IntegralContent K → H)
    (g : H →* G) (i : G) (X : ℝ) :
    classCount R (g ∘ f) i X = ∑ j ∈ fiber g i, classCount R f j X := by
  let A := {I : IntegralContent K | Away R I ∧ (I.val.absNorm : ℝ) ≤ X}
  let p := fun I : A => f I.val
  have hfin (j) : {I | p I = j}.Finite := by
    apply Set.Finite.of_finite_image (f:=fun I : A => I.val.val) _
      (Subtype.val_injective.comp Subtype.val_injective).injOn
    apply (Ideal.finite_setOfPred_absNorm_le ⌈X⌉₊).subset
    rintro _ ⟨I,_,rfl⟩
    exact_mod_cast I.property.2.trans (Nat.le_ceil X)
  have he (j) : Nat.card {I // p I = j} = classCount R f j X := by
    apply Nat.card_congr
    exact {
      toFun := fun I => ⟨I.val.val,I.val.property.1,I.property,I.val.property.2⟩
      invFun := fun I => ⟨⟨I.val,I.property.1,I.property.2.2⟩,I.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_congr rfl (fun j _ => he j),
    ← Finset.card_preimage_eq_sum_card_image_eq (f:=p) (fun j _ => hfin j)]
  apply Nat.card_congr
  exact {
    toFun := fun I => ⟨⟨I.val,I.property.1,I.property.2.2⟩,(mem_fiber g i _).mpr I.property.2.1⟩
    invFun := fun I => ⟨I.val.val,I.val.property.1,(mem_fiber g i _).mp I.property,I.val.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end Fibers

theorem classCount_asymptotic [Finite H] (hBW : BarroeroWidmerInput)
    (R : Finset (FinitePrime K)) (B : IntegralContent K) (T : Finset (𝓞 K ⧸ B.val))
    (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, Ideal.Quotient.mk B.val a ∈ T →
      Ideal.Quotient.mk B.val (u.val*a) ∈ T)
    (f : IntegralContent K → H) (g : H →* G) (hg : Function.Surjective g)
    (hj : ∀ j : H, ∃ J : IntegralContent K, IsCoprime J.val B.val ∧
      ∀ I, (Away R I ∧ f I = j) ↔ HasGenerator B T J I) :
    ∃ b a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R (g ∘ f) i X : ℝ) - b*X| ≤ C*X^a := by
  let := Fintype.ofFinite H
  choose J hJ he using hj
  have heq (j : H) (X : ℝ) : classCount R f j X = idealCount B T (J j) X := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun I => by rw [←he j I,and_assoc]
  obtain ⟨b,hb⟩ := idealCount_asymptotic hBW B T hT
  choose C hC hbound using fun j => hb (J j) (hJ j)
  let a := 1-(Module.finrank ℚ K:ℝ)⁻¹
  have ha : a < 1 := sub_lt_self _ (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  refine ⟨(fiber g 1).card*b,a,∑ j, C j,ha,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro X hX i
  rw [classCount_sum, Nat.cast_sum,←fiber_card g hg i, mul_assoc,
    ←nsmul_eq_mul,←Finset.sum_const,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum : (∑ j ∈ fiber g i, C j) ≤ ∑ j, C j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hC j)
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (zero_le_one.trans hX) a))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [heq]
  exact hbound j X hX

end SelmerRank.CubicRayBridge
