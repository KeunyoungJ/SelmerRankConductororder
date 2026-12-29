import SelmerRank.HigherPencilIncidence
import SelmerRank.HigherLowResolvent
import SelmerRank.QuarticSmoothChartRoots

/-! First incidence moment for the affine members of a pencil.
The point at infinity is counted separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

def pencilAt (x : Fin 20 → F) (a : F) :=
  (quadricCoordinates x).2 + a • (quadricCoordinates x).1

theorem pencil_at_symm (x : Fin 20 → F) (a : F) : (pencilAt x a).IsSymm := by
  have h₀ : (quadricCoordinates x).2.IsSymm := quadricTensor_symmetric x 1
  have h₁ : (quadricCoordinates x).1.IsSymm := quadricTensor_symmetric x 0
  rw [IsSymm,pencilAt,transpose_add,transpose_smul,h₀.eq,h₁.eq]

theorem pencil_at_inj (a : F) :
    Function.Injective (fun x : Fin 20 → F => (symmetric4Coeffs (pencilAt x a),
      symmetric4Coeffs (quadricCoordinates x).1)) := by
  intro x y h
  have h₁ := congrArg symmetric4 (congrArg Prod.fst h)
  have h₂ := congrArg symmetric4 (congrArg Prod.snd h)
  rw [symmetric4_of_symm _ (pencil_at_symm x a),symmetric4_of_symm _ (pencil_at_symm y a)] at h₁
  rw [symmetric4_of_symm _ (show (quadricCoordinates x).1.IsSymm from quadricTensor_symmetric x 0),
    symmetric4_of_symm _ (show (quadricCoordinates y).1.IsSymm from quadricTensor_symmetric y 0)] at h₂
  unfold pencilAt at h₁
  rw [h₂,add_left_inj] at h₁
  rw [←quadricTensorCoefficients_tensor x,←quadricTensorCoefficients_tensor y]
  apply congrArg
  funext i
  fin_cases i
  · exact h₂
  · exact h₁

variable [Fintype F]

def pencilAffine (x : Fin 20 → F) :=
  Finset.univ.filter fun a => (pencilAt x a).det = 0

theorem pencil_affine_count (a : F) :
    (Finset.univ.filter fun x => (pencilAt x a).det = 0).card ≤
      Fintype.card F ^ 6 * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1) *
        Fintype.card F ^ 10 := by
  let f (x : Fin 20 → F) := (symmetric4Coeffs (pencilAt x a),symmetric4Coeffs (quadricCoordinates x).1)
  let T := Finset.univ.filter fun y : Fin 10 → F => (symmetric4 y).det = 0
  rw [←Finset.card_image_of_injective _ (pencil_at_inj a)]
  have h : Finset.image f (Finset.univ.filter fun x => (pencilAt x a).det = 0) ⊆
      T ×ˢ (Finset.univ : Finset (Fin 10 → F)) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    rw [symmetric4_of_symm _ (pencil_at_symm x a)]
    exact (Finset.mem_filter.mp hx).2
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ symmetric_singular_card


theorem pencil_infinity_count :
    (Finset.univ.filter fun x : Fin 20 → F => (quadricCoordinates x).1.det = 0).card ≤
      Fintype.card F ^ 6 * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1) *
        Fintype.card F ^ 10 := by
  let f (x : Fin 20 → F) := (symmetric4Coeffs (quadricCoordinates x).1,symmetric4Coeffs (quadricCoordinates x).2)
  have hi : Function.Injective f := by
    intro x y h
    apply pencil_at_inj 0
    simp only [pencilAt,zero_smul,add_zero]
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  let T := Finset.univ.filter fun y : Fin 10 → F => (symmetric4 y).det = 0
  rw [←Finset.card_image_of_injective _ hi]
  have h : Finset.image f (Finset.univ.filter fun x => (quadricCoordinates x).1.det = 0) ⊆
      T ×ˢ (Finset.univ : Finset (Fin 10 → F)) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    rw [symmetric4_of_symm _ (show (quadricCoordinates x).1.IsSymm from quadricTensor_symmetric x 0)]
    exact (Finset.mem_filter.mp hx).2
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ symmetric_singular_card

theorem pencil_first_moment :
    (∑ x : Fin 20 → F, (pencilAffine x).card) ≤
      Fintype.card F * (Fintype.card F ^ 6 * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1) *
        Fintype.card F ^ 10) := by
  let P (x : Fin 20 → F) (a : F) := if (pencilAt x a).det = 0 then (1:ℕ) else 0
  have h (x) : (pencilAffine x).card = ∑ a, P x a := by simp [pencilAffine,P]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun a _ => ?_)).trans_eq (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul])
  simpa [P] using pencil_affine_count a

end SelmerRank.HigherRecord
