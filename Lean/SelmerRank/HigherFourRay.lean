import SelmerRank.HigherFourSeries
import SelmerRank.HigherRayModulus

/-! A relation between three quadratic characters on a common signed ray group. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField nonZeroDivisors
namespace SelmerRank.HigherRecord.QuadraticEuler
open CubicIdealSeries CubicDivisor

variable {K : Type} [Field K] [NumberField K] {G : Type} [CommGroup G] [Fintype G]
variable (R : Finset (FinitePrime K)) (m : R → ℕ)

omit [Fintype G] in
theorem signed_ray_label (hBW : BarroeroWidmerInput) (hm : ∀ v, 0 < m v)
    (g : SignedRay R (rayModulus R m) →* G) (hg : Function.Surjective g) :
    Label R (g ∘ signedLabel R (rayModulus R m)) := by
  refine ⟨?_,?_,signed_asymptotic R _ hBW (ray_modulus_coprime R m hm) g hg⟩
  · rw [Function.comp_apply,signed_label_one,map_one]
  · intro v hv I hI
    have hp : Away R (prime v) := by
      simpa using (away_prime_mul hv 1).mpr (away_one R)
    simp only [Function.comp_apply]
    rw [signed_label_mul R _ _ _ hp hI,map_mul]

theorem binary_surjective {H : Type} [Monoid H] (hG : Fintype.card G = 2)
    (g : H →* G) {a : H} (ha : g a ≠ 1) : Function.Surjective g := by
  intro b
  by_cases hb : b = 1
  · exact ⟨1,(map_one g).trans hb.symm⟩
  by_cases he : g a = b
  · exact ⟨a,he⟩
  have hcard : ({1,g a,b} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
  simp [Ne.symm ha,Ne.symm hb,he,hG] at hcard


variable (L₁ L₂ L₃ : Type) [Field L₁] [NumberField L₁] [Algebra K L₁] [IsGalois K L₁]
  [Field L₂] [NumberField L₂] [Algebra K L₂] [IsGalois K L₂]
  [Field L₃] [NumberField L₃] [Algebra K L₃] [IsGalois K L₃]

theorem signed_triple_relation (hBW : BarroeroWidmerInput) (hm : ∀ v, 0 < m v)
    (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (g₁ g₂ g₃ : SignedRay R (rayModulus R m) →* G)
    (h₁ : QuadraticLabel R L₁ (g₁ ∘ signedLabel R (rayModulus R m)))
    (h₂' : QuadraticLabel R L₂ (g₂ ∘ signedLabel R (rayModulus R m)))
    (h₃ : QuadraticLabel R L₃ (g₃ ∘ signedLabel R (rayModulus R m)))
    (ht : SplitTriple L₁ L₂ L₃ R) :
    ∀ a, g₁ a * g₂ a * g₃ a = 1 := by
  intro a
  by_contra ha
  have h₄ := signed_ray_label R m hBW hm (g₁*g₂*g₃) (binary_surjective hG (g₁*g₂*g₃) (a:=a) ha)
  exact four_label_contradiction L₁ L₂ L₃ R hG h₂ h₁ h₂' h₃ h₄ ht

end SelmerRank.HigherRecord.QuadraticEuler
