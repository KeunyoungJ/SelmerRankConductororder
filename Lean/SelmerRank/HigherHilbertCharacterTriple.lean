import SelmerRank.HigherHilbertRayComparison

/-! The four determinant argument forces multiplication of local characters. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]
variable (S : Finset (FinitePrime K)) (m : S → ℕ)
    (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)
local notation "G" => Multiplicative (ZMod 2)
local notation "I" => SignedRay S (rayModulus S m)

variable {L₁ L₂ L₃ : Type} [Field L₁] [NumberField L₁] [Algebra K L₁] [IsGalois K L₁]
    [Field L₂] [NumberField L₂] [Algebra K L₂] [IsGalois K L₂]
    [Field L₃] [NumberField L₃] [Algebra K L₃] [IsGalois K L₃]
    {f₁ f₂ f₃ : FinitePrime K → Kˣ →* G} {b₁ b₂ b₃ : InfinitePlace K → Kˣ →* G}
    {g₁ g₂ g₃ : SignedRay S (rayModulus S m) →* G}
    (h₁ : RayComparison (E:=L₁) S m f₁ b₁ g₁)
    (h₂ : RayComparison (E:=L₂) S m f₂ b₂ g₂)
    (h₃ : RayComparison (E:=L₃) S m f₃ b₃ g₃)
    (ht : QuadraticEuler.SplitTriple L₁ L₂ L₃ S)

include hm h₁ h₂ h₃ ht in
theorem ray_comparison_product (hBW : BarroeroWidmerInput) (a : Kˣ) :
    ((∏ v ∈ S, f₁ v a) * (∏ w, b₁ w a)) *
    ((∏ v ∈ S, f₂ v a) * (∏ w, b₂ w a)) *
    ((∏ v ∈ S, f₃ v a) * (∏ w, b₃ w a)) = 1 := by
  obtain ⟨x,hx⟩ := ray_of_element S a
  let y : I := QuotientGroup.mk x
  have h := QuadraticEuler.signed_triple_relation S m L₁ L₂ L₃ hBW
    (fun v => by specialize hm v; omega) (by rw [Fintype.card_multiplicative,ZMod.card])
    (by decide) g₁ g₂ g₃ h₁.label h₂.label h₃.label ht y
  have he : ∀ z u : G, z * u = 1 → u = z := by decide
  have h₁' := he (g₁ y) _ (by rw [←mul_assoc]; exact h₁.principal a x hx)
  have h₂' := he (g₂ y) _ (by rw [←mul_assoc]; exact h₂.principal a x hx)
  have h₃' := he (g₃ y) _ (by rw [←mul_assoc]; exact h₃.principal a x hx)
  rw [h₁',h₂',h₃']
  exact h

include hm h₁ h₂ h₃ ht in
theorem ray_comparison_finite (hBW : BarroeroWidmerInput) (v : S) (a : Kˣ) :
    f₁ v.val a * f₂ v.val a * f₃ v.val a = 1 := by
  obtain ⟨y,hy,hp⟩ := ray_approx S m (fun u => by specialize hm u; omega)
    (fun u => if u.val = v.val then finiteUnitsMap u.val a else 1) (fun _ => false)
  have ha := fun w => (hp w).not.mpr (by simp)
  have he := ray_comparison_product S m hm h₁ h₂ h₃ ht hBW y
  rw [h₁.finite v a y hy ha,h₂.finite v a y hy ha,h₃.finite v a y hy ha] at he
  exact he

include hm h₁ h₂ h₃ ht in
theorem ray_comparison_arch (hBW : BarroeroWidmerInput) (w : InfinitePlace K) (a : Kˣ) :
    b₁ w a * b₂ w a * b₃ w a = 1 := by
  obtain ⟨y,hy,hp⟩ := ray_approx S m (fun u => by specialize hm u; omega)
    (fun _ => 1) (fun v => decide (v.val = w ∧ v.val.embedding_of_isReal v.property a.val < 0))
  have ha := fun v => (hp v).trans decide_eq_true_iff
  have hb : ∀ u : S, localValuation u.val ((finiteUnitsMap u.val y).val - 1) ≤ residueThreshold (m u) :=
    fun u => by simpa using hy u
  have he := ray_comparison_product S m hm h₁ h₂ h₃ ht hBW y
  rw [h₁.arch w a y hb ha,h₂.arch w a y hb ha,h₃.arch w a y hb ha] at he
  exact he

end SelmerRank.HigherRecord

