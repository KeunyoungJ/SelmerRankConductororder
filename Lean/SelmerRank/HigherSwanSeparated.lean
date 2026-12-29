import SelmerRank.HigherSwanFarDepth

/-! Organizing the four flex abscissae with the separated root first. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v

omit [FiniteDimensional (LocalField v) L] in
theorem swan_four_reorder (i : Fin 4) : ∃ e : Fin 4 → Fin 4, Function.Injective e ∧ e 0 = i := by
  let e := Equiv.swap (0:Fin 4) i
  exact ⟨e,e.injective,Equiv.swap_apply_left _ _⟩

theorem swan_flex_separated (W : WeierstrassCurve L) (x : Fin 4 → B)
    (hi : Function.Injective (fun i => (x i).val))
    (hr : ∀ i, W.Ψ₃.eval (x i).val = 0) :
    ∃ (r : ℕ) (a : Fin 4) (b c : B), b.val = swanShiftT W (x a).val ∧
      c.val = swanShiftC W (x a).val ∧ b ∈ M^(3*r) ∧ b ∉ M^(3*r+1) ∧ c ∈ M^(2*r) ∧
      ∀ j, x a - x j ∈ M^r := by
  obtain ⟨r,a,h,ha⟩ := swan_far_choice v L W x hi hr
  obtain ⟨e,he,he'⟩ := swan_four_reorder a
  have hu : ![(x (e 0)).val,(x (e 1)).val,(x (e 2)).val,(x (e 3)).val] =
      fun i => (x (e i)).val := by
    funext i
    fin_cases i <;> rfl
  have hv : Function.Injective (fun i => (x (e i)).val) := hi.comp he
  have h' : ∀ j, j ≠ 0 → x (e 0) - x (e j) ∉ M^(r+1) := by
    intro j hj
    rw [he']
    exact ha _ (fun eq => hj (he (eq.trans he'.symm)))
  obtain ⟨b,c,hb,hc,ht,ht',hd⟩ := swan_flex_exact v L W (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3))
    (hu.symm ▸ hv) (hu.symm ▸ fun i => hr (e i)) r (h _ _) (h _ _) (h _ _)
    (h' 1 (by decide)) (h' 2 (by decide)) (h' 3 (by decide))
  rw [he'] at hb hc
  exact ⟨r,a,b,c,hb,hc,ht,ht',hd,h a⟩


omit [FiniteDimensional (LocalField v) L] in
theorem swan_flex_complete (W : WeierstrassCurve L) (x : Fin 4 → B)
    (hi : Function.Injective (fun i => (x i).val))
    (hr : ∀ i, W.Ψ₃.eval (x i).val = 0) (y : B) (hy : W.Ψ₃.eval y.val = 0) :
    ∃ i, y = x i := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have h₃ : (3:L) ≠ 0 := by norm_num
  rw [swan_quartic_factor W h₃ _ hi hr] at hy
  simp only [eval_mul,eval_C,eval_sub,eval_X,mul_eq_zero,sub_eq_zero,h₃,false_or] at hy
  rcases hy with ((h|h)|h)|h
  · exact ⟨0,Subtype.ext h⟩
  · exact ⟨1,Subtype.ext h⟩
  · exact ⟨2,Subtype.ext h⟩
  · exact ⟨3,Subtype.ext h⟩

end SelmerRank.HigherRecord
