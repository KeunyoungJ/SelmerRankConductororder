import SelmerRank.HigherSwanTangentDepth

/-! The cross ratio prevents two disjoint pairs from both having strictly larger depth than the minimum. -/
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

theorem swan_cross_depth (x y a b : B) (r : ℕ)
    (hx : x-y ∈ M^r) (hx' : x-y ∉ M^(r+1))
    (ha : x-a ∈ M^(r+1)) (hb : y-b ∈ M^(r+1))
    (h : ((x-y)*(a-b))^2 - (x-y)*(a-b)*((x-b)*(a-y)) + ((x-b)*(a-y))^2 = 0) :
    False := by
  have he : (a-b)-(x-y) ∈ M^(r+1) := by
    rw [show a-b-(x-y) = (y-b)-(x-a) by ring]
    exact Ideal.sub_mem _ hb ha
  have h₁ : a-b ∈ M^r := by
    rw [←sub_add_cancel (a-b) (x-y)]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) he) hx
  have h₂ : a-b ∉ M^(r+1) := fun e => hx' (by
    rw [show x-y = a-b-(a-b-(x-y)) by ring]
    exact Ideal.sub_mem _ e he)
  let u := (x-y)*(a-b)
  let w := (x-b)*(a-y)
  have hu : u ∈ M^(r+r) := by rw [pow_add]; exact Ideal.mul_mem_mul hx h₁
  have hu' : u ∉ M^(r+r+1) := swan_depth_product v L _ _ _ _ hx hx' h₁ h₂
  have hw : u-w ∈ M^(r+r+1) := by
    rw [show u-w = (x-a)*(y-b) by unfold u w; ring]
    exact Ideal.pow_le_pow_right (by omega : r+r+1 ≤ (r+1)+(r+1))
      (by rw [pow_add]; exact Ideal.mul_mem_mul ha hb)
  have hw' : w ∈ M^(r+r) := by
    rw [show w = u-(u-w) by ring]
    exact Ideal.sub_mem _ hu (Ideal.pow_le_pow_right (Nat.le_succ _) hw)
  have e : u*u = w*(u-w) := by
    unfold u w
    linear_combination h
  apply swan_depth_product v L _ _ _ _ hu hu' hu hu'
  rw [e,add_assoc,pow_add]
  exact Ideal.mul_mem_mul hw' hw


omit [FiniteDimensional (LocalField v) L] in
theorem swan_cross_roots (W : WeierstrassCurve L) (x y a b : B)
    (h : Function.Injective ![x.val,a.val,y.val,b.val])
    (hr : ∀ t : Fin 4, W.Ψ₃.eval (![x.val,a.val,y.val,b.val] t) = 0) :
    ((x-y)*(a-b))^2 - (x-y)*(a-b)*((x-b)*(a-y)) + ((x-b)*(a-y))^2 = 0 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have h₃ : (3:L) ≠ 0 := by norm_num
  have he := swan_quartic_factor W h₃ _ h hr
  obtain ⟨h₁,h₂,h₃',h₄⟩ := swan_quartic_vieta W h₃ x.val a.val y.val b.val he
  apply Subtype.ext
  exact swan_quartic_cross W x.val a.val y.val b.val h₁ h₂ h₃' h₄

theorem swan_far_root (W : WeierstrassCurve L) (x : Fin 4 → B)
    (hi : Function.Injective (fun i => (x i).val))
    (hr : ∀ i, W.Ψ₃.eval (x i).val = 0) (r : ℕ)
    (h : ∀ i j, x i - x j ∈ M^r) (i j : Fin 4) (hij : x i - x j ∉ M^(r+1)) :
    ∃ a, ∀ b, b ≠ a → x a - x b ∉ M^(r+1) := by
  by_contra he
  push Not at he
  obtain ⟨a,ha,ha'⟩ := he i
  obtain ⟨b,hb,hb'⟩ := he j
  have hji : j ≠ i := fun e => hij (by rw [e,sub_self]; exact zero_mem _)
  have hai : a ≠ j := fun e => hij (e ▸ ha')
  have hbi : b ≠ i := fun e => hij (by rw [←neg_sub]; exact (M^(r+1)).neg_mem (e ▸ hb'))
  have hab : a ≠ b := by
    intro e
    apply hij
    rw [←sub_add_sub_cancel (x i) (x a) (x j),e,←neg_sub (x j)]
    exact Ideal.add_mem _ (e ▸ ha') ((M^(r+1)).neg_mem hb')
  apply swan_cross_depth v L (x i) (x j) (x a) (x b) r (h _ _) hij ha' hb'
  have hx : Function.Injective x := fun _ _ e => hi (congrArg Subtype.val e)
  apply swan_cross_roots v L W
  · intro c d e
    fin_cases c <;> fin_cases d <;> simp at e ⊢ <;>
      first | exact (ha (hx e.symm)).elim | exact (ha (hx e)).elim
            | exact (hji (hx e.symm)).elim | exact (hji (hx e)).elim
            | exact (hbi (hx e.symm)).elim | exact (hbi (hx e)).elim
            | exact (hai (hx e.symm)).elim | exact (hai (hx e)).elim
            | exact (hab (hx e.symm)).elim | exact (hab (hx e)).elim
            | exact (hb (hx e.symm)).elim | exact (hb (hx e)).elim
  · intro c
    fin_cases c <;> exact hr _


theorem swan_far_choice (W : WeierstrassCurve L) (x : Fin 4 → B)
    (hi : Function.Injective (fun i => (x i).val))
    (hr : ∀ i, W.Ψ₃.eval (x i).val = 0) :
    ∃ (r : ℕ) (a : Fin 4), (∀ i j, x i - x j ∈ M^r) ∧
      ∀ b, b ≠ a → x a - x b ∉ M^(r+1) := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  have h₀ : x 0 - x 1 ≠ 0 := fun e => (by decide : (0:Fin 4) ≠ 1)
    (hi (congrArg Subtype.val (sub_eq_zero.mp e)))
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  obtain ⟨d,_,hd⟩ := lower_exact_depth π hπ (hM.symm.trans hJ) _ h₀
  rw [←hM] at hd
  have he : ∃ r, ∃ i j, x i - x j ∉ M^(r+1) := ⟨d,0,1,hd⟩
  let r := Nat.find he
  obtain ⟨i,j,hij⟩ := Nat.find_spec he
  have h (a b : Fin 4) : x a - x b ∈ M^r := by
    by_cases h₁ : r = 0
    · rw [h₁,pow_zero]; simp
    by_contra hh
    apply Nat.find_min he (show r-1 < Nat.find he by omega)
    exact ⟨a,b,by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₁)]; exact hh⟩
  obtain ⟨a,ha⟩ := swan_far_root v L W x hi hr r h i j hij
  exact ⟨r,a,h,ha⟩

end SelmerRank.HigherRecord
