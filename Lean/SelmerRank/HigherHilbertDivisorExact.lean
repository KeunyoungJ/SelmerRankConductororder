import SelmerRank.HigherHilbertDivisorAction

/-! Exactness of the norm and difference on the divisor group. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open CubicDivisor
variable {L : Type} [Field L] [NumberField L] (R : Finset (FinitePrime L))
variable {A : R → Type} [∀ w, CommGroup (A w)] (o : ∀ w, A w →* Multiplicative ℤ)

local notation "B" => quadraticDivisor R o
variable (τ : FinitePrime L → FinitePrime L) (hτ : Function.Involutive τ) (hR : ∀ w : R, τ w.val = w.val)
    (s : ∀ w, A w →* A w) (hs : ∀ w, (o w).comp (s w) = o w)

local notation "t" => quadraticAction R o τ hτ hR s hs

omit [NumberField L] in
theorem quadratic_difference_exponents
    (hτ : Function.Involutive τ) (hR : ∀ w : R, τ w.val = w.val)
    (x : FinitePrime L → ℤ) (hx : ∀ᶠ w in cofinite, x w = 0)
    (hx' : ∀ w, x w + x (τ w) = 0) (b : R → ℤ) :
    ∃ f : FinitePrime L → ℤ, (∀ᶠ w in cofinite, f w = 0) ∧
      (∀ w : R, f w.val = b w) ∧ (∀ w, f (τ w) - f w = x w) := by
  let := linearOrderOfSTO (WellOrderingRel (α:=FinitePrime L))
  let f := fun w => if hw : w ∈ R then b ⟨w,hw⟩ else if w < τ w then -x w else 0
  refine ⟨f,?_,fun w => dite_eq_left w.property,fun w => ?_⟩
  · filter_upwards [hx, R.finite_toSet.eventually_cofinite_notMem] with w hw hw'
    simp [f,hw,show w ∉ R from hw']
  · by_cases hw : τ w = w
    · rw [hw,sub_self]
      have hh := hx' w
      rw [hw] at hh
      omega
    have h₁ : w ∉ R := fun h => hw (hR ⟨w,h⟩)
    have h₂ : τ w ∉ R := fun h => hw ((hτ w).symm.trans (hR ⟨τ w,h⟩) |>.symm)
    simp only [f,dite_eq_right h₁,dite_eq_right h₂,hτ w]
    rcases lt_or_gt_of_ne hw with h|h
    · rw [ite_eq_left h,ite_eq_right h.not_gt]
      linarith [hx' w]
    · rw [ite_eq_left h,ite_eq_right h.not_gt]
      omega

include hτ hR hs in
theorem quadratic_divisor_exact (ht : ∀ w, Function.Involutive (s w))
    (hl : ∀ w, (quadraticProduct (s w)).ker = (quadraticDifference (s w)).range) :
    (quadraticProduct t).ker = (quadraticDifference t).range := by
  apply le_antisymm
  · intro x hx
    have hn : x * t x = 1 := hx
    have hx' (w : FinitePrime L) :
        quadraticExponent R o x w + quadraticExponent R o x (τ w) = 0 := by
      rw [←quadratic_exponent_action R o τ hτ hR s hs,←quadratic_exponent_mul,hn]
      exact FractionalIdeal.count_one _ _
    have hp (w : R) : quadraticComponent R o w x ∈ (quadraticDifference (s w)).range := by
      rw [←hl w]
      apply MonoidHom.mem_ker.mpr
      change quadraticComponent R o w x * s w (quadraticComponent R o w x) = 1
      rw [←quadratic_component_action R o τ hτ hR s hs,←map_mul,hn,map_one]
    choose a ha using fun w : R => show ∃ z, quadraticDifference (s w) z =
      quadraticComponent R o w x from hp w
    obtain ⟨f,hf,hfa,hdiff⟩ := quadratic_difference_exponents R τ hτ hR
      (quadraticExponent R o x) (quadratic_exponent_cofinite R o x) hx' (fun w => (o w (a w)).toAdd)
    let y := quadraticAssemble R o f hf a hfa
    refine ⟨y,quadratic_divisor_ext R o ?_ ?_⟩
    · intro w
      change quadraticExponent R o (t y / y) w = _
      rw [quadratic_exponent_div,quadratic_exponent_action]
      unfold y
      rw [quadratic_exponent_assemble,quadratic_exponent_assemble]
      exact hdiff w
    · intro w
      change quadraticComponent R o w (t y / y) = _
      rw [map_div,quadratic_component_action]
      exact ha w
  · rintro _ ⟨x,rfl⟩
    change t x / x * t (t x / x) = 1
    rw [map_div,quadratic_action_twice R o τ hτ hR s hs ht,div_mul_div_cancel,div_self']

include hτ hR hs in
theorem quadratic_divisor_norm_fixed (ht : ∀ w, Function.Involutive (s w)) :
    (quadraticProduct t).range ≤ (quadraticDifference t).ker := by
  rintro _ ⟨x,rfl⟩
  change t (x*t x)/(x*t x) = 1
  rw [map_mul,quadratic_action_twice R o τ hτ hR s hs ht,mul_comm,div_self']

end SelmerRank.HigherRecord

