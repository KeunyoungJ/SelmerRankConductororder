import SelmerRank.HigherHilbertCoordinates

/-! Integral representatives of global squareclasses. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField InfinitePlace IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem integral_square_representative (q : SquareClasses K) :
    ∃ d : Kˣ, squareClass d = q ∧ ∀ v : FinitePrime K, localValuation v (finiteUnitsMap v d).val ≤ 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (squares K) q
  obtain ⟨r,s,hs,he⟩ := IsFractionRing.div_surjective (A:=𝓞 K) a.val
  have hs' : (s:K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hs (RingOfIntegers.coe_injective h)
  let u := Units.mk0 (s:K) hs'
  refine ⟨a*u^2,?_,fun v => ?_⟩
  · change squareClass (a*u^2) = squareClass a
    rw [map_mul,(square_class_one (u^2)).mpr ⟨u,rfl⟩]
    exact mul_one (squareClass a)
  · change localValuation v (algebraMap K (LocalField v) (a.val*(s:K)^2)) ≤ 1
    rw [←he,show (s:K)^2 = algebraMap (𝓞 K) K s ^ 2 from rfl,div_mul_eq_mul_div,pow_two,
      ←mul_assoc,mul_div_cancel_right₀ _ hs',←map_mul,localValuation_algebraMap,valuation_of_algebraMap]
    exact v.intValuation_le_one _

omit [NumberField K] in
theorem square_class_nonsquare (d : Kˣ) (h : squareClass d ≠ 1) :
    ∀ x : K, x^2 ≠ d.val := by
  intro x hx
  have hn : x ≠ 0 := fun he => d.ne_zero (by rw [←hx,he]; simp)
  exact h ((square_class_one _).mpr ⟨Units.mk0 x hn,Units.ext hx⟩)

theorem hilbert_squareclass_equal (d e : Kˣ) (h : squareClass d = squareClass e) (a : Kˣ) :
    (∀ v, finiteHilbertBit v d a = finiteHilbertBit v e a) ∧
    ∀ w, archHilbertBit w d a = archHilbertBit w e a := by
  obtain ⟨z,hz⟩ := (square_class_one (d/e)).mp (by rw [map_div,h,div_self'])
  have he : d = e*z^2 := by rw [hz,mul_comm,div_mul_cancel]
  constructor
  · intro v
    rw [he,finiteHilbertBit,map_mul,map_pow,normBit_square_mul]
    rfl
  · intro w
    rw [he,archHilbertBit,map_mul,map_pow,normBit_square_mul]
    rfl

end SelmerRank.HigherRecord

