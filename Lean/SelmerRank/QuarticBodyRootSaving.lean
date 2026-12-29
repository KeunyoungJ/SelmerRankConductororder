import SelmerRank.QuarticBodyPoints
import SelmerRank.QuarticWeightedRootException

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]

def quarticBodyRootMass (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) : ℝ :=
  ∑ x ∈ (quarticBodyPoints a Z hZ q g).filter (fun x=>x.val.projectiveRoots.Nonempty),
    quarticBodyArchWeight a Z hZ g x.val * quarticFullVectorWeight a (quarticBodyVector q x)

theorem quarticBodyPoint_mem_coefficientBox (q : QuarticAdelicClass K) (x : QuarticBodyPoint q)
    (B : ℝ) (hx : ∀ i,‖quarticMixedCoeffs x.val i‖≤B) : x.val∈quarticCoefficientBox q B :=
  ⟨(quarticNormalizedVector_integral_iff q _).1 (quarticNormalizedTwistedEquiv q x).property,hx⟩

theorem quarticBodyRootMass_saving (hCohen : CohenQuarticSpecializationInput)
    (q : QuarticAdelicClass K) (R ρ : ℝ) (hR : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a : IntegralContent K) (Z : ℝ) (hZ : 1≤Z) (g : QuarticArchGroup K),
      (∀ x ∈ quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
        ∀ i,‖quarticMixedCoeffs x.val i‖≤R*Z^(quarticBoxExponent K ρ)) →
      quarticBodyRootMass a Z (zero_lt_one.trans_le hZ) q g≤C*Z^(5/6-1/48:ℝ) := by
  obtain ⟨C,hC,h⟩ := quarticRootExceptionBox_shell hCohen q R ρ hR hρ hsmall
  refine ⟨C,hC,?_⟩
  intro a Z hZ g hbox
  let U := quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g
  let S := U.filter (fun x=>x.val.projectiveRoots.Nonempty)
  let T := quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))
  obtain ⟨hT,hb⟩ := h Z hZ
  let : Finite T := hT.to_subtype
  let enc (x : S) : T := ⟨x.val.val,
    quarticBodyPoint_mem_coefficientBox q x.val _ (hbox x.val (Finset.mem_filter.mp x.property).1),
    (Finset.mem_filter.mp x.property).2⟩
  have hi : Function.Injective enc := fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun y : T=>y.val) h))
  have hcard : (S.card:ℝ)≤Nat.card T := by
    have he := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at he
    exact_mod_cast he
  calc
    _ ≤ ∑ _∈S,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      have hreg := quarticBodyPoints_regular a Z (zero_lt_one.trans_le hZ) q g x hx'
      have h₀ := quarticBodyArchWeight_mem a Z (zero_lt_one.trans_le hZ) g x.val
      have h₁ := quarticBodyVector_weight_mem q x a hreg
      exact (mul_le_mul h₀.2 h₁.2 h₁.1 zero_le_one).trans_eq (one_mul 1)
    _ = (S.card:ℝ) := by simp
    _ ≤ _ := hcard.trans hb

end SelmerRank.QuarticPoint
