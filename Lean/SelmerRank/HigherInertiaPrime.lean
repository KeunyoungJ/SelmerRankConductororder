import SelmerRank.HigherInertiaGlobal
import SelmerRank.HigherInertiaApprox
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! Contraction of the residue prime along an embedding of the
algebraic closure of a number field into a nonarchimedean field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] {E : Type} [NormedField E] [IsUltrametricDist E]
    [Algebra K E] (i : AlgebraicClosure K →ₐ[K] E)
local notation "A" => (Valuation.valuationSubring (NormedField.valuation (K:=E)))
local notation "S" => 𝓞 (AlgebraicClosure K)

def inertiaIntegerMap : S →+* A :=
  (i.toRingHom.comp (algebraMap S (AlgebraicClosure K))).codRestrict (ValuationSubring.toSubring A) (fun a => by
    apply (Valuation.valuationSubring.integers NormedField.valuation).isIntegral_iff_v_le_one.mp
    exact (a.2.map (i.restrictScalars ℤ)).tower_top)

def inertiaPrime : Ideal S := RingHom.ker ((IsLocalRing.residue A).comp (inertiaIntegerMap i))

theorem inertia_prime_isPrime : (inertiaPrime i).IsPrime := RingHom.ker_isPrime _

theorem inertia_prime_mem (a : S) : a ∈ inertiaPrime i ↔ ‖i a‖ < 1 := by
  rw [inertiaPrime,RingHom.mem_ker,RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  rfl

theorem inertia_prime_under (L : IntermediateField K (AlgebraicClosure K)) (a : 𝓞 L) :
    a ∈ (inertiaPrime i).under (𝓞 L) ↔ ‖i (a:L)‖ < 1 :=
  inertia_prime_mem i (algebraMap (𝓞 L) S a)

variable [NumberField K]

theorem inertia_prime_base (v : FinitePrime K)
    (h : ∀ x : K, ‖i (algebraMap K (AlgebraicClosure K) x)‖ = ‖algebraMap K (LocalField v) x‖) :
    (inertiaPrime i).under (𝓞 K) = v.asIdeal := by
  ext x
  rw [Ideal.mem_under,inertia_prime_mem]
  change ‖i (algebraMap K (AlgebraicClosure K) (x:K))‖ < 1 ↔ _
  rw [h,Valued.toNormedField.norm_lt_one_iff]
  change localValuation v (algebraMap K (LocalField v) (x:K)) < 1 ↔ _
  rw [localValuation_algebraMap]
  exact v.valuation_lt_one_iff_mem x

theorem inertia_prime_above (v : FinitePrime K)
    (h : ∀ x : K, ‖i (algebraMap K (AlgebraicClosure K) x)‖ = ‖algebraMap K (LocalField v) x‖)
    (L : IntermediateField K (AlgebraicClosure K)) :
    ((inertiaPrime i).under (𝓞 L)).LiesOver v.asIdeal := by
  constructor
  rw [←inertia_prime_base i v h]
  exact (Ideal.under_under _).symm

end SelmerRank.HigherRecord
