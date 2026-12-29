import SelmerRank.CubicDenominators
import SelmerRank.WeilPairAdmissible

/-! Clearing a fixed rational matrix on already cleared points. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open NumberField Filter Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

def IntegralPoint (x : Fin d → K) : Prop :=
  ∀ i, x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K)

theorem integral_criterion (x : Fin d → K) : IntegralPoint x ↔ integral (model x) := by
  constructor
  · intro h v i
    obtain ⟨y,_,hy⟩ := (FractionalIdeal.mem_coeIdeal _).mp (h i)
    exact (integral_iff_finitePrimes_unitBall _).mp ⟨y,hy⟩ v
  · intro h i
    obtain ⟨y,hy⟩ := (integral_iff_finitePrimes_unitBall _).mpr (fun v => h v i)
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y,by simp,hy⟩

theorem clear_linear [NeZero d] (A : Matrix (Fin d) (Fin d) K) :
    ∃ b : K, b ≠ 0 ∧ ∀ x : Fin d → K, IntegralPoint x → IntegralPoint (b • (A *ᵥ x)) := by
  let M := fun (v : FinitePrime K) (ij : Fin d × Fin d) => algebraMap K (LocalField v) (A ij.1 ij.2)
  have hM : ∀ᶠ v in cofinite, ∀ i, localValuation v (M v i) ≤ 1 := by
    apply eventually_all.mpr
    intro ij
    filter_upwards [model_eventually (fun i : Fin d => A i ij.2)] with v hv
    exact hv ij.1
  obtain ⟨b,hb,h⟩ := CubicSiegel.finitePlace_common_denominator M hM
  refine ⟨b,fun he => hb (RingOfIntegers.coe_injective he),fun x hx => (integral_criterion _).mpr ?_⟩
  intro v i
  change localValuation v (algebraMap K (LocalField v) ((b:K) * (A *ᵥ x) i)) ≤ 1
  rw [mulVec,dotProduct,map_mul,map_sum,Finset.mul_sum]
  apply (localValuation v).map_sum_le
  intro j _
  rw [map_mul (algebraMap K _) (A i j),←mul_assoc,map_mul]
  exact (mul_le_of_le_one_right zero_le ((integral_criterion x).mp hx v j)).trans (h v (i,j))

end SelmerRank.HigherSiegel
