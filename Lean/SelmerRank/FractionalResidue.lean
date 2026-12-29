import SelmerRank.SievePrecision
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem fractionalIdeal_mem_iff_orders (I : NFFractionalIdeal K) (hI : I ≠ 0)
    (x : K) :
    x ∈ I ↔ x = 0 ∨ ∀ v : FinitePrime K, FractionalIdeal.count K v I ≤ coeffOrder v x := by
  by_cases hx : x = 0
  · rw [hx]; simp only [true_or,iff_true]; exact FractionalIdeal.zero_mem _
  · rw [← FractionalIdeal.spanSingleton_le_iff_mem,
      fractionalIdeal_le_iff_counts (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) hI]
    simp_rw [coeffOrder,dite_eq_right hx,ordPrime_eq_count]
    simp [hx]

theorem fractionalIdeal_local_generator (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K) :
    ∃ x : K, x ∈ I ∧ x ≠ 0 ∧ coeffOrder v x = FractionalIdeal.count K v I := by
  by_contra! hn
  let P : NFFractionalIdeal K := v.asIdeal
  have hP : P ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
  have hle : I ≤ I*P := by
    intro x hx
    rw [fractionalIdeal_mem_iff_orders _ (mul_ne_zero hI hP)]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      intro w
      rw [FractionalIdeal.count_mul _ _ hI hP]
      have h := ((fractionalIdeal_mem_iff_orders I hI x).mp hx).resolve_left hx0 w
      by_cases hw : w = v
      · subst w
        rw [FractionalIdeal.count_self]
        have hh := hn x hx hx0
        omega
      · rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hw),add_zero]
        exact h
  have hh := (fractionalIdeal_le_iff_counts hI (mul_ne_zero hI hP)).mp hle v
  rw [FractionalIdeal.count_mul _ _ hI hP,FractionalIdeal.count_self] at hh
  omega

def fractionalLocalMap (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K)
    (x : (I : Submodule (𝓞 K) K)) : LocalIntegers v :=
  ⟨algebraMap K (LocalField v) ((globalUniformizer v)^(-FractionalIdeal.count K v I) : Kˣ) *
    algebraMap K (LocalField v) x.val,by
    change localValuation v (_*_) ≤ 1
    rw [map_mul,localValuation_uniformizer]
    by_cases hx : x.val = 0
    · simp [hx]
    · rw [localValuation_algebraMap_exp v hx,← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_le_exp]
      have h := ((fractionalIdeal_mem_iff_orders I hI x.val).mp x.property).resolve_left hx v
      omega⟩

theorem fractionalLocalMap_add (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K)
    (x y : (I : Submodule (𝓞 K) K)) :
    fractionalLocalMap I hI v (x+y) = fractionalLocalMap I hI v x + fractionalLocalMap I hI v y := by
  apply Subtype.ext
  change _ * algebraMap K (LocalField v) (x.val+y.val) = _ * _ + _ * _
  rw [map_add,mul_add]

theorem fractionalLocalMap_smul (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K)
    (b : 𝓞 K) (x : (I : Submodule (𝓞 K) K)) :
    fractionalLocalMap I hI v (b • x) = algebraMap (𝓞 K) (LocalIntegers v) b * fractionalLocalMap I hI v x := by
  apply Subtype.ext
  change _ * algebraMap K (LocalField v) (algebraMap (𝓞 K) K b*x.val) =
    algebraMap (𝓞 K) (LocalField v) b * (_ * _)
  rw [map_mul,IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v)]
  ring

def fractionalLocalResidue (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K) (n : ℕ)
    (x : (I : Submodule (𝓞 K) K)) : LocalIntegers v ⧸ localResidueIdeal v n :=
  Ideal.Quotient.mk _ (fractionalLocalMap I hI v x)

theorem fractionalLocalMap_generator_unit (I : NFFractionalIdeal K) (hI : I ≠ 0)
    (v : FinitePrime K) :
    ∃ x : (I : Submodule (𝓞 K) K), IsUnit (fractionalLocalMap I hI v x) := by
  obtain ⟨x,hx,hx0,hxord⟩ := fractionalIdeal_local_generator I hI v
  refine ⟨⟨x,hx⟩,?_⟩
  let y := fractionalLocalMap I hI v ⟨x,hx⟩
  have hy : localValuation v (y:LocalField v) = 1 := by
    unfold y fractionalLocalMap
    change localValuation v (_*algebraMap K (LocalField v) x) = 1
    rw [map_mul,localValuation_uniformizer,localValuation_algebraMap_exp v hx0,hxord,← WithZero.exp_add]
    simp
  have hy0 : (y:LocalField v) ≠ 0 := fun h => by simp [h] at hy
  let z : LocalIntegers v := ⟨(y:LocalField v)⁻¹,by
    change localValuation v (y:LocalField v)⁻¹ ≤ 1
    rw [map_inv₀,hy,inv_one]⟩
  exact isUnit_iff_exists_inv.mpr ⟨z,Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem fractionalLocalResidue_surjective (I : NFFractionalIdeal K) (hI : I ≠ 0)
    (v : FinitePrime K) (n : ℕ) :
    Function.Surjective (fractionalLocalResidue I hI v n) := by
  obtain ⟨x,hx⟩ := fractionalLocalMap_generator_unit I hI v
  intro y
  let u := (hx.map (Ideal.Quotient.mk (localResidueIdeal v n))).unit
  obtain ⟨b,hb⟩ := residueQuotientMap_surjective v n (y*(↑u⁻¹))
  refine ⟨b • x,?_⟩
  rw [fractionalLocalResidue,fractionalLocalMap_smul,map_mul]
  change residueQuotientMap v n b * (u : LocalIntegers v ⧸ localResidueIdeal v n) = y
  rw [hb,mul_assoc,Units.inv_mul,mul_one]

end SelmerRank
