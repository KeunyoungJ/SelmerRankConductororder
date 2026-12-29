import SelmerRank.HigherSwanInertia

/-! Transfer of depth in the valuation ring from the completion to the finite division field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField IsLocalRing Polynomial IsDedekindDomain HeightOneSpectrum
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
local notation "O" => LocalIntegers v
local notation "w" => localValuation v

theorem swan_base_uniformizer :
    ∃ π : O, Irreducible π ∧ w (algebraMap O F π) = WithZero.exp (-1) := by
  let z := algebraMap K F (globalUniformizer v).val
  have hz : w z = WithZero.exp (-1) := by simpa [z] using localValuation_uniformizer v 1
  have h : w z ≤ 1 := by rw [hz,←WithZero.exp_zero,WithZero.exp_le_exp]; omega
  obtain ⟨π,hπ⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (r:=z) h
  refine ⟨π,?_,hπ ▸ hz⟩
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  apply SetLike.coe_injective
  rw [Valuation.Integers.coe_span_singleton_eq_setOfPred_le_v_algebraMap
    (adicCompletionIntegers.integers K v)]
  ext x
  rw [←localResidueIdeal_one v]
  change w (algebraMap O F x) ≤ _ ↔ w (algebraMap O F x) ≤ w (algebraMap O F π)
  rw [hπ,hz]
  rfl

theorem swan_base_depth (x : O) (hx : x ≠ 0) (n : ℕ) :
    x ∈ (maximalIdeal O)^n ↔ (n:ℤ) ≤ completionOrder v (algebraMap O F x) := by
  obtain ⟨π,hπ,hπ'⟩ := swan_base_uniformizer v
  have h₀ : algebraMap O F x ≠ 0 := fun e => hx ((IsFractionRing.injective O F) (e.trans (map_zero _).symm))
  rw [←SetLike.mem_coe,Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
    (adicCompletionIntegers.integers K v) hπ n]
  change w (algebraMap O F x) ≤ w (algebraMap O F π)^n ↔ _
  rw [hπ',←WithZero.exp_nsmul,←WithZero.exp_log ((w).ne_zero_iff.mpr h₀),
    WithZero.exp_le_exp,nsmul_eq_mul,completionOrder]
  omega


theorem swan_map_depth {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] [Algebra R S]
    (e : ℕ) (he : (maximalIdeal R).map (algebraMap R S) = (maximalIdeal S)^e)
    (x : R) (n : ℕ) (h : x ∈ (maximalIdeal R)^n) (h' : x ∉ (maximalIdeal R)^(n+1)) :
    algebraMap R S x ∈ (maximalIdeal S)^(e*n) ∧
      algebraMap R S x ∉ (maximalIdeal S)^(e*n+1) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a,ha,ha'⟩ := lower_power_exact _ π hπ.maximalIdeal_eq n x h h'
  have hu : IsUnit a := not_not.mp (fun hh => ha' ((mem_maximalIdeal _).mpr hh))
  obtain ⟨u,rfl⟩ := hu
  have hs : Ideal.span {x} = (maximalIdeal R)^n := by
    rw [ha,hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u,rfl⟩)
  have hs' := congrArg (Ideal.map (algebraMap R S)) hs
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_pow,he,←pow_mul] at hs'
  refine ⟨hs' ▸ Ideal.subset_span (Set.mem_singleton _),fun hy => ?_⟩
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible S
  rw [ht.maximalIdeal_eq,Ideal.span_singleton_pow] at hs'
  obtain ⟨c,hc⟩ := Ideal.span_singleton_eq_span_singleton.mp hs'.symm
  rw [←hc] at hy
  exact lower_power_nonzero _ t ht.ne_zero ht.maximalIdeal_eq _ _
    (fun hh => (mem_maximalIdeal _ |>.mp hh) c.isUnit) hy

theorem swan_order_transfer [Normal F L] (x : O) (hx : x ≠ 0) (n : ℕ)
    (h : completionOrder v (algebraMap O F x) = n) :
    letI : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
    letI : IsLocalRing (integralClosure O L) := swan_local_ring v L
    let C := integralClosure O L
    algebraMap O C x ∈ (maximalIdeal C)^(Nat.card (I)*n) ∧
      algebraMap O C x ∉ (maximalIdeal C)^(Nat.card (I)*n+1) := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let C := integralClosure O L
  let : IsDiscreteValuationRing C := swan_dvr v L
  exact swan_map_depth _ (swan_base_power v L) x n
    ((swan_base_depth v x hx n).mpr h.ge)
    (fun ht => by have hh := (swan_base_depth v x hx (n+1)).mp ht; omega)

end SelmerRank.HigherRecord
