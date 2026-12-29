import SelmerRank.HigherSwanJump

/-! The nodal denominators form one orbit under inertia. Their common ideal
is the power of the maximal ideal obtained by summing the jump depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local instance swanInertiaFinite : Fintype (I) := Fintype.ofFinite _

def swanDenominator (π : B) (σ : I) : B :=
  (Lagrange.nodal (Finset.univ.erase σ) (fun i : I => τ i.val π)).eval (τ σ.val π)

theorem swan_denom_orbit (π : B) (σ : I) :
    swanDenominator v L π σ = τ σ.val (swanDenominator v L π 1) := by
  rw [swanDenominator,swanDenominator,Lagrange.eval_nodal,Lagrange.eval_nodal,map_prod]
  symm
  apply Finset.prod_equiv (Equiv.mulLeft σ)
  · intro i
    simp
  · intro i _
    rw [map_sub,show τ (1:I).val π = π from rfl]
    exact congrArg (fun x => τ σ.val π - x) (swan_integral_mul v L σ i π).symm

theorem swan_denom_nonzero (π : B) (hJ : M = Ideal.span {π}) (σ : I) :
    swanDenominator v L π σ ≠ 0 := by
  rw [swanDenominator,Lagrange.eval_nodal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr ((swan_uniformizer_injective v L π hJ).ne (Finset.mem_erase.mp hi).1.symm)

theorem swan_denom_associated (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π}) (σ : I) :
    ∃ u : Bˣ, swanDenominator v L π σ = u.val * swanDenominator v L π 1 := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  let x := swanDenominator v L π 1
  obtain ⟨n,hx,hx'⟩ := lower_exact_depth π hπ
    ((IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).symm.trans hJ) x (swan_denom_nonzero v L π hJ 1)
  obtain ⟨b,hb,hb'⟩ := lower_power_exact _ π
    ((IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).symm.trans hJ) n _ hx hx'
  have hb₁ : IsUnit b := not_not.mp (fun h => hb' ((mem_maximalIdeal _).mpr h))
  obtain ⟨c,rfl⟩ := hb₁
  obtain ⟨u,hu⟩ := swan_integral_uniformizer v L π hπ hJ σ
  refine ⟨u^n * Units.map (τ σ.val).toMonoidHom c * c⁻¹,?_⟩
  rw [swan_denom_orbit,show swanDenominator v L π 1 = x from rfl,hb,map_mul,map_pow,hu,mul_pow]
  change (π^n * u.val^n)*τ σ.val c.val = u.val^n * τ σ.val c.val * (c⁻¹).val * (π^n * c.val)
  rw [show u.val^n * τ σ.val c.val * (c⁻¹).val * (π^n * c.val) =
    (π^n * u.val^n)*τ σ.val c.val * ((c⁻¹).val * c.val) by ring,Units.inv_mul,mul_one]


theorem swan_denom_depth (π : B) (hJ : M = Ideal.span {π})
    (n : I → ℕ)
    (hn : ∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (n i) ∧
      i.val ∉ localLowerGroup v L (n i+1)) :
    Ideal.span {swanDenominator v L π 1} =
      (M)^(∑ i ∈ Finset.univ.erase 1, (n i+1)) := by
  have he (i : I) (hi : i ∈ Finset.univ.erase 1) :
      Ideal.span {π - τ i.val π} = (M)^(n i+1) := by
    obtain ⟨ha,hb⟩ := hn i (Finset.mem_erase.mp hi).1
    have h := (swan_uniformizer_test v L π hJ _ i.property _).mp ha
    have h' := mt (swan_uniformizer_test v L π hJ _ i.property _).mpr hb
    obtain ⟨b,hb₁,hb₂⟩ := lower_power_exact M π hJ (n i+1) _ h h'
    let : IsDiscreteValuationRing B := swan_dvr v L
    have hM : M = IsLocalRing.maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
    have hu : IsUnit b := not_not.mp (fun h => hb₂ (hM.symm ▸ (mem_maximalIdeal _).mpr h))
    obtain ⟨u,rfl⟩ := hu
    rw [show π - τ i.val π = π^(n i+1)*(-u).val by
      rw [←neg_sub, hb₁,Units.val_neg,mul_neg],hJ,Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨-u,rfl⟩)
  rw [swanDenominator,Lagrange.eval_nodal,show τ (1:I).val π = π from rfl,
    ←Ideal.prod_span_singleton,Finset.prod_congr rfl he,Finset.prod_pow_eq_pow_sum]

theorem swan_interpolate (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π}) (x : B) :
    ∃ P : Polynomial B, ∀ σ : I, P.eval (τ σ.val π) = τ σ.val x := by
  let : IsLocalRing B := swan_local_ring v L
  let : Finite (ResidueField B) := swan_finite_residue v L
  let : Fintype (ResidueField B) := Fintype.ofFinite _
  let : IsDiscreteValuationRing B := swan_dvr v L
  have hM : M = IsLocalRing.maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  obtain ⟨d,hd⟩ := exists_maximalIdeal_pow_eq_of_principal B (by rw [←hM,hJ]; infer_instance)
    (Ideal.span {swanDenominator v L π 1}) (mt Ideal.span_singleton_eq_bot.mp (swan_denom_nonzero v L π hJ 1))
  apply lower_interpolate (fun i : I => τ i.val) π (hM.symm.trans hJ) _ d _ x
  · intro i y
    rw [←hM]
    simpa using (local_lower_iff v L 0 _).mp i.property y
  · intro i
    rw [←hd]
    obtain ⟨u,hu⟩ := swan_denom_associated v L π hπ hJ i
    have hs : Ideal.span {swanDenominator v L π 1} ≤ Ideal.span {swanDenominator v L π i} := by
      rw [hu,mul_comm]
      exact (Ideal.span_singleton_eq_span_singleton.mpr ⟨u,rfl⟩).le
    refine hs.trans (le_of_eq ?_)
    simp only [swanDenominator,Lagrange.eval_nodal]
    congr 3
    ext j
    simp

end SelmerRank.HigherRecord
