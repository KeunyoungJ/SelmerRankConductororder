import SelmerRank.HigherSwanDyadicFrame

/-! The integral curve over the division ring of integers and its Galois conjugates. -/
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
local notation "O" => LocalIntegers v

omit [FiniteDimensional (LocalField v) L] in
theorem swan_integral_model (W : WeierstrassCurve F) (hW : W.IsIntegral O) :
    ∃ V : WeierstrassCurve B, V.map (Subring.subtype (localExtensionIntegers v L)) = W⁄L ∧
      ∀ σ : I, V.map (τ σ.val) = V := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let := hW
  let V := W.integralModel O
  let f : O →+* B := algebraMap O (integralClosure O L)
  refine ⟨V.map f,?_,?_⟩
  · rw [WeierstrassCurve.map_map]
    change V⁄L = W⁄L
    rw [←baseChange_integralModel_eq O W]
    ext <;> rfl
  · intro σ
    rw [WeierstrassCurve.map_map]
    have e : (τ σ.val).comp f = f := by
      apply RingHom.ext
      intro x
      apply Subtype.ext
      exact σ.val.commutes (algebraMap O F x)
    rw [e]

omit [FiniteDimensional (LocalField v) L] in
theorem swan_model_equation (W : WeierstrassCurve F) (V : WeierstrassCurve B)
    (hV : V.map (Subring.subtype (localExtensionIntegers v L)) = W⁄L)
    (x y : B) (h : (W⁄L).toAffine.Equation x.val y.val) (hr : (W⁄L).Ψ₃.eval x.val = 0) :
    V.toAffine.Equation x y ∧ V.Ψ₃.eval x = 0 := by
  rw [←hV] at h hr
  refine ⟨(Affine.map_equation V.toAffine Subtype.val_injective x y).mp h,?_⟩
  rw [map_Ψ₃,eval_map] at hr
  apply Subtype.val_injective
  change (Subring.subtype (localExtensionIntegers v L)) (V.Ψ₃.eval x) = 0
  rw [←eval₂_at_apply]
  exact hr


omit [FiniteDimensional (LocalField v) L] in
theorem swan_model_action (V : WeierstrassCurve B) (hV : ∀ σ : I, V.map (τ σ.val) = V)
    (x y : B) (h : V.toAffine.Equation x y) (hr : V.Ψ₃.eval x = 0) (σ : I) :
    V.toAffine.Equation (τ σ.val x) (τ σ.val y) ∧ V.Ψ₃.eval (τ σ.val x) = 0 := by
  constructor
  · rw [←hV σ]
    exact (Affine.map_equation V.toAffine (swan_integral_injective v L σ) x y).mpr h
  · rw [←hV σ,map_Ψ₃,eval_map,eval₂_at_apply,hr,map_zero]


theorem swan_dyadic_delta_bound (W : WeierstrassCurve F) (ha : W.IsIntegral O)
    (z : I) (n : ℕ) (hz : z.val ∈ localLowerGroup v L n) (hz' : z.val ∉ localLowerGroup v L (n+1))
    (h₁ : ∀ i : I, i ≠ z → i ≠ 1 → i.val ∉ localLowerGroup v L n)
    (k : I → ℕ) (hk : ∀ i : I, i ≠ 1 → i.val ∈ localLowerGroup v L (k i) ∧
      i.val ∉ localLowerGroup v L (k i+1))
    (x y : Fin 4 → B) (hi : Function.Injective (fun i => (x i).val))
    (h : ∀ i, (W⁄L).Ψ₃.eval (x i).val = 0 ∧
      (W⁄L).toAffine.Equation (x i).val (y i).val ∧ z.val (x i).val = (x i).val ∧
      z.val (y i).val = (W⁄L).toAffine.negY (x i).val (y i).val) :
    ∃ d : B, d.val = (W⁄L).Δ ∧ d ∈ M^(2*((∑ i ∈ Finset.univ.erase 1, (k i+1)) + (n+1))) := by
  obtain ⟨V,hV,hV'⟩ := swan_integral_model v L W ha
  have hr : ∀ i, (W⁄L).Ψ₃.eval (x i).val = 0 := fun i => (h i).1
  obtain ⟨r,a,b,c,hb,hc,ht,ht',hd,hgap⟩ := swan_flex_separated v L (W⁄L) x hi hr
  obtain ⟨he,he'⟩ := swan_model_equation v L W V hV (x a) (y a) (h a).2.1 (hr a)
  have hb' : b = swanShiftT V (x a) := by
    apply Subtype.ext
    rw [hb,←hV]
    simp only [swanShiftT,map_b₂,map_b₄,map_b₆]
    rfl
  have hc' : c = swanShiftC V (x a) := by
    apply Subtype.ext
    rw [hc,←hV]
    simp only [swanShiftC,map_b₂,map_b₄]
    rfl
  have hy : τ z.val (y a) = V.toAffine.negY (x a) (y a) := by
    apply Subtype.ext
    rw [show (τ z.val (y a)).val = z.val (y a).val from rfl,(h a).2.2.2,←hV]
    rfl
  have hh : ∀ i : I, V.toAffine.Equation (τ i.val (x a)) (τ i.val (y a)) ∧ τ i.val (x a)-x a ∈ M^r := by
    intro i
    obtain ⟨h₀,h₁'⟩ := swan_model_action v L V hV' _ _ he he' i
    refine ⟨h₀,?_⟩
    have ht₁ : (W⁄L).Ψ₃.eval (τ i.val (x a)).val = 0 := by
      rw [←hV,map_Ψ₃,eval_map]
      change V.Ψ₃.eval₂ (Subring.subtype (localExtensionIntegers v L)) ((Subring.subtype (localExtensionIntegers v L)) (τ i.val (x a))) = 0
      rw [eval₂_at_apply,h₁',map_zero]
    obtain ⟨j,hj⟩ := swan_flex_complete v L (W⁄L) x hi hr _ ht₁
    rw [hj,←neg_sub]
    exact (M^r).neg_mem (hgap j)
  have hn := swan_tangent_bound v L V (x a) (y a) he he' r (hb' ▸ ht) (hb' ▸ ht')
    (hc' ▸ hd) hh z (Subtype.ext (h a).2.2.1) hy n hz hz' h₁ k hk
  obtain ⟨d,hd₁,hd₂⟩ := swan_flex_delta_depth v L (W⁄L) (x a) (hr a) r b c hb hc ht hd
  exact ⟨d,hd₁,Ideal.pow_le_pow_right (by omega) hd₂⟩

end SelmerRank.HigherRecord
