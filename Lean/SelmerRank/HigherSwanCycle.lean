import SelmerRank.HigherSwanCyclicFour

/-! Excluding a four-cycle on the flex abscissae by the cross ratio. -/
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

theorem swan_cross_cycle (W : WeierstrassCurve L) (hv : residueCharacteristic v = 2)
    (σ : I) (x y z t : B) (h : Function.Injective ![x.val,y.val,z.val,t.val])
    (hr : ∀ i : Fin 4, W.Ψ₃.eval (![x.val,y.val,z.val,t.val] i) = 0)
    (hx : τ σ.val x = z) (hy : τ σ.val y = t) (hz : τ σ.val z = y) (ht : τ σ.val t = x) :
    False := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have hτ : ∀ a, τ σ.val a - a ∈ maximalIdeal B := by
    rw [←hM]
    simpa using (local_lower_iff v L 0 _).mp σ.property
  have h₂ : (2:B) ∈ maximalIdeal B := hM ▸ swan_two_maximal v L hv
  have h₁ : x ≠ z := fun e => (show (0:Fin 4) ≠ 2 by decide) (h (congrArg Subtype.val e))
  have h₂' : y ≠ t := fun e => (show (1:Fin 4) ≠ 3 by decide) (h (congrArg Subtype.val e))
  have h₃ : x ≠ t := fun e => (show (0:Fin 4) ≠ 3 by decide) (h (congrArg Subtype.val e))
  have h₄ : y ≠ z := fun e => (show (1:Fin 4) ≠ 2 by decide) (h (congrArg Subtype.val e))
  refine swan_cross_swap (τ σ.val) hτ h₂ ((x-z)*(y-t)) ((x-t)*(y-z))
    (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂'))
    (mul_ne_zero (sub_ne_zero.mpr h₃) (sub_ne_zero.mpr h₄))
    (swan_cross_roots v L W x z y t h hr) ?_ ?_
  · rw [map_mul,map_sub,map_sub,hx,hy,hz,ht]
    ring
  · rw [map_mul,map_sub,map_sub,hx,hy,hz,ht]
    ring


theorem swan_cycle_points {A : Type} [AddCommGroup A] (f : A →+ A) (P : A)
    (hp : P ≠ 0) (ht : 3 • P = 0) (h : f (f (f (f P))) = -P) :
    let p := ![P,f (f P),f P,f (f (f P))]
    (∀ i, p i ≠ 0 ∧ 3 • p i = 0) ∧
      (∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j) ∧
      (∀ i, f (p i) = p (![2,3,1,0] i) ∨ f (p i) = -p (![2,3,1,0] i)) := by
  have hn : P ≠ -P := by
    intro he
    apply hp
    have h₂ : 2 • P = 0 := by rw [two_nsmul,←eq_neg_iff_add_eq_zero]; exact he
    rw [show (3:ℕ) = 2+1 from rfl,add_nsmul,h₂,one_nsmul,zero_add] at ht
    exact ht
  have h₁ : f P ≠ P ∧ f P ≠ -P := by
    constructor
    · intro e
      exact hn (by rw [e,e,e,e] at h; exact h)
    · intro e
      exact hn (by rw [e,map_neg,e,neg_neg,e,map_neg,e,neg_neg] at h; exact h)
  have h₂ : f (f P) ≠ P ∧ f (f P) ≠ -P := by
    constructor
    · intro e
      exact hn (by rw [e,e] at h; exact h)
    · intro e
      exact hn (by rw [e,map_neg,map_neg,e,neg_neg] at h; exact h)
  have h₃ : f (f (f P)) ≠ P ∧ f (f (f P)) ≠ -P := by
    constructor
    · intro e
      rw [e] at h
      exact h₁.2 h
    · intro e
      rw [e,map_neg,neg_inj] at h
      exact h₁.1 h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hp,ht⟩
    · exact ⟨fun e => hp (neg_eq_zero.mp (h.symm.trans (by rw [show f (f P) = 0 from e,map_zero,map_zero]))),by simp [←map_nsmul,ht]⟩
    · exact ⟨fun e => hp (neg_eq_zero.mp (h.symm.trans (by rw [show f P = 0 from e,map_zero,map_zero,map_zero]))),by simp [←map_nsmul,ht]⟩
    · exact ⟨fun e => hp (neg_eq_zero.mp (h.symm.trans (by rw [show f (f (f P)) = 0 from e,map_zero]))),by simp [←map_nsmul,ht]⟩
  · intro i j hij
    have he (a b : A) (h' : a ≠ b ∧ a ≠ -b) : b ≠ a ∧ b ≠ -a :=
      ⟨Ne.symm h'.1,fun e => h'.2 (by rw [e,neg_neg])⟩
    have h₄ : f (f P) ≠ f P ∧ f (f P) ≠ -f P := by
      constructor
      · intro e
        rw [e,e,e] at h
        exact h₁.2 h
      · intro e
        rw [e,map_neg,e,neg_neg,e] at h
        exact h₁.1 (neg_inj.mp h)
    have h₅ : f (f (f P)) ≠ f P ∧ f (f (f P)) ≠ -f P := by
      constructor
      · intro e
        rw [e] at h
        exact h₂.2 h
      · intro e
        rw [e,map_neg,neg_inj] at h
        exact h₂.1 h
    have h₆ : f (f (f P)) ≠ f (f P) ∧ f (f (f P)) ≠ -f (f P) := by
      constructor
      · intro e
        rw [e,e] at h
        exact h₂.2 h
      · intro e
        rw [e,map_neg,e,neg_neg] at h
        exact h₂.2 h
    fin_cases i <;> fin_cases j <;> try (exfalso; exact (by revert hij; decide))
    all_goals first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ |
      exact he _ _ h₁ | exact he _ _ h₂ | exact he _ _ h₃ | exact he _ _ h₄ |
      exact he _ _ h₅ | exact he _ _ h₆
  · intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h


attribute [local instance] swanDecidable

theorem swan_exclude_cycle (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.IsIntegral (LocalIntegers v)) (σ : I) (P : (W⁄L).toAffine.Point)
    (hp : P ≠ 0) (ht : 3 • P = 0)
    (h : Affine.Point.map (W':=W.toAffine) (σ^4).val.toAlgHom P = -P) : False := by
  let f := Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom
  have hf : f (f (f (f P))) = -P := by
    dsimp only [f]
    rw [Affine.Point.map_map,Affine.Point.map_map,Affine.Point.map_map]
    have he : (((σ.val.toAlgHom.comp σ.val.toAlgHom).comp σ.val.toAlgHom).comp σ.val.toAlgHom) =
        (σ^4).val.toAlgHom := by
      rw [show σ^4 = σ*(σ*(σ*σ)) by simp [pow_succ,mul_assoc]]
      rfl
    rw [he]
    exact h
  let p := ![P,f (f P),f P,f (f (f P))]
  obtain ⟨h₁,h₂,h₃⟩ := swan_cycle_points f P hp ht hf
  obtain ⟨x,y,hh,hp',hi,hr⟩ := swan_torsion_frame v L W hv hW p h₁ h₂
  have he (i : Fin 4) : τ σ.val (x i) = x (![2,3,1,0] i) := by
    have e := h₃ i
    change Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (p i) = p (![2,3,1,0] i) ∨
      Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (p i) = -p (![2,3,1,0] i) at e
    rw [hp' i,hp' (![2,3,1,0] i),Affine.Point.map_some] at e
    rcases e with e | e
    · exact Subtype.ext (Affine.Point.some.inj e).1
    · rw [Affine.Point.neg_some] at e
      exact Subtype.ext (Affine.Point.some.inj e).1
  have hx : ![(x 0).val,(x 1).val,(x 2).val,(x 3).val] = fun i => (x i).val := by
    funext i
    fin_cases i <;> rfl
  exact swan_cross_cycle v L (W⁄L) hv σ (x 0) (x 1) (x 2) (x 3) (hx.symm ▸ hi)
    (hx.symm ▸ hr) (he 0) (he 1) (he 2) (he 3)


omit [FiniteDimensional (LocalField v) L] in
theorem swan_exclude_eight (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (σ : lowerSubgroup v (localDivisionField v W) 0)
    (h : σ^8 = 1) : σ^4 = 1 := by
  by_contra hn
  let D := localDivisionField v W
  let : FiniteDimensional F D := local_division_field_finite v W hW
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hW⟩
  obtain ⟨P,_,_,_⟩ := swan_flex_pair v W hv hW
  obtain ⟨C,hC⟩ := W.exists_isIntegral (LocalIntegers v)
  obtain ⟨e,_⟩ := swan_change_points v D W C
  let T := e.symm P.val
  have hT : T ≠ 0 := fun h' => P.property.2 (e.symm.injective (h'.trans (map_zero _).symm))
  have hT' : 3 • T = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,show e T = P.val from e.apply_symm_apply _]
    have h₁ : auxiliaryPrime v • (P.val : (W⁄D).toAffine.Point) = 0 := by
      convert P.property.1 using 1
      congr 9
      all_goals exact Subsingleton.elim _ _
    have ha : auxiliaryPrime v = 3 := ite_eq_left hv
    exact (congrArg (fun n : ℕ => n • P.val) ha).symm.trans h₁
  exact swan_exclude_cycle v D (C • W) hv hC σ T hT hT'
    (swan_flex_negated v W hv hW C _ (by rw [←pow_mul]; exact h) hn T hT')

end SelmerRank.HigherRecord
