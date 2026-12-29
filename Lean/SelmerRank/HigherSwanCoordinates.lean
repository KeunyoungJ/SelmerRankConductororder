import SelmerRank.HigherSwanCross

/-! The coordinates of a nonzero three-torsion point are integral on an integral model at a dyadic place. -/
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
local notation "O" => LocalIntegers v
local notation "F" => LocalField v

omit [FiniteDimensional (LocalField v) L] in
theorem swan_coordinate_integral {A E : Type} [CommRing A] [Field E] [Algebra A E]
    (W : WeierstrassCurve A) (u : A) (hu : 3*u = 1)
    (x y : E) (h : (W⁄E).toAffine.Equation x y) (hr : (W⁄E).Ψ₃.eval x = 0) :
    IsIntegral A x ∧ IsIntegral A y := by
  let p : A[X] := X^4 + (C (u*W.b₂)*X^3 + C W.b₄*X^2 + C W.b₆*X + C (u*W.b₈))
  have hp : p.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (b:=((3:ℕ):WithBot ℕ)) _ (by decide)
    apply degree_add_le_of_degree_le
    · apply degree_add_le_of_degree_le
      · apply degree_add_le_of_degree_le
        · exact degree_C_mul_X_pow_le 3 _
        · exact (degree_C_mul_X_pow_le 2 _).trans (by decide)
      · exact (degree_C_mul_X_le _).trans (by decide)
    · exact degree_C_le.trans (by decide)
  let f := algebraMap A E
  have h₁ : 3 * f u = 1 := by rw [←map_ofNat f 3,←map_mul,hu,map_one]
  have hx : IsIntegral A x := by
    refine ⟨p,hp,?_⟩
    rw [←eval_map]
    rw [baseChange, map_Ψ₃] at hr
    simp only [p,Ψ₃,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,Polynomial.map_ofNat,eval_add,eval_mul,eval_C,
      eval_X,eval_pow,eval_ofNat] at hr ⊢
    change x^4 + (f (u*W.b₂)*x^3 + f W.b₄*x^2 + f W.b₆*x + f (u*W.b₈)) = 0
    rw [map_mul,map_mul]
    linear_combination f u * hr - (x^4+f W.b₄*x^2+f W.b₆*x)*h₁
  refine ⟨hx,?_⟩
  let a := f W.a₁*x + f W.a₃
  let b := -(x^3+f W.a₂*x^2+f W.a₄*x+f W.a₆)
  have ha : IsIntegral A a := (isIntegral_algebraMap.mul hx).add isIntegral_algebraMap
  have hb : IsIntegral A b := (((hx.pow 3).add (isIntegral_algebraMap.mul (hx.pow 2))).add
    (isIntegral_algebraMap.mul hx) |>.add isIntegral_algebraMap).neg
  let T := integralClosure A E
  have hy : IsIntegral T y := by
    refine ⟨X^2 + (C (⟨a,ha⟩:T) * X + C (⟨b,hb⟩:T)),monic_X_pow_add ?_,?_⟩
    · apply lt_of_le_of_lt (b:=((1:ℕ):WithBot ℕ)) _ (by decide)
      apply degree_add_le_of_degree_le
      · exact degree_C_mul_X_le _
      · exact degree_C_le.trans (by decide)
    rw [Affine.equation_iff'] at h
    simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
    change y^2+(a*y+b) = 0
    simp only [toAffine,baseChange,WeierstrassCurve.map] at h
    unfold a b
    linear_combination h
  exact isIntegral_trans y hy


local instance swanDecidable : DecidableEq L := Classical.decEq _

omit [FiniteDimensional (LocalField v) L] in
theorem swan_torsion_coordinates (hv : residueCharacteristic v = 2)
    (W : WeierstrassCurve F) (hW : W.IsIntegral O) (x y : L) (h : (W⁄L).toAffine.Nonsingular x y)
    (h₃ : 3 • Affine.Point.some x y h = 0) : x ∈ B ∧ y ∈ B := by
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let := hW
  let V := W.integralModel O
  have he : V⁄L = W⁄L := by
    rw [←baseChange_integralModel_eq O W]
    ext <;> rfl
  have hu : IsUnit (3:O) := by simpa using local_prime_unit v 3 (by rw [hv]; decide)
  obtain ⟨u,hu⟩ := hu
  have hr := (swan_flex_point (W⁄L) x y h h₃).1
  have hq := h.1
  rw [←he] at hr hq
  exact swan_coordinate_integral V (u⁻¹).val (by rw [←hu,Units.mul_inv]) x y hq hr

theorem swan_two_maximal (hv : residueCharacteristic v = 2) : (2:B) ∈ M := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure O L
  let : IsLocalRing C := swan_local_ring v L
  let : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).mpr (fun a b e =>
    Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val e)))
  let : Algebra.IsIntegral O C := inferInstanceAs (Algebra.IsIntegral O (integralClosure O L))
  let : IsLocalHom (algebraMap O C) := Algebra.IsIntegral.isLocalHom O C
  have ht : (2:O) ∈ maximalIdeal O := by
    rw [←residue_eq_zero_iff,map_ofNat]
    exact (CharP.cast_eq_zero_iff (LocalResidue v) (residueCharacteristic v) 2).mpr (by rw [hv])
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  change (2:C) ∈ maximalIdeal C
  rw [←map_ofNat (algebraMap O C) 2]
  exact (mem_maximalIdeal _).mpr (fun h => (mem_maximalIdeal _ |>.mp ht) (isUnit_of_map_unit _ _ h))


omit [FiniteDimensional (LocalField v) L] in
theorem swan_torsion_frame (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2) (hW : W.IsIntegral O)
    (p : Fin 4 → (W⁄L).toAffine.Point) (hp : ∀ i, p i ≠ 0 ∧ 3 • p i = 0)
    (he : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j) :
    ∃ (x : Fin 4 → B) (y : Fin 4 → L) (h : ∀ i, (W⁄L).toAffine.Nonsingular (x i).val (y i)),
      (∀ i, p i = Affine.Point.some _ _ (h i)) ∧
      Function.Injective (fun i => (x i).val) ∧ ∀ i, (W⁄L).Ψ₃.eval (x i).val = 0 := by
  have hc (i : Fin 4) : ∃ (x : B) (y : L) (h : (W⁄L).toAffine.Nonsingular x.val y),
      p i = Affine.Point.some _ _ h := by
    have hn := (hp i).1
    have h₃ := (hp i).2
    cases hi : p i with
    | zero => exact (hn hi).elim
    | some x y h =>
      rw [hi] at h₃
      exact ⟨⟨x,(swan_torsion_coordinates v L hv W hW x y h h₃).1⟩,y,h,rfl⟩
  let x := fun i => (hc i).choose
  let y := fun i => (hc i).choose_spec.choose
  let h := fun i => (hc i).choose_spec.choose_spec.choose
  have hh (i : Fin 4) : p i = Affine.Point.some _ _ (h i) := (hc i).choose_spec.choose_spec.choose_spec
  refine ⟨x,y,h,hh,?_,?_⟩
  · intro i j hij
    by_contra hn
    obtain ⟨h₁,h₂⟩ := he i j hn
    exact swan_flex_x_distinct (W⁄L) _ _ _ _ (h i) (h j)
      (fun e => h₁ ((hh i).trans (e.trans (hh j).symm)))
      (fun e => h₂ ((hh i).trans (e.trans (congrArg Neg.neg (hh j).symm)))) hij
  · intro i
    have h₃ := (hp i).2
    rw [hh] at h₃
    exact (swan_flex_point _ _ _ (h i) h₃).1


theorem swan_inertia_swap (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.IsIntegral O) (σ : I) (p : Fin 4 → (W⁄L).toAffine.Point)
    (hp : ∀ i, p i ≠ 0 ∧ 3 • p i = 0)
    (he : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j)
    (hσ' : ∀ i, Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (p i) =
      p (![0,1,3,2] i) ∨ Affine.Point.map (W':=W.toAffine) σ.val.toAlgHom (p i) =
      -p (![0,1,3,2] i)) : False := by
  let : IsDiscreteValuationRing B := swan_dvr v L
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨x,y,h,hh,hi,hr⟩ := swan_torsion_frame v L W hv hW p hp he
  have ht (i : Fin 4) : τ σ.val (x i) = x (![0,1,3,2] i) := by
    have e := hσ' i
    rw [hh i,hh (![0,1,3,2] i),Affine.Point.map_some] at e
    rcases e with e|e
    · exact Subtype.ext (Affine.Point.some.inj e).1
    · rw [Affine.Point.neg_some] at e
      exact Subtype.ext (Affine.Point.some.inj e).1
  have hM : M = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top
  have hτ : ∀ a, τ σ.val a - a ∈ maximalIdeal B := by
    rw [←hM]
    simpa using (local_lower_iff v L 0 _).mp σ.property
  have h₂ : (2:B) ∈ maximalIdeal B := hM ▸ swan_two_maximal v L hv
  have hx : ![(x 0).val,(x 1).val,(x 2).val,(x 3).val] = fun i => (x i).val := by
    funext i
    fin_cases i <;> rfl
  exact swan_quartic_swap (B).subtype Subtype.val_injective (W⁄L) (by norm_num)
    (τ σ.val) hτ h₂ (x 0) (x 1) (x 2) (x 3) (ht 0) (ht 1) (ht 2) (ht 3)
    (hx.symm ▸ hi) (hx.symm ▸ hr)

end SelmerRank.HigherRecord
