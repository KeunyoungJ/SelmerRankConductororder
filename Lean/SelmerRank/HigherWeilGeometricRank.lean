import SelmerRank.HigherWeilSubmersion

/-! Descent of a right inverse for the normalized invariant Jacobian.
Any model in the geometric orbit of a distinguished section has rank
two already over the field of definition. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical

namespace SelmerRank.HigherWeilGeometricRank
open HigherWeilNormalized HigherWeilRepresentation HigherSiegel WeilPairAction

section Fields
variable {F L : Type} [Field F] [Field L] {d n e : ℕ} {D : HomogeneousDiscriminant n e}

theorem descend [Algebra F L] (M : Matrix (Fin 2) (Fin d) F)
    (U : Matrix (Fin d) (Fin 2) L) (h : M.map (algebraMap F L) * U = 1) :
    ∃ V : Matrix (Fin d) (Fin 2) F, M * V = 1 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:L) ≠ 0)
  refine ⟨U.map f,?_⟩
  ext i j
  have he := congrArg f (congrFun (congrFun h i) j)
  simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,←Algebra.smul_def,map_smul,
    smul_eq_mul,Matrix.one_apply,apply_ite f,hf,map_zero] at he
  exact he

theorem jac_map (I : IntegralInvariantDiscriminant D) (φ : F →+* L) (x : Fin (n+1) → F) :
    (invariantJacobian I x).map φ = invariantJacobian I (φ ∘ x) := by
  ext i j
  simp only [Matrix.map_apply,invariantJacobian,MvPolynomial.map_eval,←pderiv_map,
    MvPolynomial.map_map,show φ.comp (Int.castRingHom F) = Int.castRingHom L from
      Subsingleton.elim _ _]

theorem transport [Infinite F] (I : IntegralInvariantDiscriminant D)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (h : ∀ x, I.evalA (M *ᵥ x) = I.evalA x ∧ I.evalB (M *ᵥ x) = I.evalB x)
    (x : Fin (n+1) → F) :
    invariantJacobian I (M *ᵥ x) * M = invariantJacobian I x := by
  let y := (M.map C) *ᵥ X
  have he : I.evalA y = I.evalA X ∧ I.evalB y = I.evalB X := by
    constructor <;> apply MvPolynomial.funext <;> intro z
    · simp only [I.evalA_map,y,mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
        eval_C,eval_X]
      exact (h z).1
    · simp only [I.evalB_map,y,mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
        eval_C,eval_X]
      exact (h z).2
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  rw [←mulVec_mulVec]
  let f := eval₂Hom (inlHom F F) (dualVector x u)
  have hy : (fun i => f (y i)) = dualVector (M *ᵥ x) (M *ᵥ u) := by
    rw [←inlMatrix_mulVec_dual]
    funext i
    simp [f,y,mulVec,dotProduct]
  have hx : (fun i => f (X i)) = dualVector x u := by simp [f]
  have hA := congrArg f he.1
  have hB := congrArg f he.2
  rw [I.evalA_map,I.evalA_map,hy,hx] at hA
  rw [I.evalB_map,I.evalB_map,hy,hx] at hB
  have ha := congrArg TrivSqZeroExt.snd hA
  have hb := congrArg TrivSqZeroExt.snd hB
  rw [(invariantJacobian_dual _ _ _).1,(invariantJacobian_dual _ _ _).1] at ha
  rw [(invariantJacobian_dual _ _ _).2,(invariantJacobian_dual _ _ _).2] at hb
  funext i
  fin_cases i
  · exact ha
  · exact hb

theorem rank [Algebra F L] [Infinite L] (I : IntegralInvariantDiscriminant D)
    (x : Fin (n+1) → F) (M : Matrix (Fin (n+1)) (Fin (n+1)) L)
    (B : Matrix (Fin 2) (Fin 2) F)
    (h : ∀ y, I.evalA (M *ᵥ y) = I.evalA y ∧ I.evalB (M *ᵥ y) = I.evalB y)
    (y : Fin (n+1) → L) (hx : M *ᵥ y = algebraMap F L ∘ x)
    (U : Matrix (Fin (n+1)) (Fin 2) L) (hU : B.map (algebraMap F L) * invariantJacobian I y * U = 1) :
    ∃ V : Matrix (Fin (n+1)) (Fin 2) F, B * invariantJacobian I x * V = 1 := by
  apply descend _ (M * U)
  rw [Matrix.map_mul,jac_map,←hx,Matrix.mul_assoc,←Matrix.mul_assoc _ M,transport I M h,
    ←Matrix.mul_assoc,hU]

variable [CharZero L] [Algebra F L]

theorem rank_four (x : Fin 20 → F) (g : QuadricWeilGroup.GroupFour L) (z : Fin 2 → L)
    (hx : (four L).act g (sectionFour z) = algebraMap F L ∘ x) :
    ∃ V : Matrix (Fin 20) (Fin 2) F, QuadricWeilCalibration.jac x * V = 1 := by
  let M := matrix (four L) g
  have he (u) : M *ᵥ u = (four L).act g u :=
    matrix_act (four L) quadricActionMatrix (fun s t y => quadricActionMatrix_field y s t) g u
  refine rank quadricDeltaStarInvariantPair x M
    (diagonal ![(331776:F)⁻¹,(191102976:F)⁻¹]) ?_ (sectionFour z)
    ((he _).trans hx) quadricSectionDirections ?_
  · intro y
    rw [he]
    let a := (four L).inverseLift g
    have hd := (four L).character a
    rw [pow_one] at hd
    exact quadricVectorTransform_invariants y _ _ hd
  · have hb : (diagonal ![(331776:F)⁻¹,(191102976:F)⁻¹]).map (algebraMap F L) =
        diagonal ![(331776:L)⁻¹,(191102976:L)⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [map_ofNat]
    rw [hb]
    exact QuadricWeilCalibration.section_rightInverse (z 0) (z 1)

theorem rank_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (x : Fin 50 → F) (g : PfaffianWeilGroup.GroupFive L) (z : Fin 2 → L)
    (hx : (five L).act g (sectionFive z) = algebraMap F L ∘ x) :
    ∃ V : Matrix (Fin 50) (Fin 2) F, PfaffianWeilCalibration.jac hD N₀ x * V = 1 := by
  let M := matrix (five L) g
  have he (u) : M *ᵥ u = (five L).act g u :=
    matrix_act (five L) pfaffianActionMatrix (fun s t y => pfaffianActionMatrix_field y s t) g u
  refine rank (pfaffianActualInvariantPair hD N₀) x M
    (diagonal ![(1296:F)⁻¹,(46656:F)⁻¹]) ?_ (sectionFive z)
    ((he _).trans hx) pfaffianSectionDirections ?_
  · intro y
    rw [he]
    let a := (five L).inverseLift g
    have hd := (five L).character a
    exact pfaffianVectorTransform_invariants hInv hD N₀ y _ _ hd
  · have hb : (diagonal ![(1296:F)⁻¹,(46656:F)⁻¹]).map (algebraMap F L) =
        diagonal ![(1296:L)⁻¹,(46656:L)⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [map_ofNat]
    rw [hb]
    exact PfaffianWeilCalibration.section_rightInverse hD N₀ (z 0) (z 1)

end Fields

open NumberField MeasureTheory HigherWeilDisintegration HigherWeilSubmersion HigherWeilCorrection
open scoped NumberField ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "Z" => Fin 2 → F
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
variable (L : Type) [Field L] [CharZero L] [Algebra (LocalField v) L]

section Four
open QuadricWeilLocal QuadricWeilCalibration HigherWeilMultiplicity

theorem four_geometric (S : Set (Fin 20 → F))
    (hS : ∀ g x, x ∈ S → (four F).act g x ∈ S)
    (hr : ∀ x ∈ S, regular (invFour x))
    (hi : ∀ x ∈ S, IntegralChange v (four F) quadricDiscriminant x)
    (ho : IsOpen S)
    (hg : ∀ x ∈ S, ∃ (g : QuadricWeilGroup.GroupFour L) (z : Fin 2 → L),
      (four L).act g (sectionFour z) = algebraMap F L ∘ x)
    (hM : MattuckInput K) (B : Set (Z)) (hB : MeasurableSet B)
    (hc : Comparison v (four F) invFour S 4 B) :
    (∫⁻ x in (S ∩ invFour ⁻¹' B) ∩ {x | localVectorIntegral v x},
      (M v (four F) (groupU v) x)⁻¹ ∂localFieldVectorHaar v 20) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 4 v) *
        localFieldVectorHaar v 2 B := by
  refine four_mass v S hS hr hi (through_four v S ho ?_) hM B hB hc
  intro x hx
  obtain ⟨g,z,he⟩ := hg x hx
  exact rank_four x g z he

end Four

section Five
open PfaffianWeilLocal PfaffianWeilSection HigherWeilMultiplicity

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

include hInv in
theorem five_geometric (S : Set (Fin 50 → F))
    (hS : ∀ g x, x ∈ S → (five F).act g x ∈ S)
    (hr : ∀ x ∈ S, regular ((invFive hD N₀) x))
    (hi : ∀ x ∈ S, IntegralChange v (five F) pfaffianDiscriminant x)
    (ho : IsOpen S)
    (hg : ∀ x ∈ S, ∃ (g : PfaffianWeilGroup.GroupFive L) (z : Fin 2 → L),
      (five L).act g (sectionFive z) = algebraMap F L ∘ x)
    (hM : MattuckInput K) (B : Set (Z)) (hB : MeasurableSet B)
    (hc : Comparison v (five F) (invFive hD N₀) S 5 B) :
    (∫⁻ x in (S ∩ (invFive hD N₀) ⁻¹' B) ∩ {x | localVectorIntegral v x},
      (M v (five F) (groupU v) x)⁻¹ ∂localFieldVectorHaar v 50) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 5 v) *
        localFieldVectorHaar v 2 B := by
  refine five_mass v hInv hD N₀ S hS hr hi (through_five v hD N₀ S ho ?_) hM B hB hc
  intro x hx
  obtain ⟨g,z,he⟩ := hg x hx
  exact rank_five hInv hD N₀ x g z he

end Five

end SelmerRank.HigherWeilGeometricRank
