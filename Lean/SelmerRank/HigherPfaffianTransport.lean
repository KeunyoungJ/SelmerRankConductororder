import SelmerRank.HigherPivotNormal
import SelmerRank.HigherPfaffianStep
import SelmerRank.HigherLocalColumn
import SelmerRank.HigherRecordLocal

/-! A primitive local point supplies a simultaneous variable change
and congruence normalization for the two nearby Pfaffian models. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherLocalModels
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance localChar : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem pf_transform (hInv : FisherPfaffianRelativeInvariantInput)
    (x y : Fin 50 → LocalIntegers v) (j : ℕ) (h : localVectorCongruent v x y j)
    (hx : pfaffianDiscriminant x ≠ 0)
    (g H : Matrix (Fin 5) (Fin 5) (LocalField v)) (hg : localGL v g) (hh : localGL v H) :
    ∃ x' y' : Fin 50 → LocalIntegers v,
      (LocalIntegers v).subtype ∘ x' = pfaffianVectorTransform ((LocalIntegers v).subtype ∘ x) g H ∧
      (LocalIntegers v).subtype ∘ y' = pfaffianVectorTransform ((LocalIntegers v).subtype ∘ y) g H ∧
      localVectorCongruent v x' y' j ∧ pfaffianDiscriminant x' ≠ 0 ∧
      localNatOrder v (pfaffianDiscriminant x') = localNatOrder v (pfaffianDiscriminant x) := by
  let φ := (LocalIntegers v).subtype
  let z (a : Fin 50 → LocalIntegers v) := fun i => (⟨pfaffianVectorTransform (φ ∘ a) g H i,
    pfaffianVectorTransform_localIntegral v _ (fun j => (a j).property) g H hg hh i⟩ : LocalIntegers v)
  have he : localValuation v (φ (pfaffianDiscriminant (z x))) =
      localValuation v (φ (pfaffianDiscriminant x)) := by
    have e := pfaffianDiscriminantOrder_localGL v hInv x g H hg hh
    dsimp only at e
    rw [pfaffianIntegralPolynomialValue,pfaffianIntegralPolynomialValue] at e
    rw [pfaffianDiscriminant_map,pfaffianDiscriminant_map]
    exact e
  have hn : pfaffianDiscriminant (z x) ≠ 0 := by
    intro e
    rw [e,map_zero,map_zero] at he
    exact ((map_ne_zero (localValuation v)).mpr ((map_ne_zero_iff φ Subtype.val_injective).mpr hx)) he.symm
  refine ⟨z x,z y,rfl,rfl,fun i => ?_,hn,residueThreshold_injective ?_⟩
  · have e := matrixSpanTransform_bound v _ g H _ (pfaffianTensor_congruent v x y j h) hg hh
    rw [matrixSpanTransform_sub] at e
    let b := pfaffianTorusIndex i
    exact e b.1 b.2.1 b.2.2
  · rw [←localNatOrder_val v _ hn,←localNatOrder_val v _ hx]
    exact he


theorem pf_back (y : Fin 50 → LocalField v)
    (g H : Matrix (Fin 5) (Fin 5) (LocalField v)) (hg : localGL v g) (hh : localGL v H)
    (hs : solubleFive (pfaffianVectorTransform y g H)) : solubleFive y := by
  obtain ⟨t,ht,hp⟩ := hs
  have hg' := isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hg)
  have hh' := isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hh)
  have he : g⁻¹ *ᵥ (g *ᵥ t) = t := by rw [mulVec_mulVec,nonsing_inv_mul _ hg',one_mulVec]
  refine ⟨g *ᵥ t,fun e => ht (by rw [←he,e,mulVec_zero]),?_⟩
  have h := pfaffian_transform (pfaffianVectorTransform y g H) g⁻¹ H⁻¹ (g *ᵥ t) (he.symm ▸ hp)
  rw [pfaffianVectorTransform_mul,mul_nonsing_inv _ hg',mul_nonsing_inv _ hh',pfaffianVectorTransform_one] at h
  exact h


theorem pf_pivot_chart (x : Fin 50 → LocalIntegers v)
    (u : Fin 5 → LocalField v) (hu : u ≠ 0) (hp : pointFive ((LocalIntegers v).subtype ∘ x) u) :
    ∃ g H : Matrix (Fin 5) (Fin 5) (LocalField v), localGL v g ∧ localGL v H ∧
      ∃ a : LocalIntegers v,
        pfaffianCoordinateMatrices (pfaffianVectorTransform ((LocalIntegers v).subtype ∘ x) g H) 0 =
          (pivotMatrix a).map (LocalIntegers v).subtype := by
  obtain ⟨t,k,b,hb,ht,he⟩ := primitive_vector v u hu
  obtain ⟨G,hG,hcol⟩ := integral_column v t k ht
  let φ := (LocalIntegers v).subtype
  let V := pfaffianCoordinateMatrices (φ ∘ x)
  let M := ∑ i, t i • pfaffianCoordinateMatrices x i
  let N := pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ x)) u
  have hm : M.map φ = b • N := by
    apply Matrix.ext
    intro r s
    simp only [M,N,pfaffianEvaluation,pfaffianCoordinateModel,Matrix.map_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,Finset.mul_sum]
    rw [show φ ∘ x = (fun i => φ (x i)) from rfl]
    simp only [pfaffianCoordinateMatrices_map,Matrix.map_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [show φ (t i) = b*u i from he i,mul_assoc]
  have hn : N.transpose = -N := by
    unfold N pfaffianEvaluation
    rw [Matrix.transpose_sum]
    simp_rw [Matrix.transpose_smul,(pfaffianCoordinateModel (φ ∘ x)).property,smul_neg,Finset.sum_neg_distrib]
  have hp' : ∀ i j k l, M i j * M k l = M i k * M j l - M i l * M j k := by
    intro i j k l
    apply (show Function.Injective φ from Subtype.val_injective)
    have hv := all_pfaffians N hn hp i j k l
    have hM (r s : Fin 5) : φ (M r s) = b * N r s := congrArg (fun A => A r s) hm
    rw [map_mul,map_sub,map_mul,map_mul,hM,hM,hM,hM,hM,hM]
    unfold pfaffianFour at hv
    linear_combination b^2*hv
  have hsk : M.transpose = -M := by
    unfold M
    rw [Matrix.transpose_sum]
    simp_rw [Matrix.transpose_smul,pfaffianCoordinateMatrices_skew,smul_neg,Finset.sum_neg_distrib]
  have hdiag (i : Fin 5) : M i i = 0 := by
    simp only [M,Matrix.sum_apply,Matrix.smul_apply]
    exact Finset.sum_eq_zero fun j _ => by fin_cases i <;> simp [pfaffianCoordinateMatrices]
  obtain ⟨H,a,hH,hnorm⟩ := normalize_pivot v M (fun i j => congrArg (fun A => A i j) hsk) hdiag hp'
  refine ⟨G.map φ,H.map φ,localGL_of_integral v G hG,localGL_of_integral v H hH,a,?_⟩
  rw [pfaffianVectorTransform_tensor,matrixSpanTransform]
  have hsum : (∑ j, (G.map φ) j 0 • V j) = M.map φ := by
    ext r s
    simp only [V,M,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,map_sum,map_mul,hcol]
    rw [show φ ∘ x = (fun i => φ (x i)) from rfl]
    simp only [pfaffianCoordinateMatrices_map,Matrix.map_apply]
  rw [hsum,←hnorm]
  apply Matrix.ext
  intro r s
  simp [Matrix.mul_apply,Matrix.map_apply]
  rfl


theorem pf_precision_oneway (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (x y : Fin 50 → LocalIntegers v) (hx : (pfaffianScaledDiscriminantData hD).eval x ≠ 0)
    (j : ℕ) (hj : 4*(1+localNatOrder v ((pfaffianScaledDiscriminantData hD).eval x)) ≤ j)
    (h : localVectorCongruent v x y j) (hs : solubleFive ((LocalIntegers v).subtype ∘ x)) :
    solubleFive ((LocalIntegers v).subtype ∘ y) := by
  obtain ⟨u,hu,hp⟩ := hs
  obtain ⟨g,H,hg,hh,a,ha⟩ := pf_pivot_chart v x u hu hp
  rw [pfaffianScaledDiscriminantData_eval] at hx hj
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hx
  rw [localNatOrder_mul_of_ne_zero v _ _ hc hd] at hj
  obtain ⟨x',y',he,hf,h',hd',ho⟩ := pf_transform v hInv x y j h hd g H hg hh
  have hm : pfaffianCoordinateMatrices x' 0 = pivotMatrix a := by
    rw [←he,show (LocalIntegers v).subtype ∘ x' = (fun i => (LocalIntegers v).subtype (x' i)) from rfl,
      pfaffianCoordinateMatrices_map] at ha
    apply Matrix.ext
    intro r s
    exact Subtype.ext (congrArg (fun A => A r s) ha)
  apply pf_back v _ g H hg hh
  rw [←hf]
  exact pf_step v x' y' a hm hd' j (by omega) h'

theorem soluble_precision_five (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) :
    SolublePrecision (D:=pfaffianScaledDiscriminantData hD) (K:=K) (fun _ => solubleFive) 4 := by
  intro v x y hx he
  let D := pfaffianScaledDiscriminantData hD
  let j := 4*(1+localNatOrder v (D.eval x))
  have h : D.eval x - D.eval y ∈ localResidueIdeal v j := by
    have hp := integralPolynomialValue_congruent v D.polynomial x y j he
    rw [integralPolynomialValue,integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map,
      MvPolynomial.eval₂_eq_eval_map] at hp
    exact hp
  obtain ⟨hy,ho⟩ := localNatOrder_eq_of_congruent v hx j (by unfold j D; omega) h
  exact ⟨pf_precision_oneway v hInv hD x y hx j le_rfl he,
    pf_precision_oneway v hInv hD y x hy j (by rw [ho]) (localVectorCongruent_symm v he)⟩

end SelmerRank.HigherRecord
