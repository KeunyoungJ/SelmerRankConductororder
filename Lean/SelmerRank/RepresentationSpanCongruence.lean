import SelmerRank.MatrixSpanPrecision
import SelmerRank.TernaryCubicPrecision

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localVectorCongruent {d : ℕ} (a b : Fin d→LocalIntegers v) (j : ℕ) : Prop :=
  ∀ i,a i-b i∈localResidueIdeal v j

theorem localVectorCongruent_symm {d : ℕ} {a b : Fin d→LocalIntegers v} {j : ℕ}
    (he : localVectorCongruent v a b j) : localVectorCongruent v b a j := by
  intro i
  rw [← neg_sub]
  exact (localResidueIdeal v j).neg_mem (he i)

theorem integralPolynomialValue_congruent {d : ℕ} (P : MvPolynomial (Fin d) ℤ)
    (a b : Fin d→LocalIntegers v) (j : ℕ) (he : localVectorCongruent v a b j) :
    integralPolynomialValue v P a-integralPolynomialValue v P b∈localResidueIdeal v j := by
  rw [← Ideal.Quotient.eq]
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  have h : (fun i=>φ (a i))=(fun i=>φ (b i)) := funext fun i=>Ideal.Quotient.eq.mpr (he i)
  change φ (integralPolynomialValue v P a)=φ (integralPolynomialValue v P b)
  unfold integralPolynomialValue
  rw [MvPolynomial.hom_eval₂,MvPolynomial.hom_eval₂,h]

theorem quadricTensor_congruent (a b : Fin 20→LocalIntegers v) (j : ℕ)
    (he : localVectorCongruent v a b j) :
    ∀ i r s,localValuation v ((quadricTensor (fun i=>(a i:LocalField v))-
      quadricTensor (fun i=>(b i:LocalField v))) i r s)≤residueThreshold j := by
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  have h : (fun i=>φ (a i))=(fun i=>φ (b i)) := funext fun i=>Ideal.Quotient.eq.mpr (he i)
  have hc := congrArg quadricCoordinates h
  rw [quadricCoordinates_map,quadricCoordinates_map] at hc
  intro i r s
  have ha := quadricCoordinates_map a (LocalIntegers v).subtype
  have hb := quadricCoordinates_map b (LocalIntegers v).subtype
  change quadricCoordinates (fun i=>(a i:LocalField v))=_ at ha
  change quadricCoordinates (fun i=>(b i:LocalField v))=_ at hb
  simp only [Pi.sub_apply,quadricTensor]
  rw [ha,hb]
  split
  · change localValuation v (((quadricCoordinates a).1 r s-(quadricCoordinates b).1 r s:LocalIntegers v):LocalField v)≤_
    exact Ideal.Quotient.eq.mp (congrArg (fun M=>M.1 r s) hc)
  · change localValuation v (((quadricCoordinates a).2 r s-(quadricCoordinates b).2 r s:LocalIntegers v):LocalField v)≤_
    exact Ideal.Quotient.eq.mp (congrArg (fun M=>M.2 r s) hc)

theorem pfaffianTensor_congruent (a b : Fin 50→LocalIntegers v) (j : ℕ)
    (he : localVectorCongruent v a b j) :
    ∀ i r s,localValuation v ((pfaffianCoordinateMatrices (fun i=>(a i:LocalField v))-
      pfaffianCoordinateMatrices (fun i=>(b i:LocalField v))) i r s)≤residueThreshold j := by
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  have h : (fun i=>φ (a i))=(fun i=>φ (b i)) := funext fun i=>Ideal.Quotient.eq.mpr (he i)
  intro i r s
  have hc := congrArg (fun x=>pfaffianCoordinateMatrices x i) h
  rw [pfaffianCoordinateMatrices_map,pfaffianCoordinateMatrices_map] at hc
  have ha := pfaffianCoordinateMatrices_map a (LocalIntegers v).subtype i
  have hb := pfaffianCoordinateMatrices_map b (LocalIntegers v).subtype i
  change pfaffianCoordinateMatrices (fun i=>(a i:LocalField v)) i=_ at ha
  change pfaffianCoordinateMatrices (fun i=>(b i:LocalField v)) i=_ at hb
  simp only [Pi.sub_apply]
  rw [ha,hb]
  change localValuation v (((pfaffianCoordinateMatrices a i r s-pfaffianCoordinateMatrices b i r s:LocalIntegers v)):LocalField v)≤_
  exact Ideal.Quotient.eq.mp (congrArg (fun M=>M r s) hc)

theorem quadricVectorTransform_integral_iff_span (a : Fin 20→LocalField v)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)) :
    localVectorIntegral v (quadricVectorTransform a g h) ↔
      localSpanIntegral v (matrixSpanTransform (quadricTensor a) g h) := by
  refine ⟨fun ha=>?_,fun hA i=>hA _ _ _⟩
  rw [← quadricVectorTransform_tensor]
  exact quadricTensor_localIntegral v _ ha

theorem pfaffianVectorTransform_integral_iff_span (a : Fin 50→LocalField v)
    (g h : Matrix (Fin 5) (Fin 5) (LocalField v)) :
    localVectorIntegral v (pfaffianVectorTransform a g h) ↔
      localSpanIntegral v (matrixSpanTransform (pfaffianCoordinateMatrices a) g h) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨fun ha=>?_,fun hA i=>hA _ _ _⟩
  rw [← pfaffianVectorTransform_tensor]
  exact pfaffianTensor_localIntegral v _ ha

end SelmerRank
