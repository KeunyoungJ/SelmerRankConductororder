import SelmerRank.RepresentationMatrixSpan
import SelmerRank.LocalMatrixGL

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {m n : ℕ}

def localVectorIntegral {d : ℕ} (a : Fin d→LocalField v) : Prop :=
  ∀ i,localValuation v (a i)≤1

def localSpanIntegral (A : Fin m→Matrix (Fin n) (Fin n) (LocalField v)) : Prop :=
  ∀ i j k,localValuation v (A i j k)≤1

theorem localIntegralMatrix_mul (A B : Matrix (Fin n) (Fin n) (LocalField v))
    (hA : ∀ i j,localValuation v (A i j)≤1) (hB : ∀ i j,localValuation v (B i j)≤1) :
    ∀ i j,localValuation v ((A*B) i j)≤1 := by
  intro i j
  rw [Matrix.mul_apply]
  apply (localValuation v).map_sum_le
  intro k _
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hA i k)).trans (hB k j)

theorem matrixSpanTransform_localIntegral (A : Fin m→Matrix (Fin n) (Fin n) (LocalField v))
    (g : Matrix (Fin m) (Fin m) (LocalField v)) (h : Matrix (Fin n) (Fin n) (LocalField v))
    (hA : localSpanIntegral v A) (hg : ∀ i j,localValuation v (g i j)≤1) (hh : ∀ i j,localValuation v (h i j)≤1) :
    localSpanIntegral v (matrixSpanTransform A g h) := by
  intro i
  unfold matrixSpanTransform
  apply localIntegralMatrix_mul v _ _ _ hh
  apply localIntegralMatrix_mul v _ _ (fun j k=>hh k j)
  intro j k
  rw [Matrix.sum_apply]
  apply (localValuation v).map_sum_le
  intro l _
  rw [Matrix.smul_apply,smul_eq_mul,map_mul]
  exact (mul_le_of_le_one_left zero_le (hg l i)).trans (hA l j k)

theorem quadricTensor_localIntegral (a : Fin 20→LocalField v) (ha : localVectorIntegral v a) :
    localSpanIntegral v (quadricTensor a) := by
  let b : Fin 20→LocalIntegers v := fun i=>⟨a i,ha i⟩
  have he := quadricCoordinates_map b (LocalIntegers v).subtype
  change quadricCoordinates a=((quadricCoordinates b).1.map (LocalIntegers v).subtype,
    (quadricCoordinates b).2.map (LocalIntegers v).subtype) at he
  intro i j k
  unfold quadricTensor
  rw [he]
  split
  · exact ((quadricCoordinates b).1 j k).property
  · exact ((quadricCoordinates b).2 j k).property

theorem pfaffianTensor_localIntegral (a : Fin 50→LocalField v) (ha : localVectorIntegral v a) :
    localSpanIntegral v (pfaffianCoordinateMatrices a) := by
  let b : Fin 50→LocalIntegers v := fun i=>⟨a i,ha i⟩
  intro i j k
  have he := pfaffianCoordinateMatrices_map b (LocalIntegers v).subtype i
  change pfaffianCoordinateMatrices a i=(pfaffianCoordinateMatrices b i).map (LocalIntegers v).subtype at he
  rw [he]
  exact (pfaffianCoordinateMatrices b i j k).property

theorem quadricVectorTransform_localIntegral (a : Fin 20→LocalField v) (ha : localVectorIntegral v a)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v))
    (hg : localGL v g) (hh : localGL v h) : localVectorIntegral v (quadricVectorTransform a g h) := by
  intro i
  exact matrixSpanTransform_localIntegral v (quadricTensor a) g h
    (quadricTensor_localIntegral v a ha) hg.1 hh.1 _ _ _

theorem pfaffianVectorTransform_localIntegral (a : Fin 50→LocalField v) (ha : localVectorIntegral v a)
    (g h : Matrix (Fin 5) (Fin 5) (LocalField v)) (hg : localGL v g) (hh : localGL v h) :
    localVectorIntegral v (pfaffianVectorTransform a g h) := by
  intro i
  exact matrixSpanTransform_localIntegral v (pfaffianCoordinateMatrices a) g h
    (pfaffianTensor_localIntegral v a ha) hg.1 hh.1 _ _ _

theorem quadricVectorTransform_localIntegral_iff (a : Fin 20→LocalField v)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v))
    (hg : localGL v g) (hh : localGL v h) :
    localVectorIntegral v (quadricVectorTransform a g h) ↔ localVectorIntegral v a := by
  refine ⟨fun ha=>?_,fun ha=>quadricVectorTransform_localIntegral v a ha g h hg hh⟩
  have h' := quadricVectorTransform_localIntegral v _ ha _ _ (localGL_inv v hg) (localGL_inv v hh)
  rw [quadricVectorTransform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hg)),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hh)),quadricVectorTransform_one] at h'
  exact h'

theorem pfaffianVectorTransform_localIntegral_iff (a : Fin 50→LocalField v)
    (g h : Matrix (Fin 5) (Fin 5) (LocalField v)) (hg : localGL v g) (hh : localGL v h) :
    localVectorIntegral v (pfaffianVectorTransform a g h) ↔ localVectorIntegral v a := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨fun ha=>?_,fun ha=>pfaffianVectorTransform_localIntegral v a ha g h hg hh⟩
  have h' := pfaffianVectorTransform_localIntegral v _ ha _ _ (localGL_inv v hg) (localGL_inv v hh)
  rw [pfaffianVectorTransform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hg)),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hh)),pfaffianVectorTransform_one] at h'
  exact h'

end SelmerRank
