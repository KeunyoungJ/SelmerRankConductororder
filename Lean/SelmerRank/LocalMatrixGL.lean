import SelmerRank.QuarticLocalMatrix
import SelmerRank.MatrixPIDDiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {n : ℕ}

/-- Integral determinant-unit matrices in arbitrary finite rank. -/
def localGL (g : Matrix (Fin n) (Fin n) (LocalField v)) : Prop :=
  (∀ i j,localValuation v (g i j)≤1) ∧ localValuation v g.det=1

theorem localGL_det_ne_zero {g : Matrix (Fin n) (Fin n) (LocalField v)} (h : localGL v g) :
    g.det≠0 := by
  intro hz
  have he := h.2
  rw [hz,map_zero] at he
  exact zero_ne_one he

theorem localGL_one : localGL v (1:Matrix (Fin n) (Fin n) (LocalField v)) := by
  refine ⟨?_,by simp⟩
  intro i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem localGL_mul {g h : Matrix (Fin n) (Fin n) (LocalField v)} (hg : localGL v g) (hh : localGL v h) :
    localGL v (g*h) := by
  refine ⟨?_,by rw [Matrix.det_mul,map_mul,hg.2,hh.2,mul_one]⟩
  intro i j
  rw [Matrix.mul_apply]
  apply (localValuation v).map_sum_le
  intro k _
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hg.1 i k)).trans (hh.1 k j)

def localGL_lift (g : Matrix (Fin n) (Fin n) (LocalField v)) (hg : localGL v g) :
    Matrix (Fin n) (Fin n) (LocalIntegers v) := fun i j=>⟨g i j,hg.1 i j⟩

theorem localGL_lift_map (g : Matrix (Fin n) (Fin n) (LocalField v)) (hg : localGL v g) :
    (localGL_lift v g hg).map (LocalIntegers v).subtype=g := rfl

theorem localGL_lift_det_unit (g : Matrix (Fin n) (Fin n) (LocalField v)) (hg : localGL v g) :
    IsUnit (localGL_lift v g hg).det := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change localValuation v ((LocalIntegers v).subtype (localGL_lift v g hg).det)=1
  rw [(LocalIntegers v).subtype.map_det]
  change localValuation v ((localGL_lift v g hg).map (LocalIntegers v).subtype).det=1
  rw [localGL_lift_map]
  exact hg.2

theorem localGL_of_integral (g : Matrix (Fin n) (Fin n) (LocalIntegers v)) (hg : IsUnit g.det) :
    localGL v (g.map (LocalIntegers v).subtype) := by
  refine ⟨fun i j=>(g i j).property,?_⟩
  change localValuation v ((LocalIntegers v).subtype.mapMatrix g).det=1
  rw [← (LocalIntegers v).subtype.map_det]
  exact (adicCompletionIntegers.isUnit_iff_valued_eq_one).mp hg

theorem localGL_inv {g : Matrix (Fin n) (Fin n) (LocalField v)} (hg : localGL v g) :
    localGL v g⁻¹ := by
  have hdet := localGL_det_ne_zero v hg
  have ha : ∀ i j,localValuation v (g.adjugate i j)≤1 := by
    have he := RingHom.map_adjugate (LocalIntegers v).subtype (localGL_lift v g hg)
    change (localGL_lift v g hg).adjugate.map (LocalIntegers v).subtype=
      ((localGL_lift v g hg).map (LocalIntegers v).subtype).adjugate at he
    rw [localGL_lift_map] at he
    intro i j
    rw [← he]
    exact ((localGL_lift v g hg).adjugate i j).property
  refine ⟨?_,?_⟩
  · intro i j
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀,hg.2,inv_one,one_mul]
    exact ha i j
  · have h := congrArg (localValuation v) (Matrix.det_nonsing_inv_mul_det g (isUnit_iff_ne_zero.mpr hdet))
    rw [map_mul,hg.2,mul_one,map_one] at h
    exact h

theorem localGL_diagonal (a : Fin n→LocalField v) (ha : ∀ i,localValuation v (a i)=1) :
    localGL v (Matrix.diagonal a) := by
  refine ⟨?_,?_⟩
  · intro i j
    by_cases h : i=j <;> simp [h,ha]
  · rw [Matrix.det_diagonal,map_prod]
    simp [ha]

theorem localGL_permutation (σ : Equiv.Perm (Fin n)) :
    localGL v (σ.permMatrix (LocalField v)) := by
  have h : IsUnit (σ.permMatrix (LocalIntegers v)).det := by
    rw [Matrix.det_permutation]
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom (LocalIntegers v))
  have hh := localGL_of_integral v (σ.permMatrix (LocalIntegers v)) h
  convert hh using 1
  apply Matrix.ext
  intro i j
  by_cases h : σ i=j <;> simp [Equiv.Perm.permMatrix,h]

end SelmerRank
