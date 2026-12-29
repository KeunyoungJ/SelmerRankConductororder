import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix
open scoped Classical BigOperators nonZeroDivisors

namespace SelmerRank
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- An integer matrix with trivial integer kernel has a rational left
inverse. Clearing denominators suffices, with no rational
polyhedral-separation assumption. -/
theorem integerMatrix_exists_rat_leftInverse (W : Matrix ι κ ℤ)
    (hW : ∀ x : κ→ℤ,W*ᵥx=0→x=0) :
    ∃ B : Matrix κ ι ℚ,B*W.map (Int.castRingHom ℚ)=1 := by
  let A := W.map (Int.castRingHom ℚ)
  have hk : ∀ x : κ→ℚ,A*ᵥx=0→x=0 := by
    intro x hx
    obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (ℤ⁰) x
    choose y hy using hd
    have hdy : ∀ i,(y i:ℚ)=(d.val:ℚ)*x i := by
      intro i
      have h := hy i
      change (algebraMap ℤ ℚ) (y i)=d.val • x i at h
      simpa [Int.cast_smul_eq_zsmul] using h
    have hzero : W*ᵥy=0 := by
      funext i
      apply Int.cast_injective (α:=ℚ)
      change (Int.castRingHom ℚ) ((W*ᵥy) i)=0
      rw [Matrix.mulVec,dotProduct,map_sum]
      simp_rw [map_mul]
      change ∑ j,(W i j:ℚ)*(y j:ℚ)=0
      simp_rw [hdy]
      have h := congrFun hx i
      change ∑ j,(W i j:ℚ)*x j=0 at h
      calc
        _ = (d.val:ℚ)*∑ j,(W i j:ℚ)*x j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [h,mul_zero]
    have hy0 := hW y hzero
    funext j
    have h := hdy j
    rw [hy0,Pi.zero_apply,Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property))
  let f := A.mulVecLin
  have hf : LinearMap.ker f=⊥ := LinearMap.ker_eq_bot'.mpr hk
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨g.toMatrix',?_⟩
  have he := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at he
  rw [show f.toMatrix'=A from LinearMap.toMatrix'_toLin' A] at he
  exact he

end SelmerRank
