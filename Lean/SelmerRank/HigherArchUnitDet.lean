import SelmerRank.HigherArchDerivative

/-! A chart whose differential is onto over the integers has signed
determinant ±1 after extension to the two archimedean fields. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def integerColumns (d : (ι → ℤ) → (ι → ℤ)) : Matrix ι ι ℤ :=
  fun i j => d (Pi.single j 1) i

theorem unit_det {F : Type} [NontriviallyNormedField F] [CharZero F]
    (d : (ι → ℤ) → (ι → ℤ)) (hd : Function.Surjective d)
    (L : (ι → F) →L[F] (ι → F))
    (hL : ∀ r : ι → ℤ, L (Int.castRingHom F ∘ r) = Int.castRingHom F ∘ d r) :
    L.det = ((integerColumns d).det : F) ∧ IsUnit (integerColumns d).det := by
  let f := Int.castRingHom F
  let M := integerColumns d
  have hm : L.toLinearMap.toMatrix' = M.map f := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [LinearMap.toMatrix'_mulVec]
    have h : f ∘ (Pi.single j 1 : ι → ℤ) = (Pi.single j 1 : ι → F) := by
      funext i
      by_cases e : i = j <;> simp [e]
    rw [← h]
    change L _ = _
    rw [hL]
    funext i
    rw [h,mulVec_single_one]
    rfl
  refine ⟨?_,?_⟩
  · change LinearMap.det L.toLinearMap = f M.det
    rw [←LinearMap.det_toMatrix',hm,RingHom.map_det]
    rfl
  · have hr : ∀ r, M *ᵥ r = d r := by
      intro r
      funext i
      apply Int.cast_injective (α := F)
      change f _ = f _
      rw [f.map_mulVec,← hm,LinearMap.toMatrix'_mulVec]
      exact congrFun (hL r) i
    apply M.isUnit_iff_isUnit_det.mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    obtain ⟨r,hr'⟩ := hd y
    exact ⟨r,(hr r).trans hr'⟩

end SelmerRank.HigherSiegel
