import SelmerRank.CubicClassFinite
import SelmerRank.CubicInvariantTransform
import SelmerRank.RepresentationTwistedResidues

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open HomogeneousDiscriminant

/-- The determinant-normalized diagonal action on the ten monomials. -/
def cubicDiagonalWeights {F : Type} [Field F] (s t : Fˣ) : Fin 10 → Fˣ :=
  fun i => (s*t)⁻¹ * (s^cubicCoefficientExponents i 0 * t^cubicCoefficientExponents i 1)

def cubicDiagonalVectorChange (v : FinitePrime K) (s t : (LocalField v)ˣ) :
    LocalVectorChange v 10 :=
  ContinuousLinearEquiv.piCongrRight (fun i => ContinuousLinearEquiv.unitsEquivAut (LocalField v)
    (cubicDiagonalWeights s t i))

theorem cubicDiagonalVectorChange_apply (v : FinitePrime K) (s t : (LocalField v)ˣ)
    (x : Fin 10 → LocalField v) (i : Fin 10) :
    cubicDiagonalVectorChange v s t x i = x i * (cubicDiagonalWeights s t i : LocalField v) := rfl

theorem cubicDiagonalVectorChange_coordinates (v : FinitePrime K) (s t : (LocalField v)ˣ)
    (f : TernaryCubic (LocalField v)) :
    (cubicUpperPGL s t 0 0 0 • f).coordinates = cubicDiagonalVectorChange v s t f.coordinates := by
  rw [cubicUpperPGL,cubicProjective_smul_mk]
  have he : (cubicUpperGL s t 0 0 0).val = diagonal ![s.val,t.val,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he,cubicDiagonal_transform]
  funext i
  rw [cubicDiagonalVectorChange_apply]
  simp [cubicDiagonalCoeffs,Fin.prod_univ_three,cubicDiagonalWeights,mul_comm,mul_left_comm,mul_assoc]

def cubicNormalizedVectorChange (q : CubicAdelicClass K) (v : FinitePrime K) : LocalVectorChange v 10 :=
  cubicDiagonalVectorChange v (quarticClassLocalDiagonal (cubicAdelicChosenClass q).1 v)
    (quarticClassLocalDiagonal (cubicAdelicChosenClass q).2 v)

theorem cubicNormalizedVectorChange_cofinite (q : CubicAdelicClass K) :
    ∀ᶠ v : FinitePrime K in cofinite, ∀ x : Fin 10 → LocalField v, cubicNormalizedVectorChange q v x = x := by
  filter_upwards [quarticClassLocalDiagonal_cofinite (cubicAdelicChosenClass q).1,
    quarticClassLocalDiagonal_cofinite (cubicAdelicChosenClass q).2] with v hs ht
  intro x
  funext i
  rw [cubicNormalizedVectorChange,hs.1,ht.1,cubicDiagonalVectorChange_apply]
  simp [cubicDiagonalWeights]

theorem cubicNormalizedBeta_coordinates (q : CubicAdelicClass K) (f : TernaryCubic K)
    (v : FinitePrime K) :
    ((cubicAdelicNormalizedBeta q • cubicAdelicModel f) v).coordinates =
      cubicNormalizedVectorChange q v (fun i => algebraMap K (LocalField v) (f.coordinates i)) := by
  change (cubicUpperPGL (quarticClassLocalDiagonal (cubicAdelicChosenClass q).1 v)
    (quarticClassLocalDiagonal (cubicAdelicChosenClass q).2 v) 0 0 0 •
    TernaryCubic.ofCoordinates _).coordinates = _
  rw [cubicDiagonalVectorChange_coordinates,TernaryCubic.coordinates_ofCoordinates]
  rfl

theorem cubicNormalizedBeta_integral_iff (q : CubicAdelicClass K) (f : TernaryCubic K) :
    cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f) ↔
      ∀ v i, cubicNormalizedVectorChange q v (fun j => algebraMap K (LocalField v) (f.coordinates j)) i ∈
        LocalIntegers v := by
  simp only [cubicAdelicIntegral,TernaryCubic.IsLocalIntegral,cubicNormalizedBeta_coordinates]
  rfl

def cubicNormalizedTwistedEquiv (q : CubicAdelicClass K) :
    {f : TernaryCubic K // cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f)} ≃
      GlobalTwistedVectors (cubicNormalizedVectorChange q) where
  toFun f := ⟨f.val.coordinates,(cubicNormalizedBeta_integral_iff q f.val).mp f.property⟩
  invFun x := ⟨TernaryCubic.ofCoordinates x.val,
    (cubicNormalizedBeta_integral_iff q _).mpr (by rw [TernaryCubic.coordinates_ofCoordinates]; exact x.property)⟩
  left_inv f := Subtype.ext (TernaryCubic.ofCoordinates_coordinates f.val)
  right_inv x := Subtype.ext (TernaryCubic.coordinates_ofCoordinates x.val)

theorem cubicNormalizedTwistedResidue_surjective (q : CubicAdelicClass K)
    (S : Finset (FinitePrime K)) (n : S → ℕ) :
    Function.Surjective (twistedGlobalResidue (cubicNormalizedVectorChange q) S n) := by
  have h := eventually_cofinite.mp (cubicNormalizedVectorChange_cofinite q)
  apply twistedGlobalResidue_surjective (cubicNormalizedVectorChange q) h.toFinset
  intro v hv
  by_contra h'
  exact hv (h.mem_toFinset.mpr h')

theorem cubicNormalizedBeta_residue_surjective (q : CubicAdelicClass K)
    (S : Finset (FinitePrime K)) (n : S → ℕ) :
    Function.Surjective (fun f : {f : TernaryCubic K //
        cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f)} =>
      fun v : S => localVectorResidue v.val 10 (n v)
        (((cubicAdelicNormalizedBeta q • cubicAdelicModel f.val) v.val).localIntegralCoeffs v.val
          (f.property v.val))) := by
  intro a
  obtain ⟨x,hx⟩ := cubicNormalizedTwistedResidue_surjective q S n a
  obtain ⟨f,rfl⟩ := (cubicNormalizedTwistedEquiv q).surjective x
  refine ⟨f,Eq.trans ?_ hx⟩
  funext v
  apply congrArg (localVectorResidue v.val 10 (n v))
  funext i
  apply Subtype.ext
  exact congrFun (cubicNormalizedBeta_coordinates q f.val v.val) i

end SelmerRank
