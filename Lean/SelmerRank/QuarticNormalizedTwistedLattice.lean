import SelmerRank.QuarticAdelicClassFinite
import SelmerRank.RepresentationTwistedResidues
import SelmerRank.QuarticPrecision

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open HomogeneousDiscriminant

def quarticDiagonalWeights {F : Type} [Field F] (t : Fˣ) : Fin 5→Fˣ :=
  ![t^2,t,1,t⁻¹,(t^2)⁻¹]

def quarticDiagonalVectorChange (v : FinitePrime K) (t : (LocalField v)ˣ) :
    LocalVectorChange v 5 :=
  ContinuousLinearEquiv.piCongrRight (fun i=>ContinuousLinearEquiv.unitsEquivAut (LocalField v)
    (quarticDiagonalWeights t i))

theorem quarticDiagonalVectorChange_apply (v : FinitePrime K) (t : (LocalField v)ˣ)
    (x : Fin 5→LocalField v) (i : Fin 5) :
    quarticDiagonalVectorChange v t x i=x i*(quarticDiagonalWeights t i:LocalField v) := rfl

theorem quarticDiagonalWeights_one {F : Type} [Field F] (i : Fin 5) :
    quarticDiagonalWeights (1:Fˣ) i=1 := by fin_cases i <;> simp [quarticDiagonalWeights]

theorem quarticDiagonalVectorChange_one (v : FinitePrime K) (x : Fin 5→LocalField v) :
    quarticDiagonalVectorChange v 1 x=x := by
  funext i
  rw [quarticDiagonalVectorChange_apply,quarticDiagonalWeights_one,Units.val_one,mul_one]

local instance normalizedLatticeCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem quarticDiagonalVectorChange_coeffs (v : FinitePrime K) (t : (LocalField v)ˣ)
    (f : BinaryQuartic (LocalField v)) :
    (quarticUpperPGL t 0 • f).coeffs=quarticDiagonalVectorChange v t f.coeffs := by
  unfold quarticUpperPGL
  rw [quarticProjective_smul_mk]
  change (f.transform !![(t:LocalField v),0;0,1]).coeffs=_
  rw [BinaryQuartic.transform_diagonal f _ t.ne_zero]
  funext i
  rw [quarticDiagonalVectorChange_apply]
  fin_cases i <;> simp [BinaryQuartic.coeffs,quarticDiagonalWeights,div_eq_mul_inv,mul_comm]

def quarticNormalizedVectorChange (q : QuarticAdelicClass K) (v : FinitePrime K) : LocalVectorChange v 5 :=
  quarticDiagonalVectorChange v (quarticClassLocalDiagonal (quarticAdelicChosenClass q) v)

theorem quarticNormalizedVectorChange_cofinite (q : QuarticAdelicClass K) :
    ∀ᶠ v : FinitePrime K in Filter.cofinite, ∀ x : Fin 5→LocalField v,quarticNormalizedVectorChange q v x=x := by
  filter_upwards [quarticClassLocalDiagonal_cofinite (quarticAdelicChosenClass q)] with v hv
  intro x
  rw [quarticNormalizedVectorChange,hv.1,quarticDiagonalVectorChange_one]

theorem quarticNormalizedBeta_coeffs (q : QuarticAdelicClass K) (f : BinaryQuartic K)
    (v : FinitePrime K) :
    ((quarticAdelicNormalizedBeta q • quarticAdelicModel f) v).coeffs=
      quarticNormalizedVectorChange q v (fun i=>algebraMap K (LocalField v) (f.coeffs i)) := by
  change (quarticUpperPGL (quarticClassLocalDiagonal (quarticAdelicChosenClass q) v) 0 •
    f.map (algebraMap K (LocalField v))).coeffs=_
  rw [quarticDiagonalVectorChange_coeffs]
  have he : (f.map (algebraMap K (LocalField v))).coeffs=
      fun i=>algebraMap K (LocalField v) (f.coeffs i) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

theorem quarticNormalizedBeta_integral_iff (q : QuarticAdelicClass K) (f : BinaryQuartic K) :
    quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ↔
      ∀ v i,quarticNormalizedVectorChange q v (fun j=>algebraMap K (LocalField v) (f.coeffs j)) i∈
        v.adicCompletionIntegers K := by
  unfold quarticAdelicIntegral
  simp only [quarticIntegral_iff_coeffs,quarticNormalizedBeta_coeffs]
  rfl

/-- The actual diagonal double-class lattice of binary quartics is the
global twisted vector lattice used by the finite-place CRT. -/
def quarticNormalizedTwistedEquiv (q : QuarticAdelicClass K) :
    {f : BinaryQuartic K // quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f)} ≃
      GlobalTwistedVectors (quarticNormalizedVectorChange q) where
  toFun f := ⟨f.val.coeffs,(quarticNormalizedBeta_integral_iff q f.val).mp f.property⟩
  invFun x := ⟨BinaryQuartic.ofCoeffs x.val,
    (quarticNormalizedBeta_integral_iff q _).mpr (by rw [BinaryQuartic.coeffs_ofCoeffs]; exact x.property)⟩
  left_inv f := Subtype.ext (BinaryQuartic.ofCoeffs_coeffs f.val)
  right_inv x := Subtype.ext (BinaryQuartic.coeffs_ofCoeffs x.val)

theorem quarticNormalizedTwistedResidue_surjective (q : QuarticAdelicClass K)
    (S : Finset (FinitePrime K)) (n : S→ℕ) :
    Function.Surjective (twistedGlobalResidue (quarticNormalizedVectorChange q) S n) := by
  have h := quarticNormalizedVectorChange_cofinite q
  let T := (Filter.eventually_cofinite.mp h).toFinset
  apply twistedGlobalResidue_surjective (quarticNormalizedVectorChange q) T
  intro v hv
  by_contra h'
  exact hv ((Filter.eventually_cofinite.mp h).mem_toFinset.mpr h')

end SelmerRank
