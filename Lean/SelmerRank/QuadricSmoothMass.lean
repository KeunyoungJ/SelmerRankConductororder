import SelmerRank.QuadricCoordinateSlice
import SelmerRank.LocalSmoothPolynomialMass
import SelmerRank.QuadricDeepMass

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Polynomial IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quadricSmoothCoordinateRegion (i : Fin 20) (j : ℕ) : Set (Fin 20 → LocalIntegers v) :=
  {x | quadricDiscriminant x ∈ localResidueIdeal v j ∧
    quadricGradient i x ∉ localResidueIdeal v 1}

def quadricSmoothRegion (j : ℕ) : Set (Fin 20 → LocalIntegers v) :=
  ⋃ i : Fin 20, quadricSmoothCoordinateRegion v i j

theorem quadricSmoothCoordinateRegion_measurable (i : Fin 20) (j : ℕ) :
    MeasurableSet (quadricSmoothCoordinateRegion v i j) := by
  have h : Continuous (fun x : Fin 20 → LocalIntegers v => quadricGradient i x) := by
    exact MvPolynomial.continuous_eval _
  exact (quadricDeepRegion_measurable v j).inter
    ((localResidueIdeal_open v 1).isClosed_compl.measurableSet.preimage h.measurable)

theorem quadricSmoothCoordinateRegion_mass (i : Fin 20) (j : ℕ) (hj : 0 < j) :
    (localVectorHaar v 20).real (quadricSmoothCoordinateRegion v i j) ≤ 24/primeNorm v^j := by
  apply localVectorHaar_insertNth_bound v 19 i 0 (quadricSmoothCoordinateRegion v i j)
    (quadricSmoothCoordinateRegion_measurable v i j) _
    (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
  intro y
  let x := i.insertNth (α:=fun _ => LocalIntegers v) 0 y
  let P := quadricPolynomialSlice i x
  have he (t : LocalIntegers v) : i.insertNth (α:=fun _ => LocalIntegers v) t y =
      Function.update x i t := by
    apply _root_.funext
    apply (i.forall_iff_succAbove (P:=fun k => i.insertNth (α:=fun _ => LocalIntegers v) t y k = Function.update x i t k)).mpr
    constructor
    · rw [Fin.insertNth_apply_same,Function.update_self]
    · intro k
      rw [Fin.insertNth_apply_succAbove,Function.update_of_ne (Fin.succAbove_ne _ _)]
      change y k = i.insertNth (α:=fun _ => LocalIntegers v) 0 y (i.succAbove k)
      rw [Fin.insertNth_apply_succAbove]
  have hset : {t : LocalIntegers v | i.insertNth (α:=fun _ => LocalIntegers v) t
      (fun k => t*(0:Fin 19 → LocalIntegers v) k + y k) ∈ quadricSmoothCoordinateRegion v i j} =
      smoothPolynomialRegion v P j := by
    ext t
    have hh : (fun k => t*(0:Fin 19 → LocalIntegers v) k + y k)=y := by funext k; simp
    change i.insertNth (α:=fun _ => LocalIntegers v) t (fun k => t*(0:Fin 19 → LocalIntegers v) k+y k) ∈ quadricSmoothCoordinateRegion v i j ↔ _
    rw [hh,he]
    change quadricDiscriminant (Function.update x i t) ∈ localResidueIdeal v j ∧
      quadricGradient i (Function.update x i t) ∉ localResidueIdeal v 1 ↔ _
    rw [mem_localResidueIdeal,← quadricPolynomialSlice_eval,← quadricPolynomialSlice_derivative,
      localResidueIdeal_one,IsLocalRing.notMem_maximalIdeal,adicCompletionIntegers.isUnit_iff_valued_eq_one]
    rfl
  rw [hset]
  exact polynomial_smooth_total_mass v P j 24 hj (quadricPolynomialSlice_degree_le i x)

theorem quadricSmoothRegion_mass (j : ℕ) (hj : 0 < j) :
    (localVectorHaar v 20).real (quadricSmoothRegion v j) ≤ 480/primeNorm v^j := by
  unfold quadricSmoothRegion
  calc
    _ ≤ ∑ i : Fin 20, (localVectorHaar v 20).real (quadricSmoothCoordinateRegion v i j) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin 20, 24/primeNorm v^j := Finset.sum_le_sum fun i _ =>
      quadricSmoothCoordinateRegion_mass v i j hj
    _ = _ := by simp; ring

end SelmerRank
