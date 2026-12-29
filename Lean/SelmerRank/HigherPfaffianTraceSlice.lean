import SelmerRank.HigherPfaffianTraceSection
import SelmerRank.HigherPfaffianTate

/-! The five coefficient slice of the (0,1) entry is a change of variables from the short section. Its integral invariants are computed by the usual b₂, b₄ and b₆ expressions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

def traceSlice {R : Type} [CommRing R] (z : N → R) : Fin 50 → R :=
  ![z 0,0,0,0,0,0,0,0,0,1,
    z 1,0,0,0,0,0,1,-1,0,0,
    z 2,0,0,1,0,1,0,0,0,0,
    z 3,0,1,0,1,0,0,0,0,0,
    z 4,1,0,0,0,0,0,0,0,0]

def sliceB₂ {R : Type} [CommRing R] (z : N → R) := z 4 ^ 2 - 4 * z 3
def sliceB₄ {R : Type} [CommRing R] (z : N → R) := z 2 * z 4 - 2 * z 1
def sliceB₆ {R : Type} [CommRing R] (z : N → R) := z 2 ^ 2 - 4 * z 0
def sliceB₈ {R : Type} [CommRing R] (z : N → R) :=
  -z 4 ^ 2 * z 0 - z 3 * z 2 ^ 2 + 4 * z 3 * z 0 + z 1 * z 2 * z 4 - z 1 ^ 2

def sliceC₄ {R : Type} [CommRing R] (z : N → R) := sliceB₂ z ^ 2 - 24 * sliceB₄ z
def sliceC₆ {R : Type} [CommRing R] (z : N → R) :=
  -sliceB₂ z ^ 3 + 36 * sliceB₂ z * sliceB₄ z - 216 * sliceB₆ z

def sliceDiscriminant {R : Type} [CommRing R] (z : N → R) :=
  -sliceB₂ z ^ 2 * sliceB₈ z - 8 * sliceB₄ z ^ 3 - 27 * sliceB₆ z ^ 2 +
    9 * sliceB₂ z * sliceB₄ z * sliceB₆ z

theorem slice_relation {R : Type} [CommRing R] (z : N → R) :
    sliceC₄ z ^ 3 - sliceC₆ z ^ 2 = 1728 * sliceDiscriminant z := by
  unfold sliceC₄ sliceC₆ sliceDiscriminant sliceB₂ sliceB₄ sliceB₆ sliceB₈
  ring

theorem slice_form (z : N → F) (x : N → F) :
    pfaffianForm (traceSlice z) x = tateForm 0 0 x +
      !![0,∑ i, z i * x i,0,0,0;-(∑ i, z i * x i),0,0,0,0;
        0,0,0,0,0;0,0,0,0,0;0,0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,pfaffianCoordinateMatrices,
      pfaffianCoordinateEntry,traceSlice,tateForm,Matrix.sum_apply,Fin.sum_univ_five] <;> ring


theorem slice_change [CharZero F] (z : N → F) :
    let p := sliceB₂ z / 12
    let q := z 2 / 2
    let m := z 4 / 2
    pfaffianVectorTransform (SectionKernel.pfaffianSection (-sliceC₄ z / 48) (-sliceC₆ z / 864))
      (tateShift p q m 1) (tateBasis p q m 1) = traceSlice z := by
  intro p q m
  have hp : z 3 = m^2-3*p := by unfold m p sliceB₂; ring
  have hA : -sliceC₄ z / 48 = 2*m*q-3*p^2-z 1 := by
    unfold p q m sliceC₄ sliceB₂ sliceB₄
    ring
  have hB : -sliceC₆ z / 864 = q^2-p^3-(2*m*q-3*p^2-z 1)*p-z 0 := by
    unfold p q m sliceC₆ sliceB₂ sliceB₄ sliceB₆
    ring
  apply pfaffian_form_injective
  funext x
  rw [pfaffian_form_transform,tate_section,slice_form,hA,hB,Fin.sum_univ_five,hp,
    show z 2 = 2*q by unfold q; ring,show z 4 = 2*m by unfold m; ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tateBasis,tateShift,tateForm,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring


theorem slice_values [CharZero F] (z : N → F) :
    pfaffianInvariantEval (tracePolynomial 4) (traceSlice z) = 85120 * sliceC₄ z ∧
    pfaffianInvariantEval (tracePolynomial 6) (traceSlice z) = 13132800 * sliceC₆ z ∧
    pfaffianDiscriminant (traceSlice z) = 32 * sliceDiscriminant z := by
  let p := sliceB₂ z / 12
  let q := z 2 / 2
  let m := z 4 / 2
  have hg : (tateShift p q m 1).det = 1 := by rw [(tate_shift_det _ _ _ _).1,one_pow]
  have hh : (tateBasis p q m 1).det = 1 := by rw [(tate_shift_det _ _ _ _).2,one_pow]
  have h := trace_short_section (-sliceC₄ z / 48) (-sliceC₆ z / 864)
  rw [←slice_change z]
  refine ⟨?_,?_,?_⟩
  · rw [trace_polynomial_eval,trace_power_relative _ _ _ (hg.trans_ne one_ne_zero)
      (hh.trans_ne one_ne_zero) 4 (by decide),←trace_polynomial_eval,h.1,hg,hh]
    ring
  · rw [trace_polynomial_eval,trace_power_relative _ _ _ (hg.trans_ne one_ne_zero)
      (hh.trans_ne one_ne_zero) 6 (by decide),←trace_polynomial_eval,h.2,hg,hh]
    ring
  · rw [pfaffian_relative _ _ _ _ (hg.trans_ne one_ne_zero) (hh.trans_ne one_ne_zero),
      pfaffianSection_discriminant,hg,hh]
    linear_combination (1/54) * slice_relation z


theorem trace_slice_map {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (z : N → R) :
    (fun i => φ (traceSlice z i)) = traceSlice (fun i => φ (z i)) := by
  funext i
  fin_cases i <;> simp [traceSlice]

theorem slice_values_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R] (z : N → R) :
    pfaffianInvariantEval (tracePolynomial 4) (traceSlice z) = 85120 * sliceC₄ z ∧
    pfaffianInvariantEval (tracePolynomial 6) (traceSlice z) = 13132800 * sliceC₆ z ∧
    pfaffianDiscriminant (traceSlice z) = 32 * sliceDiscriminant z := by
  let φ := algebraMap R (FractionRing R)
  have h := slice_values (fun i => φ (z i))
  refine ⟨IsFractionRing.injective R (FractionRing R) ?_,IsFractionRing.injective R (FractionRing R) ?_,
    IsFractionRing.injective R (FractionRing R) ?_⟩
  · rw [pfaffianInvariantEval_map,trace_slice_map]
    simpa [sliceC₄,sliceB₂,sliceB₄,φ,map_ofNat] using h.1
  · rw [pfaffianInvariantEval_map,trace_slice_map]
    simpa [sliceC₆,sliceB₂,sliceB₄,sliceB₆,φ,map_ofNat] using h.2.1
  · rw [pfaffianDiscriminant_map,trace_slice_map]
    simpa [sliceDiscriminant,sliceB₂,sliceB₄,sliceB₆,sliceB₈,φ,map_ofNat] using h.2.2

end SelmerRank.HigherRecord
