import SelmerRank.HigherPfaffianTraceSlice

/-! An integral right inverse up to the factor five for the linearization at the zero parameter of the five-coordinate slice. -/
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

variable {R : Type} [CommRing R]

def traceLiftLeft (y : Fin 50 → R) : Matrix N N R :=
  !![(5) * y 9,
    (5) * y 19 + (-5) * y 28 + (5) * y 36 + (5) * y 37 + (-10) * y 43 + (10) * y 45,
    (5) * y 29 + (-5) * y 38 + (5) * y 46 + (5) * y 47,
    (5) * y 39 + (-5) * y 48,
    (5) * y 49;
    (-5) * y 7,
    (-5) * y 17 + (-5) * y 23 + (5) * y 25 + (5) * y 32 + (-5) * y 34,
    (3) * y 18 + (2) * y 26 + (-3) * y 27 + y 33 - y 35 + y 42 - y 44,
    (5) * y 36 + (-5) * y 43 + (5) * y 45,
    (5) * y 46;
    (5) * y 5,
    (-5) * y 8 + (5) * y 13 + (-5) * y 22 + (5) * y 24,
    (-5) * y 16 + (-5) * y 17 + (-5) * y 23 + (10) * y 25 + (5) * y 32 + (-5) * y 34,
    (2) * y 18 + (-2) * y 26 + (-2) * y 27 + (4) * y 33 + y 35 - y 42 + y 44,
    (5) * y 45;
    (5) * y 4,
    (-5) * y 6 + (-5) * y 7 + (5) * y 14,
    (-5) * y 8 + (5) * y 24,
    (-5) * y 16 + (-5) * y 17 + (-10) * y 23 + (10) * y 25 + (10) * y 32 + (-5) * y 34,
    y 18 - y 26 - y 27 + (2) * y 33 + (-2) * y 35 + (2) * y 42 + (3) * y 44;
    (5) * y 1,
    (-5) * y 3 + (5) * y 5 + (5) * y 11,
    (5) * y 21,
    (-10) * y 8 + (-5) * y 22 + (5) * y 24 + (5) * y 31,
    (-5) * y 16 + (-5) * y 17 + (-15) * y 23 + (15) * y 25 + (10) * y 32 + (-10) * y 34 + (5) * y 41]

def traceLiftRight (y : Fin 50 → R) : Matrix N N R :=
  !![(5) * y 16 + (5) * y 17 + (10) * y 23 + (-10) * y 25 + (-5) * y 32 + (5) * y 34,
    -y 18 + y 26 + y 27 + (-2) * y 33 + (2) * y 35 + (-2) * y 42 + (2) * y 44,
    (5) * y 28,
    (-5) * y 46 + (-5) * y 47,
    (-5) * y 48;
    (5) * y 8 + (5) * y 22 + (-5) * y 24,
    (5) * y 16 + (5) * y 17 + (5) * y 23 + (-5) * y 25 + (-5) * y 32 + (5) * y 34,
    (3) * y 18 + (2) * y 26 + (2) * y 27 + y 33 - y 35 + y 42 - y 44,
    (5) * y 28 + (-5) * y 36 + (-5) * y 37 + (5) * y 43 + (-5) * y 45,
    (-5) * y 38;
    (-5) * y 6 + (-5) * y 7 + (-5) * y 12 + (5) * y 14,
    (-5) * y 8 + (5) * y 13 + (-5) * y 15 + (-5) * y 22 + (5) * y 24,
    (5) * y 23 + (-5) * y 25 + (-5) * y 32 + (5) * y 34,
    -y 18 + y 26 + y 27 + (-2) * y 33 + (2) * y 35 + (3) * y 42 + (-3) * y 44,
    (5) * y 43 + (-5) * y 45;
    (5) * y 3 + (-5) * y 5,
    (5) * y 6 + (5) * y 7,
    (5) * y 8,
    0,
    (-2) * y 18 + (2) * y 26 + (2) * y 27 + y 33 - y 35 + y 42 - y 44;
    (-5) * y 2 + (5) * y 4,
    0,
    0,
    0,
    0]

def traceLiftSlice (y : Fin 50 → R) : N → R :=
  ![(5) * y 0,
    (-5) * y 2 + (5) * y 4 + (5) * y 10,
    (5) * y 3 + (-5) * y 5 + (5) * y 20,
    (-10) * y 6 + (-10) * y 7 + (-5) * y 12 + (5) * y 14 + (5) * y 30,
    (5) * y 8 + (-5) * y 13 + (5) * y 15 + (5) * y 22 + (-5) * y 24 + (5) * y 40]

def traceSliceIncrement (z : N → R) : Fin 50 → R := traceSlice z - traceSlice 0

theorem trace_lift_identity (y : Fin 50 → R) (i : Fin 50) :
    let p := pfaffianTorusIndex i
    matrixSpanTangent (pfaffianCoordinateMatrices (traceSlice 0)) (traceLiftLeft y) (traceLiftRight y)
      p.1 p.2.1 p.2.2 + traceSliceIncrement (traceLiftSlice y) i = 5 * y i := by
  fin_cases i <;>
    norm_num [matrixSpanTangent,traceSliceIncrement,traceSlice,traceLiftLeft,traceLiftRight,
      traceLiftSlice,pfaffianTorusIndex,pfaffianIndexPair,pfaffianCoordinateEntry,
      pfaffianCoordinateMatrices,Fin.sum_univ_five] <;> ring

end SelmerRank.HigherRecord
