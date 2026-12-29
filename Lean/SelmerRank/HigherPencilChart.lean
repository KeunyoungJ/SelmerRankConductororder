import SelmerRank.RepresentationMatrixSpan

/-! A nine-coordinate chart for symmetric matrices with a kernel
vector whose first coordinate is one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]

def pencilVector (x : Fin 9 → R) : Fin 3 → R := ![x 0,x 1,x 2]

def pencilBlock (x : Fin 9 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![x 3,x 4,x 5; x 4,x 6,x 7; x 5,x 7,x 8]

def pencilMatrix (x : Fin 9 → R) : Matrix (Fin 4) (Fin 4) R :=
  let s := pencilVector x
  let H := pencilBlock x
  let v := H *ᵥ s
  Matrix.of fun i j => Fin.cases (Fin.cases (s ⬝ᵥ v) (fun k => -v k) j)
    (fun k => Fin.cases (-v k) (fun l => H k l) j) i

theorem pencil_matrix_symm (x : Fin 9 → R) : (pencilMatrix x).IsSymm := by
  apply IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pencil_matrix_singular (x : Fin 9 → R) : (pencilMatrix x).det = 0 := by
  let v : Fin 4 → R := Matrix.vecCons 1 (pencilVector x)
  have hv : pencilMatrix x *ᵥ v = 0 := by
    funext i
    rw [mulVec,dotProduct,Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      change (pencilVector x ⬝ᵥ (pencilBlock x *ᵥ pencilVector x)) * 1 +
        ∑ j : Fin 3, -(pencilBlock x *ᵥ pencilVector x) j * pencilVector x j = 0
      rw [dotProduct_comm]
      simp only [dotProduct,mul_one,neg_mul,Finset.sum_neg_distrib]
      ring
    | succ i =>
      change -(pencilBlock x *ᵥ pencilVector x) i * 1 +
        ∑ j : Fin 3, pencilBlock x i j * pencilVector x j = 0
      rw [mulVec,dotProduct,mul_one,neg_add_cancel]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv
    (show v 0 ∈ nonZeroDivisors R from one_mem _)

theorem pencil_matrix_map {A : Type} [CommRing A] (f : R →+* A) (x : Fin 9 → R) :
    f.mapMatrix (pencilMatrix x) = pencilMatrix (f ∘ x) := by
  have hs : f ∘ pencilVector x = pencilVector (f ∘ x) := by
    funext i
    fin_cases i <;> rfl
  have hH : (pencilBlock x).map f = pencilBlock (f ∘ x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [pencilMatrix,dotProduct,f.map_mulVec,hH,hs]
  · exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (congrFun hs i)
  · exact congrFun (congrFun hH _) _


theorem pencil_matrix_inj {F : Type} [Field F] (x y : Fin 9 → F)
    (hx : (pencilBlock x).det ≠ 0) (h : pencilMatrix x = pencilMatrix y) : x = y := by
  have hb : pencilBlock x = pencilBlock y := by
    ext i j
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) F => M i.succ j.succ) h
  have hs : pencilVector x = pencilVector y := by
    apply Matrix.mulVec_injective_of_det_ne_zero hx
    rw [show pencilBlock x *ᵥ pencilVector y = pencilBlock y *ᵥ pencilVector y by rw [hb]]
    funext i
    exact neg_injective (congrArg (fun M : Matrix (Fin 4) (Fin 4) F => M i.succ 0) h)
  funext i
  fin_cases i
  · exact congrFun hs 0
  · exact congrFun hs 1
  · exact congrFun hs 2
  · exact congrArg (· 0 0) hb
  · exact congrArg (· 0 1) hb
  · exact congrArg (· 0 2) hb
  · exact congrArg (· 1 1) hb
  · exact congrArg (· 1 2) hb
  · exact congrArg (· 2 2) hb

end SelmerRank.HigherRecord
