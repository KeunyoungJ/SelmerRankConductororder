import SelmerRank.HigherPfaffianSliceJet

/-! A transverse family of marked singular models. The dummy coordinate
is retained only for the injectivity test on the polynomial path. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Polynomial TrivSqZeroExt Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) R

def nodeBase : Fin 50 → R :=
  ![0,0,0,0,0,0,0,0,0,1,
    0,1,0,0,0,0,0,0,0,0,
    0,0,0,0,1,0,0,0,0,0,
    0,0,1,0,0,0,0,0,0,0,
    0,0,0,0,0,0,1,0,0,0]

def nodeLeft (d : Fin 50 → R) : M :=
  !![0,0,0,0,0;d 1,0,0,0,0;d 4,0,0,0,0;
    d 2-d 40,0,0,0,0;d 6-d 30,0,0,0,0]

def nodeRight (d : Fin 50 → R) : M :=
  !![0,0,0,0,0;0,0,0,0,0;-d 20,d 10,0,0,0;
    d 3,d 30,d 8,0,0;-d 40,-d 5,-d 7,0,0]

def nodeDirection (d : Fin 50 → R) : Fin 50 → R :=
  d - nodeTangent nodeBase (nodeLeft d) (nodeRight d)

def nodeForbidden : Finset (Fin 50) := {0,1,2,3,4,5,6,7,8,10,20,30,40}

theorem node_direction_zero (d : Fin 50 → R) (hd : d 0 = 0) (i : Fin 50)
    (hi : i ∈ nodeForbidden) : nodeDirection d i = 0 := by
  simp only [nodeForbidden,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [nodeDirection,nodeTangent,nodeBase,nodeLeft,nodeRight,pfaffianTorusIndex,
      pfaffianIndexPair,pfaffianCoordinateMatrices,pfaffianCoordinateEntry,
      matrixSpanTangent,Fin.sum_univ_five,hd]

theorem node_base_zero (i : Fin 50) (hi : i ∈ nodeForbidden) : (nodeBase : Fin 50 → R) i = 0 := by
  simp only [nodeForbidden,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl


def nodeDelta (i : Fin 50) : SliceRing ℤ :=
  if i = 0 then 0 else MvPolynomial.X i - MvPolynomial.C (nodeBase i)

def nodeSource (i : Fin 50) : (SliceRing ℤ)[X] :=
  C (MvPolynomial.C (nodeBase i)) + X * C (nodeDirection nodeDelta i)

def nodeFamily : Fin 50 → (SliceRing ℤ)[X] :=
  pfaffianActionMatrix (slicePerturbation (nodeLeft nodeDelta))
    (slicePerturbation (nodeRight nodeDelta)) *ᵥ nodeSource

def nodeTest (i : Fin 50) : (SliceRing ℤ)[X] :=
  if i = 0 then sliceLine nodeBase i else nodeFamily i

theorem node_source_zero (i : Fin 50) (hi : i ∈ nodeForbidden) : nodeSource i = 0 := by
  rw [nodeSource,node_base_zero _ hi,node_direction_zero _ (by simp [nodeDelta]) _ hi]
  simp

theorem node_test_jet (i : Fin 50) :
    sliceJet (SliceRing ℤ) (nodeTest i) = sliceJet (SliceRing ℤ) (sliceLine nodeBase i) := by
  by_cases hi : i = 0
  · simp [nodeTest,hi]
  let A := SliceRing ℤ
  let b := nodeDirection nodeDelta
  let a : Fin 50 → A := MvPolynomial.C ∘ (nodeBase : Fin 50 → ℤ)
  have ha : a = (nodeBase : Fin 50 → A) := by
    funext j
    fin_cases j <;> simp [a,nodeBase]
  have hv : sliceJet A ∘ nodeSource = (fun j => inl (a j)) + (fun j => inr (b j)) := by
    funext j
    simp only [nodeSource,a,b,slice_jet_X,slice_jet_C,Function.comp_apply,Pi.add_apply,
      map_add,map_mul,inr_mul_inl]
    change _ + inr (1 * nodeDirection nodeDelta j) = _
    rw [one_mul]
  have h := node_action_jet a b (nodeLeft nodeDelta) (nodeRight nodeDelta) i
  rw [nodeTest,ite_eq_right hi,nodeFamily,RingHom.map_mulVec,pfaffianActionMatrix_map,
    slice_perturbation_jet,slice_perturbation_jet,hv]
  apply TrivSqZeroExt.ext
  · rw [h.1]
    simp [a,sliceLine,slice_jet_X,slice_jet_C]
  · rw [h.2,ha]
    simp [b,nodeDirection,nodeDelta,hi,sliceLine,slice_jet_X,slice_jet_C]

theorem node_test_injective : Function.Injective (sliceEval nodeTest) :=
  (injective_iff_map_eq_zero _).mpr (slice_line_zero nodeBase nodeTest node_test_jet)

end SelmerRank.HigherRecord
