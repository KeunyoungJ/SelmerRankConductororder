import SelmerRank.HigherPfaffianNodeTransport

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A quadratic kernel vector controls each column of the adjugate, even when the rank drops by more than one. -/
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

theorem node_adj_relation {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (u : ι → R) (hu : A *ᵥ u = 0) (i j k : ι) :
    u i * A.adjugate j k = u j * A.adjugate i k := by
  let B := 1 + vecMulVec u (Pi.single j 1)
  have hab : A * B = A := by simp [B,Matrix.mul_add,mul_vecMulVec,hu]
  have hb : B.det = 1 + u j := by
    unfold B
    rw [vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,single_one_dotProduct]
  have h : B * A.adjugate = B.det • A.adjugate := by
    calc
      B * A.adjugate = B * (A * B).adjugate := by rw [hab]
      _ = _ := by rw [adjugate_mul_distrib,← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
  rw [hb] at h
  unfold B at h
  rw [Matrix.add_mul,Matrix.one_mul,vecMulVec_mul,single_one_vecMul,add_smul,one_smul] at h
  exact add_left_cancel (congrFun (congrFun h i) k)

def nodeIndex (i j : N) : Fin 15 := (quadratic_find i j).choose

theorem node_index (u : N → F) (i j : N) : quadraticVec u (nodeIndex i j) = u i * u j :=
  quadratic_pair u i j _ (quadratic_find i j).choose_spec

def nodeColumn {R : Type} [CommRing R] (x : Fin 50 → R) (k : Fin 15) (r : N) (i : N) :=
  (pfaffianDiscriminantMatrix x).adjugate (nodeIndex i r) k

theorem node_column_scalar (x : Fin 50 → F) (k : Fin 15) (r : N) (u : N → F)
    (hu : pfaffianDiscriminantMatrix x *ᵥ quadraticVec u = 0) (hn : u ≠ 0) :
    ∃ c : F, nodeColumn x k r = c • u := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  change u a ≠ 0 at ha
  let s := (pfaffianDiscriminantMatrix x).adjugate (nodeIndex a a) k
  refine ⟨s * u r / (u a * u a), ?_⟩
  funext i
  have h := node_adj_relation _ _ hu (nodeIndex i r) (nodeIndex a a) k
  rw [node_index,node_index] at h
  change nodeColumn x k r i = _
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha ha)]
  unfold nodeColumn s
  linear_combination -h


theorem node_column_kernel [CharZero F] (x : Fin 50 → F)
    (hx : ∀ i ∈ nodeForbidden, x i = 0) (g h G H : M) (hg : g.det ≠ 0)
    (k : Fin 15) (r : N) :
    let y := pfaffianVectorTransform x g h
    pfaffianDiscriminantMatrix (pfaffianVectorTransform y G H) *ᵥ
      quadraticVec (G.adjugate *ᵥ nodeColumn y k r) = 0 := by
  intro y
  let u := g⁻¹ *ᵥ Pi.single 0 1
  have hu : g *ᵥ u = Pi.single 0 1 := by
    unfold u
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),one_mulVec]
  have hn : u ≠ 0 := by
    intro hz
    rw [hz,mulVec_zero] at hu
    exact (one_ne_zero : (1:F) ≠ 0) (by simpa using (congrFun hu 0).symm)
  have he : pfaffianDiscriminantMatrix y *ᵥ quadraticVec u = 0 :=
    node_source_kernel x hx g h u 1 (by rw [one_smul,hu])
  obtain ⟨c,hc⟩ := node_column_scalar y k r u he hn
  unfold y
  rw [pfaffianVectorTransform_mul]
  apply node_source_kernel x hx _ _ _ (c * G.det)
  rw [← show y = pfaffianVectorTransform x g h from rfl,hc,← mulVec_mulVec,
    mulVec_mulVec _ G G.adjugate, mul_adjugate,smul_mulVec,one_mulVec,mulVec_smul, mulVec_smul,hu,
    smul_smul,mul_comm G.det]


def nodeExpression {R : Type} [CommRing R] (x : Fin 50 → R) (G H : Matrix N N R)
    (k : Fin 15) (r : N) : Fin 15 → R :=
  let w := G.adjugate *ᵥ nodeColumn x k r
  pfaffianDiscriminantMatrix (pfaffianActionMatrix G H *ᵥ x) *ᵥ
    fun i => w (pfaffianQuadraticMonomial i).1 * w (pfaffianQuadraticMonomial i).2

theorem node_column_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (x : Fin 50 → R) (k : Fin 15) (r : N) :
    f ∘ nodeColumn x k r = nodeColumn (f ∘ x) k r := by
  funext i
  unfold nodeColumn
  rw [show f ∘ x = fun i => f (x i) from rfl, pfaffianDiscriminantMatrix_map]
  exact congrFun (congrFun (f.map_adjugate (pfaffianDiscriminantMatrix x)) (nodeIndex i r)) k

theorem node_expression_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (x : Fin 50 → R) (G H : Matrix N N R) (k : Fin 15) (r : N) :
    f ∘ nodeExpression x G H k r = nodeExpression (f ∘ x) (G.map f) (H.map f) k r := by
  have hw : f ∘ (G.adjugate *ᵥ nodeColumn x k r) =
      (G.map f).adjugate *ᵥ nodeColumn (f ∘ x) k r := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, ← node_column_map f]
    exact congrFun (congrArg (· *ᵥ (f ∘ nodeColumn x k r)) (f.map_adjugate G)) i
  funext i
  unfold nodeExpression
  rw [Function.comp_apply,RingHom.map_mulVec,←pfaffianDiscriminantMatrix_map,
    pfaffianActionVector_map]
  apply congrArg (fun z => (_ *ᵥ z) i)
  funext j
  rw [Function.comp_apply,map_mul]
  exact congrArg₂ (· * ·) (congrFun hw _) (congrFun hw _)

end SelmerRank.HigherRecord
