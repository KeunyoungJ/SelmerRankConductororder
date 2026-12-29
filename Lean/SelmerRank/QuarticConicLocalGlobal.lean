import SelmerRank.QuarticConicBasis
import SelmerRank.ConicPolarMatrix

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup NumberField
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]

theorem matrix_fixed_descends {m n : ℕ} (B : Matrix (Fin m) (Fin n) (AlgebraicClosure K))
    (h : ∀ σ : GaloisAut K, B.map σ.toRingHom = B) :
    ∃ C : Matrix (Fin m) (Fin n) K, C.map (algebraMap K _) = B := by
  have he (i : Fin m) (j : Fin n) : ∃ x : K, algebraMap K _ x=B i j :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ =>
      congrArg (fun A : Matrix (Fin m) (Fin n) (AlgebraicClosure K)=>A i j) (h σ)
  choose C hC using he
  exact ⟨Matrix.of C,Matrix.ext fun i j=>hC i j⟩

/-- Hasse--Minkowski, restricted to three variables and the isotropy
direction. Voight, Quaternion Algebras (Springer, 2021), Thm 14.6.9.
The two collections of places are the project's actual completions. -/
def HasseMinkowskiTernaryInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ Q : Matrix (Fin 3) (Fin 3) K, Q.transpose=Q → Q.det≠0 →
    (∀ v : FinitePrime K, ∃ x : Fin 3→v.adicCompletion K, x≠0 ∧
      dotProduct x (Q.map (algebraMap K _) *ᵥ x)=0) →
    (∀ v : InfinitePlace K, ∃ x : Fin 3→v.Completion, x≠0 ∧
      dotProduct x (Q.map (algebraMap K _) *ᵥ x)=0) →
    ∃ x : Fin 3→K, x≠0 ∧ dotProduct x (Q *ᵥ x)=0

namespace QuarticDescent
variable [NumberField K] (p : Pair K)
local notation "W" => shortCurve p
local notation "Kbar" => AlgebraicClosure K

def geometricPolar {c : TorsionCocycle W 2} (B : ConicBasis p c) : Matrix (Fin 3) (Fin 3) Kbar :=
  B.B.transpose * traceZeroPolarMatrix * B.B

omit [CharZero K] in
theorem geometricPolar_fixed {c : TorsionCocycle W 2} (B : ConicBasis p c) (σ : GaloisAut K) :
    (geometricPolar p B).map σ.toRingHom = geometricPolar p B := by
  ext i j
  change σ ((geometricPolar p B) i j) = geometricPolar p B i j
  unfold geometricPolar
  rw [traceZeroPolar_sum]
  change σ.toRingHom (traceZeroPolar (fun a=>B.B a i) (fun a=>B.B a j)) = _
  rw [traceZeroPolar_mat_map,←adjoint3_polar (projectiveCocycle p c σ)]
  change traceZeroPolar (adjoint3 (projectiveCocycle p c σ) (fun a=>σ (B.B a i)))
    (adjoint3 (projectiveCocycle p c σ) (fun a=>σ (B.B a j))) = _
  rw [B.fixed,B.fixed]

def descendedPolar {c : TorsionCocycle W 2} (B : ConicBasis p c) : Matrix (Fin 3) (Fin 3) K :=
  (matrix_fixed_descends _ (geometricPolar_fixed p B)).choose

theorem descendedPolar_spec {c : TorsionCocycle W 2} (B : ConicBasis p c) :
    (descendedPolar p B).map (algebraMap K Kbar)=geometricPolar p B :=
  (matrix_fixed_descends _ (geometricPolar_fixed p B)).choose_spec

theorem descendedPolar_nonsing {c : TorsionCocycle W 2} (B : ConicBasis p c) : (descendedPolar p B).det≠0 := by
  intro h
  have he := congrArg (algebraMap K Kbar) h
  rw [RingHom.map_det,map_zero] at he
  change ((descendedPolar p B).map (algebraMap K Kbar)).det=0 at he
  rw [descendedPolar_spec,geometricPolar,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    traceZeroPolarMatrix_det] at he
  exact (mul_ne_zero (mul_ne_zero B.nonsing (by norm_num)) B.nonsing) he

theorem descendedPolar_symm {c : TorsionCocycle W 2} (B : ConicBasis p c) : (descendedPolar p B).transpose=descendedPolar p B := by
  apply Matrix.ext
  intro i j
  apply (algebraMap K Kbar).injective
  change ((descendedPolar p B).map (algebraMap K Kbar)) j i =
    ((descendedPolar p B).map (algebraMap K Kbar)) i j
  rw [descendedPolar_spec,geometricPolar,traceZeroPolar_sum,traceZeroPolar_sum]
  unfold traceZeroPolar
  ring

section Local
variable {M : Type} [Field M] [CharZero M] [Algebra K M]
local notation "N" => AlgebraicClosure M

def localBasisMatrix {c : TorsionCocycle W 2} (B : ConicBasis p c) (i : Kbar →ₐ[K] N) (g : PGL(Fin 2,N)) : Matrix (Fin 3) (Fin 3) N :=
  Matrix.of fun a j=>adjoint3 g (fun k=>i (B.B k j)) a

omit [CharZero K] [CharZero M] in
theorem localBasisMatrix_nonsing {c : TorsionCocycle W 2} (B : ConicBasis p c) (i : Kbar →ₐ[K] N) (g : PGL(Fin 2,N)) :
    (localBasisMatrix (M:=M) p B i g).det≠0 := by
  have h : (B.B.map i.toRingHom).det≠0 := by
    intro he
    apply B.nonsing
    apply i.injective
    rw [map_zero]
    exact (i.toRingHom.map_det B.B).trans he
  exact adjoint3_matrix_det_ne_zero g (B.B.map i.toRingHom) h

omit [CharZero K] [CharZero M] in
theorem localBasisMatrix_fixed {c : TorsionCocycle W 2} (B : ConicBasis p c) (i : Kbar →ₐ[K] N) (g : PGL(Fin 2,N))
    (hg : ∀ σ : GaloisAut M, g⁻¹*ProjGenLinGroup.map σ.toRingHom g =
      ProjGenLinGroup.map i.toRingHom (projectiveCocycle p c (restriction i σ)))
    (σ : GaloisAut M) :
    (localBasisMatrix (M:=M) p B i g).map σ.toRingHom=localBasisMatrix (M:=M) p B i g := by
  have he : ProjGenLinGroup.map σ.toRingHom g =
      g*ProjGenLinGroup.map i.toRingHom (projectiveCocycle p c (restriction i σ)) := by rw [←hg σ,mul_inv_cancel_left]
  have hcol (j : Fin 3) :
      (fun a=>σ (adjoint3 g (fun k=>i (B.B k j)) a))=adjoint3 g (fun k=>i (B.B k j)) := by
    have h := adjoint3_map σ.toRingHom g (fun k=>i (B.B k j))
    change (fun a=>σ (adjoint3 g (fun k=>i (B.B k j)) a)) = _ at h
    rw [he,adjoint3_mul] at h
    rw [h]
    congr 1
    have hi := adjoint3_map i.toRingHom (projectiveCocycle p c (restriction i σ))
      (fun k=>restriction i σ (B.B k j))
    rw [B.fixed j (restriction i σ)] at hi
    exact (by congr 1; funext k; exact (restriction_commutes i σ (B.B k j)).symm :
      adjoint3 (ProjGenLinGroup.map i.toRingHom (projectiveCocycle p c (restriction i σ)))
        (fun k=>σ (i (B.B k j))) = _).trans hi.symm
  ext a j
  exact congrFun (hcol j) a

omit [CharZero K] [CharZero M] in
theorem localPolar_spec {c : TorsionCocycle W 2} (B : ConicBasis p c) (i : Kbar →ₐ[K] N) (g : PGL(Fin 2,N)) :
    (localBasisMatrix (M:=M) p B i g).transpose * traceZeroPolarMatrix *
      localBasisMatrix (M:=M) p B i g = (geometricPolar p B).map i.toRingHom := by
  ext a b
  rw [traceZeroPolar_sum]
  change traceZeroPolar (adjoint3 g (fun k=>i (B.B k a))) (adjoint3 g (fun k=>i (B.B k b))) =
    i (geometricPolar p B a b)
  rw [adjoint3_polar,geometricPolar,traceZeroPolar_sum]
  exact (traceZeroPolar_mat_map i.toRingHom _ _).symm

theorem localPolar_isotropic {c : TorsionCocycle W 2} (B : ConicBasis p c) (i : Kbar →ₐ[K] N) (g : PGL(Fin 2,N))
    (hg : ∀ σ : GaloisAut M, g⁻¹*ProjGenLinGroup.map σ.toRingHom g =
      ProjGenLinGroup.map i.toRingHom (projectiveCocycle p c (restriction i σ))) :
    ∃ x : Fin 3→M, x≠0 ∧ dotProduct x ((descendedPolar p B).map (algebraMap K M) *ᵥ x)=0 := by
  obtain ⟨C,hC⟩ := matrix_fixed_descends (localBasisMatrix (M:=M) p B i g) (localBasisMatrix_fixed p B i g hg)
  have hd : C.det≠0 := by
    intro he
    apply localBasisMatrix_nonsing p B i g
    rw [←hC,←show algebraMap M N C.det=(C.map (algebraMap M N)).det from (algebraMap M N).map_det C,he,map_zero]
  have hform : C.transpose * traceZeroPolarMatrix * C=(descendedPolar p B).map (algebraMap K M) := by
    apply Matrix.ext
    intro a b
    apply (algebraMap M N).injective
    have h := localPolar_spec p B i g
    rw [←hC,←descendedPolar_spec] at h
    have hl : (C.transpose * traceZeroPolarMatrix * C).map (algebraMap M N) =
      (C.map (algebraMap M N)).transpose * traceZeroPolarMatrix * C.map (algebraMap M N) := by
      simp [Matrix.map_mul,Matrix.transpose_map,traceZeroPolarMatrix_map]
    have hr : ((descendedPolar p B).map (algebraMap K M)).map (algebraMap M N) =
      ((descendedPolar p B).map (algebraMap K Kbar)).map i.toRingHom := by
      ext a b
      change algebraMap M N (algebraMap K M ((descendedPolar p B) a b)) =
        i (algebraMap K Kbar ((descendedPolar p B) a b))
      rw [i.commutes,IsScalarTower.algebraMap_apply K M N]
    exact congrArg (fun A : Matrix (Fin 3) (Fin 3) N => A a b) (hl.trans (h.trans hr.symm))
  let y : Fin 3→M := ![0,1,0]
  have hy : y≠0 := fun he=>one_ne_zero (congrFun he 1)
  obtain ⟨x,hx⟩ := ((Matrix.mulVec_surjective_iff_isUnit).mpr ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hd))) y
  refine ⟨x,fun h=>hy (by rw [←hx,h,mulVec_zero]),?_⟩
  rw [←hform,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,hx,
    dotProduct_comm (traceZeroPolarMatrix *ᵥ y) y,traceZeroPolar_matrix,traceZeroPolar_self]
  simp [traceZeroQ,y]

end Local

theorem globalPolar_isotropic {c : TorsionCocycle W 2} (B : ConicBasis p c) (hm : HasseMinkowskiTernaryInput K)
    (hc : cocycleClass c ∈ selmerSubgroup W 2) :
    ∃ x : Fin 3→K, x≠0 ∧ dotProduct x (descendedPolar p B *ᵥ x)=0 := by
  apply hm _ (descendedPolar_symm p B) (descendedPolar_nonsing p B)
  · intro v
    let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    obtain ⟨g,hg⟩ := local_split p (finitePlaceEmbedding v) c (hc.1 v)
    exact localPolar_isotropic p B (finitePlaceEmbedding v) g hg
  · intro v
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    obtain ⟨g,hg⟩ := local_split p (infinitePlaceEmbedding v) c (hc.2 v)
    exact localPolar_isotropic p B (infinitePlaceEmbedding v) g hg

end QuarticDescent
end SelmerRank
