import SelmerRank.QuarticConicLocalGlobal
import SelmerRank.TraceZeroSimultaneous

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "W" => shortCurve p
local notation "Kbar" => AlgebraicClosure K
local notation "baseMap" => algebraMap K Kbar

def liftConicVector {c : TorsionCocycle W 2} (B : ConicBasis p c) (x : Fin 3→K) : Fin 3→Kbar :=
  B.B *ᵥ (fun i=>baseMap (x i))

theorem liftConicVector_fixed {c : TorsionCocycle W 2} (B : ConicBasis p c) (x : Fin 3→K)
    (σ : GaloisAut K) :
    adjoint3 (projectiveCocycle p c σ) (fun a=>σ (liftConicVector p B x a))=liftConicVector p B x := by
  have h : (fun a=>σ (liftConicVector p B x a)) =
      (B.B.map σ.toRingHom) *ᵥ (fun i=>baseMap (x i)) := by
    unfold liftConicVector
    funext a
    simp [Matrix.mulVec,dotProduct,map_sum,map_mul,σ.commutes]
  rw [h,adjoint3_mulVec]
  have he : Matrix.of (fun a k=>adjoint3 (projectiveCocycle p c σ)
      (fun b=>(B.B.map σ.toRingHom) b k) a)=B.B := by
    ext a k
    exact congrFun (B.fixed k σ) a
  rw [he]
  rfl

theorem liftConicVector_polar {c : TorsionCocycle W 2} (B : ConicBasis p c) (x y : Fin 3→K) :
    traceZeroPolar (liftConicVector p B x) (liftConicVector p B y) =
      baseMap (dotProduct x (descendedPolar p B *ᵥ y)) := by
  rw [←traceZeroPolar_matrix,liftConicVector,liftConicVector]
  rw [show (B.B *ᵥ (fun i=>baseMap (x i))) ⬝ᵥ (traceZeroPolarMatrix *ᵥ (B.B *ᵥ (fun i=>baseMap (y i)))) =
      (fun i=>baseMap (x i)) ⬝ᵥ ((geometricPolar p B) *ᵥ (fun i=>baseMap (y i))) from by
    unfold geometricPolar
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]]
  rw [←descendedPolar_spec]
  simp [Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem descendedPolar_pair {c : TorsionCocycle W 2} (B : ConicBasis p c) (x : Fin 3→K)
    (hx : x≠0) : ∃ y : Fin 3→K, dotProduct x (descendedPolar p B *ᵥ y)≠0 := by
  let Q := descendedPolar p B
  have hQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr
    (isUnit_iff_ne_zero.mpr (descendedPolar_nonsing p B))
  have h : ∃ i, x i≠0 := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := h
  obtain ⟨y,hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hQ) (Pi.single i 1)
  refine ⟨y,?_⟩
  change x ⬝ᵥ Q *ᵥ y ≠ 0
  rw [hy]
  simpa [dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using hi

theorem descendedPolar_two_isotropic {c : TorsionCocycle W 2} (B : ConicBasis p c)
    (hx : ∃ x : Fin 3→K,x≠0 ∧ dotProduct x (descendedPolar p B *ᵥ x)=0) :
    ∃ x y : Fin 3→K, dotProduct x (descendedPolar p B *ᵥ x)=0 ∧
      dotProduct y (descendedPolar p B *ᵥ y)=0 ∧
      dotProduct x (descendedPolar p B *ᵥ y)≠0 := by
  obtain ⟨x,hx,hxx⟩ := hx
  obtain ⟨y,hxy⟩ := descendedPolar_pair p B x hx
  let Q := descendedPolar p B
  let P := fun x y : Fin 3→K=>dotProduct x (Q *ᵥ y)
  have hsym (x y : Fin 3→K) : P x y=P y x := by
    unfold P
    rw [←Matrix.dotProduct_transpose_mulVec Q y x,descendedPolar_symm]
  have had (x y z : Fin 3→K) : P x (y+z)=P x y+P x z := by
    simp [P,Matrix.mulVec_add,dotProduct_add]
  have hsmul (x y : Fin 3→K) (a : K) : P x (a • y)=a*P x y := by
    simp [P,Matrix.mulVec_smul,dotProduct_smul]
  let t := P y y/(2*P x y)
  let z := y+(-t) • x
  have hxx' : P x x=0 := hxx
  have hxy' : P x y≠0 := hxy
  refine ⟨x,z,hxx,?_,?_⟩
  · change P z z=0
    unfold z
    have hsmul' (x y : Fin 3→K) (a : K) : P (a • x) y = a*P x y := by
      rw [hsym,hsmul,hsym y x]
    rw [had,hsym (y+(-t) • x) y,hsym (y+(-t) • x) ((-t) • x),had,had]
    simp only [hsmul,hsmul',hxx',mul_zero,add_zero]
    rw [hsym y x]
    unfold t
    field_simp
    ring
  · change P x z≠0
    unfold z
    rw [had,hsmul,hxx',mul_zero,add_zero]
    exact hxy'

theorem selmerSplit_of_hasseMinkowski (hm : HasseMinkowskiTernaryInput K) : SelmerSplit p := by
  intro c hc
  obtain ⟨B⟩ := conicBasis_nonempty p c
  obtain ⟨x,y,hx,hy,hxy⟩ := descendedPolar_two_isotropic p B (globalPolar_isotropic p B hm hc)
  let a := liftConicVector p B x
  let b := liftConicVector p B y
  have ha : traceZeroQ a=0 := by
    have h := liftConicVector_polar p B x x
    rw [hx,map_zero] at h
    change traceZeroPolar a a=0 at h
    rw [traceZeroPolar_self,mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  have hb : traceZeroQ b=0 := by
    have h := liftConicVector_polar p B y y
    rw [hy,map_zero] at h
    change traceZeroPolar b b=0 at h
    rw [traceZeroPolar_self,mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  let s := traceZeroPolar a b
  have hs : s≠0 := (liftConicVector_polar p B x y).trans_ne ((map_ne_zero baseMap).mpr hxy)
  have hsfix (σ : GaloisAut K) : σ s=s := by
    rw [show s=baseMap (dotProduct x (descendedPolar p B *ᵥ y)) from liftConicVector_polar p B x y,σ.commutes]
  obtain ⟨g,hga,hgb⟩ := traceZero_simultaneous a b ha hb hs
  refine ⟨g⁻¹,(realizes_iff p c _).mpr fun σ=>?_⟩
  let γ := ProjGenLinGroup.map (n:=Fin 2) σ.toRingHom
  let d := projectiveCocycle p c σ
  let t := g⁻¹*d*γ g
  have hfixa : projectiveAdjoint d ((traceZeroMatrix a).map σ.toRingHom)=traceZeroMatrix a := by
    rw [traceZeroMatrix_map,←adjoint3_matrix]
    exact congrArg traceZeroMatrix (liftConicVector_fixed p B x σ)
  have hfixb : projectiveAdjoint d ((traceZeroMatrix b).map σ.toRingHom)=traceZeroMatrix b := by
    rw [traceZeroMatrix_map,←adjoint3_matrix]
    exact congrArg traceZeroMatrix (liftConicVector_fixed p B y σ)
  have hU : (upperNilpotent s).map σ.toRingHom=upperNilpotent s := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperNilpotent,hsfix σ]
  have hL : (lowerNilpotent (F:=Kbar)).map σ.toRingHom=lowerNilpotent := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerNilpotent]
  have h1 : projectiveAdjoint t (upperNilpotent s)=upperNilpotent s := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) Kbar=>A.map σ.toRingHom) hga
    rw [projectiveAdjoint_map,hU] at h
    change projectiveAdjoint (γ g) (upperNilpotent s)=_ at h
    dsimp [t]
    rw [projectiveAdjoint_mul,projectiveAdjoint_mul,h,hfixa,←hga,←projectiveAdjoint_mul,inv_mul_cancel,projectiveAdjoint_one]
  have h2 : projectiveAdjoint t lowerNilpotent=lowerNilpotent := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) Kbar=>A.map σ.toRingHom) hgb
    rw [projectiveAdjoint_map,hL] at h
    change projectiveAdjoint (γ g) lowerNilpotent=_ at h
    dsimp [t]
    rw [projectiveAdjoint_mul,projectiveAdjoint_mul,h,hfixb,←hgb,←projectiveAdjoint_mul,inv_mul_cancel,projectiveAdjoint_one]
  have ht : t=1 := projectiveAdjoint_twoNilpotents t s hs h1 h2
  change (g⁻¹)⁻¹*γ g⁻¹=d
  rw [inv_inv,map_inv]
  have he : d=g*(γ g)⁻¹ := by
    calc
      d=g*t*(γ g)⁻¹ := by dsimp [t]; group
      _=g*(γ g)⁻¹ := by rw [ht,mul_one]
  exact he.symm

end SelmerRank.QuarticDescent
