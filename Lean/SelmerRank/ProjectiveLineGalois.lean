import SelmerRank.ProjectiveLineFaithful
import SelmerRank.GaloisPoints

set_option autoImplicit false
noncomputable section
open Matrix Filter
open scoped Classical MatrixGroups Topology

namespace SelmerRank
variable {K : Type} [Field K]
local notation "L" => AlgebraicClosure K

def projectiveLineGaloisLinear (σ : GaloisAut K) :
    (Fin 2→L) →ₛₗ[σ.toRingHom] (Fin 2→L) where
  toFun v i := σ (v i)
  map_add' v w := by funext i; exact map_add σ _ _
  map_smul' a v := by funext i; exact map_mul σ _ _

theorem projectiveLineGaloisLinear_injective (σ : GaloisAut K) :
    Function.Injective (projectiveLineGaloisLinear σ) :=
  fun _ _ h=>funext fun i=>σ.injective (congrFun h i)

def projectiveLineGaloisMap (σ : GaloisAut K) : ProjectiveLinePoint L → ProjectiveLinePoint L :=
  Projectivization.map (projectiveLineGaloisLinear σ) (projectiveLineGaloisLinear_injective σ)

theorem projectiveLineGaloisMap_mk (σ : GaloisAut K) (v : Fin 2→L) (hv : v≠0) :
    projectiveLineGaloisMap σ (Projectivization.mk L v hv)=
      Projectivization.mk L (fun i=>σ (v i)) (fun h=>hv
        (funext fun i=>σ.injective ((congrFun h i).trans (map_zero σ).symm))) := rfl

theorem projectiveLineGaloisMap_one (p : ProjectiveLinePoint L) :
    projectiveLineGaloisMap (1:GaloisAut K) p=p := by
  rw [← p.mk_rep,projectiveLineGaloisMap_mk]
  rfl

theorem projectiveLineGaloisMap_mul (σ τ : GaloisAut K) (p : ProjectiveLinePoint L) :
    projectiveLineGaloisMap (σ*τ) p=projectiveLineGaloisMap σ (projectiveLineGaloisMap τ p) := by
  rw [← p.mk_rep,projectiveLineGaloisMap_mk,projectiveLineGaloisMap_mk,projectiveLineGaloisMap_mk]
  rfl

def projectiveLineGaloisEquiv (σ : GaloisAut K) : ProjectiveLinePoint L ≃ ProjectiveLinePoint L where
  toFun := projectiveLineGaloisMap σ
  invFun := projectiveLineGaloisMap σ⁻¹
  left_inv p := by rw [← projectiveLineGaloisMap_mul,inv_mul_cancel,projectiveLineGaloisMap_one]
  right_inv p := by rw [← projectiveLineGaloisMap_mul,mul_inv_cancel,projectiveLineGaloisMap_one]

theorem projectiveLineGaloisMap_GLMap (σ : GaloisAut K) (g : GL (Fin 2) L) (p : ProjectiveLinePoint L) :
    projectiveLineGaloisMap σ (projectiveLineGLMap g p)=
      projectiveLineGLMap (GeneralLinearGroup.map σ.toRingHom g) (projectiveLineGaloisMap σ p) := by
  rw [← p.mk_rep,projectiveLineGLMap_mk,projectiveLineGaloisMap_mk,
    projectiveLineGaloisMap_mk,projectiveLineGLMap_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul]
  funext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,GeneralLinearGroup.map_apply,map_mul,map_add]

theorem projectiveLineGaloisMap_infinity (σ : GaloisAut K) :
    projectiveLineGaloisMap σ (projectiveInfinity L)=projectiveInfinity L := by
  rw [projectiveInfinity,projectiveLineGaloisMap_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul]
  funext i
  fin_cases i <;> simp

theorem projectiveLineGaloisMap_affine (σ : GaloisAut K) (x : L) :
    projectiveLineGaloisMap σ (projectiveAffine x)=projectiveAffine (σ x) := by
  rw [projectiveAffine,projectiveAffine,projectiveLineGaloisMap_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul]
  funext i
  fin_cases i <;> simp

theorem galoisEval_locallyConstant (x : L) : IsLocallyConstant (fun σ : GaloisAut K=>σ x) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  let U : Set (GaloisAut K) := (fun τ=>σ⁻¹*τ) ⁻¹' (MulAction.stabilizer (GaloisAut K) x)
  refine ⟨U,(stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id),by simp [U],?_⟩
  intro τ hτ
  have he : (σ⁻¹*τ) x=x := hτ
  simpa using congrArg σ he

theorem projectiveLineGaloisMap_locallyConstant (p : ProjectiveLinePoint L) :
    IsLocallyConstant (fun σ : GaloisAut K=>projectiveLineGaloisMap σ p) := by
  rcases projectivePoint_eq_infinity_or_affine p with h|⟨x,h⟩
  · simp only [h,projectiveLineGaloisMap_infinity]
    exact IsLocallyConstant.of_constant _ (fun _ _=>rfl)
  · simp only [h,projectiveLineGaloisMap_affine]
    exact fun s=>(galoisEval_locallyConstant x) (projectiveAffine ⁻¹' s)

end SelmerRank
