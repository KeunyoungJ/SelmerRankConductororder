import SelmerRank.ProjectiveLineGalois
import SelmerRank.QuarticGlobalIntegralGroup

set_option autoImplicit false
noncomputable section
open Matrix Filter
open scoped Classical MatrixGroups Topology

namespace SelmerRank
variable {F L : Type} [Field F] [Field L]

theorem BinaryQuartic.map_I (f : BinaryQuartic F) (φ : F→+*L) :
    (f.map φ).I=φ f.I := by
  simp [BinaryQuartic.map,BinaryQuartic.I,map_mul,map_add,map_sub,map_pow,map_ofNat]

theorem BinaryQuartic.map_J (f : BinaryQuartic F) (φ : F→+*L) :
    (f.map φ).J=φ f.J := by
  simp [BinaryQuartic.map,BinaryQuartic.J,map_mul,map_add,map_sub,map_pow,map_ofNat]

theorem BinaryQuartic.map_eval (f : BinaryQuartic F) (φ : F→+*L) (x y : F) :
    (f.map φ).eval (φ x) (φ y)=φ (f.eval x y) := by
  simp [BinaryQuartic.map,BinaryQuartic.eval,map_mul,map_add,map_pow]

theorem BinaryQuartic.map_nonsingular (f : BinaryQuartic F) (φ : F→+*L) :
    (f.map φ).nonsingular ↔ f.nonsingular := by
  simp only [BinaryQuartic.nonsingular,f.map_I,f.map_J]
  rw [← map_pow,← map_pow,← map_ofNat φ 4,← map_mul,← map_sub,map_ne_zero]

theorem BinaryQuartic.map_injective (φ : F→+*L) : Function.Injective (fun f : BinaryQuartic F=>f.map φ) := by
  intro f g h
  apply BinaryQuartic.eq_of_coeff_eq
  all_goals first | exact φ.injective (congrArg BinaryQuartic.a₀ h) |
    exact φ.injective (congrArg BinaryQuartic.a₁ h) | exact φ.injective (congrArg BinaryQuartic.a₂ h) |
    exact φ.injective (congrArg BinaryQuartic.a₃ h) | exact φ.injective (congrArg BinaryQuartic.a₄ h)

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "j" => algebraMap K Ω

theorem BinaryQuartic.map_base_fixed (f : BinaryQuartic K) (σ : GaloisAut K) :
    (f.map j).map σ.toRingHom=f.map j := by
  cases f
  simp [BinaryQuartic.map,AlgEquiv.commutes]

theorem BinaryQuartic.root_galois_iff (f : BinaryQuartic K) (σ : GaloisAut K)
    (p : ProjectiveLinePoint Ω) :
    projectiveLineGaloisMap σ p∈(f.map j).projectiveRoots ↔ p∈(f.map j).projectiveRoots := by
  rw [← p.mk_rep,projectiveLineGaloisMap_mk,BinaryQuartic.mem_projectiveRoots_mk,BinaryQuartic.mem_projectiveRoots_mk]
  have he := (f.map j).map_eval σ.toRingHom (p.rep 0) (p.rep 1)
  rw [f.map_base_fixed σ] at he
  change (f.map j).eval (σ (p.rep 0)) (σ (p.rep 1))=σ ((f.map j).eval (p.rep 0) (p.rep 1)) at he
  rw [he,map_eq_zero_iff _ σ.injective]

def BinaryQuartic.rootGaloisEquiv (f : BinaryQuartic K) (σ : GaloisAut K) :
    (f.map j).projectiveRoots ≃ (f.map j).projectiveRoots :=
  (projectiveLineGaloisEquiv σ).subtypeEquiv (fun p=>(f.root_galois_iff σ p).symm)

def BinaryQuartic.rootGaloisPerm (f : BinaryQuartic K) :
    GaloisAut K →* Equiv.Perm (f.map j).projectiveRoots where
  toFun := f.rootGaloisEquiv
  map_one' := Equiv.ext fun p=>Subtype.ext (projectiveLineGaloisMap_one p.val)
  map_mul' σ τ := Equiv.ext fun p=>Subtype.ext (projectiveLineGaloisMap_mul σ τ p.val)

theorem BinaryQuartic.rootGaloisPerm_locallyConstant (f : BinaryQuartic K)
    [Finite (f.map j).projectiveRoots] : IsLocallyConstant f.rootGaloisPerm := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have he : ∀ᶠ τ in 𝓝 σ, ∀ p : (f.map j).projectiveRoots,
      projectiveLineGaloisMap τ p.val=projectiveLineGaloisMap σ p.val :=
    Filter.eventually_all.mpr fun p=>(projectiveLineGaloisMap_locallyConstant p.val).eventually_eq σ
  exact he.mono fun τ h=>Equiv.ext fun p=>Subtype.ext (h p)

end SelmerRank
