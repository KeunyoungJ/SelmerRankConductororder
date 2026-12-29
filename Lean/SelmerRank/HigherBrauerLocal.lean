import SelmerRank.HigherBrauerCocycle

/-! A local stable line gives a scalar coboundary by evaluating the
restricted lift on a nonzero vector of the line. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix Filter
open scoped Classical MatrixGroups Topology
namespace SelmerRank.HigherRecord
open HigherSiegel CubicAbsoluteDescent

variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
local notation "Γ" F:max => GaloisAut F
local notation "Ω" F:max => AlgebraicClosure F
local notation "D" F:max => GL (Fin d) (AlgebraicClosure F)

def restrictedScalar (i : Ω K →ₐ[K] Ω L) (a : Γ K × Γ K → (Ω K)ˣ)
    (p : Γ L × Γ L) : (Ω L)ˣ :=
  Units.map i.toRingHom (a (restriction i p.1,restriction i p.2))

def restrictedLift (i : Ω K →ₐ[K] Ω L) (B : Γ K → D K) (σ : Γ L) : D L :=
  GeneralLinearGroup.map i.toRingHom (B (restriction i σ))

theorem restricted_defect (i : Ω K →ₐ[K] Ω L)
    {B : Γ K → D K} {a : Γ K × Γ K → (Ω K)ˣ} (h : LiftDefect B a) :
    LiftDefect (restrictedLift i B) (restrictedScalar i a) := by
  intro σ τ
  have hm (g : D K) : GeneralLinearGroup.map i.toRingHom
      (GeneralLinearGroup.map (restriction i σ).toRingHom g) =
      GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map i.toRingHom g) :=
    Units.ext (Matrix.ext fun j k => restriction_commutes i σ (g.val j k))
  rw [restrictedLift,restrictedScalar,map_mul,←GeneralLinearGroup.map_scalar,←map_mul,h,
    map_mul,hm]
  rfl

theorem stable_line_boundary {B : Γ L → D L} {a : Γ L × Γ L → (Ω L)ˣ}
    (hb : IsLocallyConstant B) (h : LiftDefect B a)
    (hl : StableLine d (fun σ => ProjGenLinGroup.mk (B σ))) :
    ∃ u, IsLocallyConstant u ∧ ScalarBoundary a u := by
  obtain ⟨x,hx,hl⟩ := hl
  have he (σ : Γ L) : ∃ u : (Ω L)ˣ, (B σ).val *ᵥ (fun j => σ (x j)) = (u:Ω L) • x := by
    obtain ⟨g,hg,v,hv⟩ := hl σ
    obtain ⟨w,hw⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hg
    change g.val *ᵥ (fun j => σ (x j)) = (v:Ω L) • x at hv
    refine ⟨v*w,?_⟩
    rw [←hw,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,←mulVec_mulVec,
      Matrix.diagonal_const_mulVec,mulVec_smul,hv,smul_smul,mul_comm]
    rfl
  choose u hu using he
  have hi : Function.Injective (fun v : (Ω L)ˣ => (v:Ω L) • x) :=
    fun _ _ e => Units.ext (smul_left_injective _ hx e)
  refine ⟨u,?_,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hb.eventually_eq σ,(eval_lc x).eventually_eq σ] with τ h₁ h₂
    apply hi
    change (u τ : Ω L) • x = (u σ : Ω L) • x
    rw [←hu,←hu,h₁,h₂]
  · intro σ τ
    apply hi
    have heq := congrArg (fun g : D L => g.val *ᵥ (fun j => σ (τ (x j)))) (h σ τ)
    change ((B (σ*τ)).val * (GeneralLinearGroup.scalar (Fin d) (a (σ,τ))).val) *ᵥ
        (fun j => σ (τ (x j))) =
      ((B σ).val * (B τ).val.map σ.toRingHom) *ᵥ (fun j => σ (τ (x j))) at heq
    have hm : (B τ).val.map σ.toRingHom *ᵥ (fun j => σ (τ (x j))) =
        σ (u τ) • (fun j => σ (x j)) := by
      funext j
      exact (σ.toRingHom.map_mulVec (B τ).val (fun k => τ (x k)) j).symm.trans
        (by rw [hu]; simp [Pi.smul_apply])
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,←mulVec_mulVec,
      Matrix.diagonal_const_mulVec,mulVec_smul,←mulVec_mulVec,hm,mulVec_smul,hu] at heq
    change (↑(a (σ,τ) * u (σ*τ)):Ω L) • x =
      (↑(u σ * Units.map σ.toRingHom.toMonoidHom (u τ)):Ω L) • x
    rw [Units.val_mul,Units.val_mul,←smul_smul,mul_comm (u σ : Ω L),←smul_smul]
    exact (congrArg (fun y : Fin d → Ω L => (a (σ,τ):Ω L) • y) (hu (σ*τ)).symm).trans heq


theorem restricted_boundary (i : Ω K →ₐ[K] Ω L)
    {B : Γ K → D K} {a : Γ K × Γ K → (Ω K)ˣ} (hb : IsLocallyConstant B)
    (hd : LiftDefect B a) {f : Γ K → PGL(Fin d,Ω K)}
    (hm : ∀ σ, ProjGenLinGroup.mk (B σ) = f σ)
    (hl : StableLine d (projectiveRestriction i d f)) :
    ∃ u, IsLocallyConstant u ∧ ScalarBoundary (restrictedScalar i a) u := by
  apply stable_line_boundary (B:=restrictedLift i B)
    ((hb.comp_continuous (restriction_continuous i)).comp (GeneralLinearGroup.map i.toRingHom))
    (restricted_defect i hd)
  have he : (fun σ => ProjGenLinGroup.mk (restrictedLift i B σ)) = projectiveRestriction i d f := by
    funext σ
    rw [restrictedLift,←ProjGenLinGroup.map_mk,hm]
    rfl
  rw [he]
  exact hl

end SelmerRank.HigherRecord
