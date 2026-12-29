import SelmerRank.HigherStableLine
import SelmerRank.FieldRestrictionH1

/-! The scalar defect of a locally constant lift of a projective cocycle. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix Filter
open scoped Classical MatrixGroups Topology
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] {d : ℕ}
local notation "Γ" => GaloisAut K
local notation "Ω" => AlgebraicClosure K
local notation "D" => GL (Fin d) Ω
local notation "S" => GeneralLinearGroup.scalar (Fin d)


def ScalarCocycle (a : Γ × Γ → Ωˣ) : Prop :=
  ∀ σ τ ρ, a (σ,τ) * a (σ*τ,ρ) = Units.map σ.toRingHom (a (τ,ρ)) * a (σ,τ*ρ)

def ScalarBoundary (a : Γ × Γ → Ωˣ) (u : Γ → Ωˣ) : Prop :=
  ∀ σ τ, a (σ,τ) * u (σ*τ) = u σ * Units.map σ.toRingHom (u τ)

def LiftDefect (B : Γ → D) (a : Γ × Γ → Ωˣ) : Prop :=
  ∀ σ τ, B (σ*τ) * S (a (σ,τ)) = B σ * GeneralLinearGroup.map σ.toRingHom (B τ)

theorem lift_defect_cocycle (hd : 0 < d) {B : Γ → D} {a : Γ × Γ → Ωˣ}
    (h : LiftDefect B a) : ScalarCocycle a := by
  intro σ τ ρ
  apply generalLinearScalar_injective d hd
  apply mul_left_cancel (a:=B (σ*τ*ρ))
  have ht : GeneralLinearGroup.map (σ*τ).toRingHom (B ρ) =
      GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map τ.toRingHom (B ρ)) := by
    exact Units.ext rfl
  rw [mul_comm (a (σ,τ)),mul_comm _ (a (σ,τ*ρ)),map_mul,map_mul,←mul_assoc,h (σ*τ) ρ,
    mul_assoc,←GeneralLinearGroup.scalar_commute,←mul_assoc,h σ τ,ht,
    mul_assoc,←map_mul,←h τ ρ,map_mul,GeneralLinearGroup.map_scalar,
    ←mul_assoc,←h σ (τ*ρ),mul_assoc σ τ ρ,mul_assoc]


theorem lift_defect_lc (hd : 0 < d) {B : Γ → D} {a : Γ × Γ → Ωˣ}
    (hb : IsLocallyConstant B) (h : LiftDefect B a) : IsLocallyConstant a := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨σ,τ⟩
  have hmap : IsLocallyConstant (fun s : Γ => GeneralLinearGroup.map s.toRingHom (B τ)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    have hval : ∀ᶠ r in 𝓝 s, ∀ i j, r ((B τ).val i j) = s ((B τ).val i j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (galoisEval_locallyConstant ((B τ).val i j)).eventually_eq s
    exact hval.mono fun _ e => Units.ext (Matrix.ext e)
  filter_upwards [(hb.comp_continuous continuous_fst).eventually_eq (σ,τ),
    (hb.comp_continuous continuous_snd).eventually_eq (σ,τ),
    (hb.comp_continuous continuous_mul).eventually_eq (σ,τ),
    (hmap.comp_continuous continuous_fst).eventually_eq (σ,τ)] with p h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  apply generalLinearScalar_injective d hd
  apply mul_left_cancel (a:=B (p.1*p.2))
  rw [h,h₃,h,h₁,h₂,h₄]

theorem projective_lift_defect (hd : 0 < d) (f : Γ → PGL(Fin d,Ω))
    (hf : IsLocallyConstant f)
    (hc : ∀ σ τ, f (σ*τ) = f σ * ProjGenLinGroup.map σ.toRingHom (f τ)) :
    ∃ (B : Γ → D) (a : Γ × Γ → Ωˣ), IsLocallyConstant B ∧ IsLocallyConstant a ∧
      (∀ σ, ProjGenLinGroup.mk (B σ) = f σ) ∧ LiftDefect B a ∧ ScalarCocycle a := by
  choose g hg using (ProjGenLinGroup.mk_surjective (n:=Fin d) (R:=Ω))
  let B := g ∘ f
  have hb : IsLocallyConstant B := hf.comp g
  have hm (σ : Γ) : ProjGenLinGroup.mk (B σ) = f σ := hg _
  have he (p : Γ × Γ) : ∃ u, B (p.1*p.2) * S u = B p.1 * GeneralLinearGroup.map p.1.toRingHom (B p.2) := by
    apply ProjGenLinGroup.mk_eq_mk_iff.mp
    rw [hm,hc,map_mul,hm,←ProjGenLinGroup.map_mk,hm]
  choose a ha using he
  have h : LiftDefect B a := fun σ τ => ha (σ,τ)
  exact ⟨B,a,hb,lift_defect_lc hd hb h,hm,h,lift_defect_cocycle hd h⟩

end SelmerRank.HigherRecord
