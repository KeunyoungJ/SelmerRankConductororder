import SelmerRank.HigherBrauerLocal

/-! Albert–Brauer–Hasse–Noether on scalar two-cocycles, and the
projective descent deduced from it by a corrected linear lift. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix NumberField
open scoped Classical MatrixGroups NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel CubicAbsoluteDescent

variable {K : Type} [Field K] {d : ℕ}
local notation "Γ" => GaloisAut K
local notation "Ω" => AlgebraicClosure K
local notation "D" => GL (Fin d) Ω
local notation "S" => GeneralLinearGroup.scalar (Fin d)

/-- Injectivity of the global Brauer restriction in continuous cochains. -/
def BrauerRestrictionInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ a : GaloisAut K × GaloisAut K → (AlgebraicClosure K)ˣ, IsLocallyConstant a → ScalarCocycle a →
    (∀ v : FinitePrime K, ∃ u, IsLocallyConstant u ∧
      ScalarBoundary (restrictedScalar (finitePlaceEmbedding v) a) u) →
    (∀ v : InfinitePlace K, ∃ u, IsLocallyConstant u ∧
      ScalarBoundary (restrictedScalar (infinitePlaceEmbedding v) a) u) →
    ∃ u, IsLocallyConstant u ∧ ScalarBoundary a u

theorem corrected_lift {B : Γ → D} {a : Γ × Γ → Ωˣ} {u : Γ → Ωˣ}
    (h : LiftDefect B a) (hu : ScalarBoundary a u) :
    ∀ σ τ, B (σ*τ) * S ((u (σ*τ))⁻¹) =
      (B σ * S ((u σ)⁻¹)) * GeneralLinearGroup.map σ.toRingHom (B τ * S ((u τ)⁻¹)) := by
  intro σ τ
  have he : a (σ,τ) * ((u σ)⁻¹ * (Units.map σ.toRingHom (u τ))⁻¹) = (u (σ*τ))⁻¹ := by
    rw [←_root_.mul_inv,←hu]
    simp [←mul_assoc]
  have hi : GeneralLinearGroup.map σ.toRingHom (S ((u τ)⁻¹)) =
      S ((Units.map σ.toRingHom.toMonoidHom (u τ))⁻¹) := by
    rw [GeneralLinearGroup.map_scalar]
    exact congrArg S (map_inv _ _)
  rw [map_mul,hi,
    mul_assoc,←mul_assoc (S ((u σ)⁻¹)),GeneralLinearGroup.scalar_commute,
    mul_assoc,←map_mul,←mul_assoc (B σ),←h,mul_assoc,←map_mul]
  exact congrArg (fun z => B (σ*τ) * S z) he.symm

theorem stable_line_of_boundary [CharZero K] (hd : 0 < d)
    {B : Γ → D} {a : Γ × Γ → Ωˣ} {u : Γ → Ωˣ}
    (hb : IsLocallyConstant B) (h : LiftDefect B a)
    (hl : IsLocallyConstant u) (hu : ScalarBoundary a u)
    {f : Γ → PGL(Fin d,Ω)} (hm : ∀ σ, ProjGenLinGroup.mk (B σ) = f σ) :
    StableLine d f := by
  let C := fun σ => B σ * S ((u σ)⁻¹)
  have hc : IsLocallyConstant C := hb.comp₂ hl (fun g v => g * S (v⁻¹))
  obtain ⟨M,hM,hfix⟩ := fixed_basis (vectorAction C hc (corrected_lift h hu))
  let j : Fin d := ⟨0,hd⟩
  refine ⟨fun i => M i j,fun he => hM (det_eq_zero_of_column_eq_zero j
    (fun i => congrFun he i)),fun σ => ⟨C σ,?_,1,?_⟩⟩
  · rw [show C σ = B σ * S ((u σ)⁻¹) from rfl,map_mul,hm,ProjGenLinGroup.mk_scalar,mul_one]
  · rw [Units.val_one,one_smul]
    exact hfix j σ

theorem stable_line_of_brauer [NumberField K] (hd : 0 < d)
    (hB : BrauerRestrictionInput K) : StableLineInput K d := by
  intro f hf hc hfin hinf
  obtain ⟨B,a,hb,ha,hm,h,hc'⟩ := projective_lift_defect hd f hf hc
  obtain ⟨u,hl,hu⟩ := hB a ha hc'
    (fun v => restricted_boundary _ hb h hm (hfin v))
    (fun v => restricted_boundary _ hb h hm (hinf v))
  exact stable_line_of_boundary hd hb h hl hu hm

end SelmerRank.HigherRecord
