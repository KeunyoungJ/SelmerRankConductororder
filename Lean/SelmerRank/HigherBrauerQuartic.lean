import SelmerRank.HigherBrauerLine
import SelmerRank.QuarticSelmerSplitting

/-! Projective splitting at level two from the same scalar restriction
principle used at the higher levels. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix NumberField
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.HigherRecord
open HigherSiegel CubicAbsoluteDescent

variable {K : Type} [Field K] {d : ℕ}
local notation "Γ" => GaloisAut K
local notation "Ω" => AlgebraicClosure K
local notation "G" => PGL(Fin d,Ω)

theorem line_of_projective_split (hd : 0 < d) {f : Γ → G}
    (g : G) (hg : ∀ σ, g⁻¹ * ProjGenLinGroup.map σ.toRingHom g = f σ) :
    StableLine d f := by
  obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective g
  let j : Fin d := ⟨0,hd⟩
  let x := fun i => (B⁻¹).val i j
  refine ⟨x,fun he => (Matrix.isUnit_iff_isUnit_det _ |>.mp (B⁻¹).isUnit).ne_zero ?_,fun σ =>
    ⟨B⁻¹ * GeneralLinearGroup.map σ.toRingHom B,?_,1,?_⟩⟩
  · exact det_eq_zero_of_column_eq_zero j (fun i => congrFun he i)
  · rw [map_mul,map_inv,←ProjGenLinGroup.map_mk,hg]
  · rw [Units.val_one,one_smul]
    change ((B⁻¹).val * B.val.map σ.toRingHom) *ᵥ
      (fun i => ((B⁻¹).val.map σ.toRingHom) i j) = fun i => (B⁻¹).val i j
    let H := GeneralLinearGroup.map σ.toRingHom B
    have e : H.val * (H⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel H)
    change ((B⁻¹).val * H.val) *ᵥ (fun i => (H⁻¹).val i j) = _
    funext i
    change (((B⁻¹).val * H.val) * (H⁻¹).val) i j = _
    rw [Matrix.mul_assoc,e,Matrix.mul_one]

theorem projective_split_of_brauer [NumberField K] (hd : 0 < d)
    (hB : BrauerRestrictionInput K) (f : Γ → G) (hf : IsLocallyConstant f)
    (hc : ∀ σ τ, f (σ*τ) = f σ * ProjGenLinGroup.map σ.toRingHom (f τ))
    (hfin : ∀ v : FinitePrime K, StableLine d (projectiveRestriction (finitePlaceEmbedding v) d f))
    (hinf : ∀ v : InfinitePlace K, StableLine d (projectiveRestriction (infinitePlaceEmbedding v) d f)) :
    ∃ g : G, ∀ σ, g⁻¹ * ProjGenLinGroup.map σ.toRingHom g = f σ := by
  obtain ⟨B,a,hb,ha,hm,h,hc'⟩ := projective_lift_defect hd f hf hc
  obtain ⟨u,hl,hu⟩ := hB a ha hc'
    (fun v => restricted_boundary _ hb h hm (hfin v))
    (fun v => restricted_boundary _ hb h hm (hinf v))
  let C := fun σ => B σ * GeneralLinearGroup.scalar (Fin d) (u σ)⁻¹
  have hlc : IsLocallyConstant C := hb.comp₂ hl
    (fun g v => g * GeneralLinearGroup.scalar (Fin d) v⁻¹)
  obtain ⟨g,hg⟩ := hilbert90 C hlc (corrected_lift h hu)
  refine ⟨ProjGenLinGroup.mk g,fun σ => ?_⟩
  rw [ProjGenLinGroup.map_mk,←map_inv,←map_mul,hg]
  change ProjGenLinGroup.mk (B σ * GeneralLinearGroup.scalar (Fin d) (u σ)⁻¹) = f σ
  rw [map_mul,hm,ProjGenLinGroup.mk_scalar,mul_one]

open QuarticDescent

theorem selmer_split_of_brauer [NumberField K] (p : Pair K) (hB : BrauerRestrictionInput K) :
    SelmerSplit p := by
  intro c hc
  obtain ⟨g,hg⟩ := projective_split_of_brauer (d:=2) (by decide) hB
    (projectiveCocycle p c) (projectiveCocycle_lc p c) (projectiveCocycle_mul p c)
    (fun v => by
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      obtain ⟨g,hg⟩ := local_split p (finitePlaceEmbedding v) c (hc.1 v)
      exact line_of_projective_split (by decide) g hg)
    (fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      obtain ⟨g,hg⟩ := local_split p (infinitePlaceEmbedding v) c (hc.2 v)
      exact line_of_projective_split (by decide) g hg)
  exact ⟨g,(realizes_iff p c g).mpr hg⟩

end SelmerRank.HigherRecord
