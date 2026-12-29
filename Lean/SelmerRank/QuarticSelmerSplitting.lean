import SelmerRank.QuarticLocalSolubility

/-! Attach a projective cocycle to every torsion cocycle. Selmer
membership supplies splitting at every completion. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite NumberField
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.QuarticDescent
open QuarticPoint
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "W" => shortCurve p
local notation "Kbar" => AlgebraicClosure K

def projectiveCocycle (c : TorsionCocycle W 2) (σ : GaloisAut K) : PGL(Fin 2,Kbar) :=
  rho (W⁄Kbar) ⟨c.val σ,c.torsion σ⟩

theorem projectiveCocycle_lc (c : TorsionCocycle W 2) :
    IsLocallyConstant (projectiveCocycle p c) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  exact (c.locallyConstant.eventually_eq σ).mono fun τ he =>
    congrArg (rho (W⁄Kbar)) (Subtype.ext he)

theorem projectiveCocycle_mul (c : TorsionCocycle W 2) (σ τ : GaloisAut K) :
    projectiveCocycle p c (σ*τ) =
      projectiveCocycle p c σ * conjugate σ (projectiveCocycle p c τ) := by
  unfold projectiveCocycle conjugate
  have hm := rho_map W σ.toAlgHom (⟨c.val τ,c.torsion τ⟩ : Torsion (W⁄Kbar))
  change ProjGenLinGroup.map σ.toRingHom (rho (W⁄Kbar) ⟨c.val τ,c.torsion τ⟩) = _ at hm
  rw [hm,←rho_add]
  congr 1
  exact Subtype.ext (c.cocycle σ τ)

theorem realizes_iff (c : TorsionCocycle W 2) (g : PGL(Fin 2,Kbar)) :
    Realizes p c g ↔ ∀ σ, g⁻¹*conjugate σ g=projectiveCocycle p c σ := by
  constructor
  · intro h σ
    obtain ⟨s,hs,he⟩ := h σ
    have hs' : s = (equiv (W⁄Kbar)).symm ⟨c.val σ,c.torsion σ⟩ := by
      apply (equiv (W⁄Kbar)).injective
      rw [Equiv.apply_symm_apply]
      exact (geometric_equiv_eq p s).trans (Subtype.ext he)
    rw [←hs,projectiveCocycle,rho,←hs']
  · intro h σ
    let t : Torsion (W⁄Kbar) := ⟨c.val σ,c.torsion σ⟩
    let s := (equiv (W⁄Kbar)).symm t
    refine ⟨s,(h σ).symm,?_⟩
    exact congrArg Subtype.val ((geometric_equiv_eq p s).symm.trans (Equiv.apply_symm_apply _ _))

theorem local_split {M : Type} [Field M] [Algebra K M] [CharZero M]
    (i : Kbar →ₐ[K] AlgebraicClosure M) (c : TorsionCocycle W 2)
    (hc : LocalKummerCondition (L:=M) W i c) :
    ∃ g : PGL(Fin 2,AlgebraicClosure M), ∀ σ : GaloisAut M,
      g⁻¹*ProjGenLinGroup.map σ.toRingHom g =
        ProjGenLinGroup.map i.toRingHom (projectiveCocycle p c (restriction i σ)) := by
  obtain ⟨Q,⟨P,hQ⟩,hc⟩ := hc
  refine ⟨halfPGL (W⁄(AlgebraicClosure M)) Q,fun σ => ?_⟩
  obtain ⟨h,he⟩ := half_diff p Q P hQ σ
  unfold projectiveCocycle
  rw [he,rho_map]
  exact congrArg (rho (W⁄(AlgebraicClosure M))) (Subtype.ext (hc σ).symm)

end SelmerRank.QuarticDescent
