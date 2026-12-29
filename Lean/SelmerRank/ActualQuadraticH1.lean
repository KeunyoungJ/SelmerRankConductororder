import SelmerRank.QuadraticExtensionPoints

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K)) (p : Pair K) (m : ℕ)

local notation "L" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d
local notation "ρ" => galoisEndAction W
local notation "hρ" => galoisEndAction_locallyConstant W
local notation "hχ" => quadraticGaloisCharacter_locallyConstant d
local notation "ρH" => restrictedAction χ ρ
local notation "hH" => restrictedAction_locallyConstant χ ρ hρ
local notation "ρT" => signTwist χ ρ
local notation "hT" => signTwist_locallyConstant χ hχ ρ hρ
local notation "eG" => quadraticRestrictionEquiv d h
local notation "eP" => extensionGeometricEquiv W (quadraticClosureEquiv d h)

def actualTwistH1Equiv : TorsionH1 V m ≃+ continuousTorsionH1 ρT m hT :=
  (galoisContinuousH1Equiv V m).trans (continuousH1CoefficientEquiv
    (galoisEndAction V) ρT m (galoisEndAction_locallyConstant V) hT
    (geometricTwistEquiv d p) (geometricTwistEquiv_galois d p))

def quadraticPullbackAction : GaloisAut L →* AddMonoid.End (GeometricPoints W) :=
  (ρH).comp (eG).toMonoidHom

theorem quadraticPullbackAction_locallyConstant (x : GeometricPoints W) :
    IsLocallyConstant (fun σ => quadraticPullbackAction d h p σ x) :=
  (hH x).comp_continuous (quadraticRestrictionEquiv_continuous d h)

theorem quadraticPullbackAction_match (σ : GaloisAut L) (P : GeometricPoints W) :
    eP (quadraticPullbackAction d h p σ P) = galoisEndAction (W⁄L) σ (eP P) :=
  extensionGeometricEquiv_galois W (quadraticClosureEquiv d h) σ P

def actualExtensionH1Equiv : continuousTorsionH1 ρH m hH ≃+ TorsionH1 (W⁄L) m :=
  (continuousH1GroupEquiv eG (quadraticRestrictionEquiv_continuous d h)
    (quadraticRestrictionEquiv_symm_continuous d h) (quadraticPullbackAction d h p) ρH m
    (quadraticPullbackAction_locallyConstant d h p) hH (fun _ _ => rfl)).trans
    ((continuousH1CoefficientEquiv (quadraticPullbackAction d h p) (galoisEndAction (W⁄L)) m
      (quadraticPullbackAction_locallyConstant d h p) (galoisEndAction_locallyConstant (W⁄L))
      eP (quadraticPullbackAction_match d h p)).trans (galoisContinuousH1Equiv (W⁄L) m).symm)

def actualQuadraticH1Sum : TorsionH1 W m × TorsionH1 V m →+ TorsionH1 (W⁄L) m :=
  (actualExtensionH1Equiv d h p m).toAddMonoidHom.comp
    ((quadraticH1Sum χ hχ ρ m hρ).comp
      ((galoisContinuousH1Equiv W m).prodCongr (actualTwistH1Equiv d p m)).toAddMonoidHom)

def actualQuadraticH1Trace (τ : GaloisAut K) (hτ : bit χ τ = 1) :
    TorsionH1 (W⁄L) m →+ TorsionH1 W m × TorsionH1 V m :=
  (((galoisContinuousH1Equiv W m).prodCongr (actualTwistH1Equiv d p m)).symm.toAddMonoidHom).comp
    ((quadraticH1Trace χ τ hτ hχ ρ m hρ).comp (actualExtensionH1Equiv d h p m).symm.toAddMonoidHom)

theorem actualQuadraticH1Sum_trace (τ : GaloisAut K) (hτ : bit χ τ = 1) (x : TorsionH1 (W⁄L) m) :
    actualQuadraticH1Sum d h p m (actualQuadraticH1Trace d h p m τ hτ x) = 2 • x := by
  unfold actualQuadraticH1Sum actualQuadraticH1Trace
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
  rw [quadraticH1Sum_trace χ τ hτ hχ ρ m hρ,map_nsmul,AddEquiv.apply_symm_apply]

theorem actualQuadraticH1Trace_sum (τ : GaloisAut K) (hτ : bit χ τ = 1)
    (x : TorsionH1 W m × TorsionH1 V m) :
    actualQuadraticH1Trace d h p m τ hτ (actualQuadraticH1Sum d h p m x) = 2 • x := by
  unfold actualQuadraticH1Sum actualQuadraticH1Trace
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
  rw [quadraticH1Trace_sum χ τ hτ hχ ρ m hρ,map_nsmul,AddEquiv.symm_apply_apply]

theorem actualQuadraticH1_two_composites :
    ∃ (f : TorsionH1 W m × TorsionH1 V m →+ TorsionH1 (W⁄L) m)
      (g : TorsionH1 (W⁄L) m →+ TorsionH1 W m × TorsionH1 V m),
      (∀ x, f (g x) = 2 • x) ∧ ∀ x, g (f x) = 2 • x := by
  obtain ⟨τ,hτ⟩ := quadraticGaloisCharacter_nontrivial d h
  exact ⟨actualQuadraticH1Sum d h p m,actualQuadraticH1Trace d h p m τ hτ,
    actualQuadraticH1Sum_trace d h p m τ hτ,actualQuadraticH1Trace_sum d h p m τ hτ⟩

end SelmerRank
