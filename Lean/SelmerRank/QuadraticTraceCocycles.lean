import SelmerRank.QuadraticPullbackCocycle

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (p : Pair K) (m : ℕ)

local notation "LQ" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d
local notation "ρ" => galoisEndAction W
local notation "ρH" => restrictedAction χ ρ
local notation "ρT" => signTwist χ ρ
local notation "hχ" => quadraticGaloisCharacter_locallyConstant d
local notation "hρ" => galoisEndAction_locallyConstant W
local notation "hH" => restrictedAction_locallyConstant χ ρ hρ
local notation "hT" => signTwist_locallyConstant χ hχ ρ hρ
local notation "eG" => quadraticRestrictionEquiv d h
local notation "eP" => extensionGeometricEquiv W (quadraticClosureEquiv d h)
local notation "eT" => geometricTwistEquiv d p

def quadraticPullbackContinuousCocycle (c : TorsionCocycle (W⁄LQ) m) :
    continuousTorsionCocycles ρH m :=
  ⟨quadraticPullbackCocycle d h W m c,
    (c.locallyConstant.comp_continuous (quadraticRestrictionEquiv_symm_continuous d h)).comp (eP).symm,
    fun g => by change m • (eP).symm (c.val ((eG).symm g))=0; rw [← map_nsmul,c.torsion,map_zero],
    fun g u => quadraticPullbackCocycle_cocycle d h W m c g u⟩

def quadraticTracePositiveCocycle (τ : GaloisAut K) (hτ : bit χ τ=1) (c : TorsionCocycle (W⁄LQ) m) : TorsionCocycle W m :=
  (galoisContinuousCocycleEquiv W m).symm
    (transferCocycles χ τ hτ hχ ρ m ρH (restrictedAction_match χ ρ)
      (quadraticPullbackContinuousCocycle d h p m c))

def quadraticTraceNegativeCocycle (τ : GaloisAut K) (hτ : bit χ τ=1) (c : TorsionCocycle (W⁄LQ) m) : TorsionCocycle V m :=
  (galoisContinuousCocycleEquiv V m).symm
    (continuousCocycleCoefficientMap ρT (galoisEndAction V) m (eT).symm
      (coefficientEquiv_symm_match (galoisEndAction V) ρT eT (geometricTwistEquiv_galois d p))
      (transferCocycles χ τ hτ hχ ρT m ρH (restrictedAction_twist_match χ ρ)
        (quadraticPullbackContinuousCocycle d h p m c)))

theorem quadraticTracePositiveCocycle_val (τ : GaloisAut K) (hτ : bit χ τ=1) (c : TorsionCocycle (W⁄LQ) m) (g : GaloisAut K) :
    (quadraticTracePositiveCocycle d h p m τ hτ c).val g =
      transfer χ τ hτ ρ (quadraticPullbackCocycle d h W m c) g := rfl

theorem quadraticTraceNegativeCocycle_val (τ : GaloisAut K) (hτ : bit χ τ=1) (c : TorsionCocycle (W⁄LQ) m) (g : GaloisAut K) :
    (quadraticTraceNegativeCocycle d h p m τ hτ c).val g =
      (eT).symm (transfer χ τ hτ ρT (quadraticPullbackCocycle d h W m c) g) := rfl

theorem actualQuadraticH1Trace_class (τ : GaloisAut K) (hτ : bit χ τ=1) (c : TorsionCocycle (W⁄LQ) m) :
    actualQuadraticH1Trace d h p m τ hτ (cocycleClass c) =
      (cocycleClass (quadraticTracePositiveCocycle d h p m τ hτ c),
        cocycleClass (quadraticTraceNegativeCocycle d h p m τ hτ c)) := rfl

end SelmerRank
