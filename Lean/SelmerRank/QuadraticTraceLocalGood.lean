import SelmerRank.QuadraticTraceCocycles
import SelmerRank.LocalExtensionAction

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer

variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [Algebra K F]
    (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K)) (p : Pair K) (m : ℕ)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

local notation "LQ" => QuadraticField d h
local notation "W" => shortCurve p
local notation "V" => shortCurve (twistPair d p)
local notation "χ" => quadraticGaloisCharacter d
local notation "ρ" => galoisEndAction W
local notation "r" => restriction i
local notation "η" => extensionEndAction (F:=F) W
local notation "e" => extensionPointMap W i
local notation "χl" => MonoidHom.comp χ r

/-- Both trace cocycles satisfy the actual local Kummer conditions when
the character is nonsplit and the original extension cocycle has a
coboundary witness on the restricted character kernel. -/
theorem quadraticTrace_localGood_nonsplit (τ : GaloisAut K) (hτ : bit χ τ=1)
    (u : GaloisAut F) (hu : bit χl u=1)
    (c : TorsionCocycle (W⁄LQ) m)
    (hlocal : ∃ Q : ExtensionGeometricPoints (L:=F) W,
      ∀ g : (χl).ker, e (quadraticPullbackCocycle d h W m c (localKernelMap χ r g)) =
        η g Q-Q) :
    LocalKummerCondition W i (quadraticTracePositiveCocycle d h p m τ hτ c) ∧
      LocalKummerCondition V i (quadraticTraceNegativeCocycle d h p m τ hτ c) := by
  obtain ⟨Q,hQ⟩ := hlocal
  let C := quadraticPullbackCocycle d h W m c
  have hc : ∀ a b : (χ).ker, C (a*b)=C a+ρ a (C b) :=
    quadraticPullbackCocycle_cocycle d h W m c
  have hcT : ∀ a b : (χ).ker, C (a*b)=C a+signTwist χ ρ a (C b) := by
    intro a b
    rw [signTwist_on_ker χ ρ a]
    exact hc a b
  have he := extensionEndAction_equivariant W i
  have heT := extensionEndAction_sign_equivariant W χ i
  have hQT (g : (χl).ker) : e (C (localKernelMap χ r g)) =
      signTwist χl η g Q-Q := by
    rw [signTwist_on_ker χl η g]
    exact hQ g
  obtain ⟨P,hP⟩ := transfer_local_coboundary_nonsplit χ ρ r η e he u hu τ hτ C hc Q hQ
  obtain ⟨P',hP'⟩ := transfer_local_coboundary_nonsplit χ (signTwist χ ρ) r
    (signTwist χl η) e heT u hu τ hτ C hcT Q hQT
  constructor
  · apply (localKummerCondition_iff_coboundary W i _).mpr
    exact ⟨P,fun g => by rw [quadraticTracePositiveCocycle_val]; exact hP g⟩
  · apply (localKummerCondition_iff_coboundary V i _).mpr
    refine ⟨(localTwistEquiv d p i).symm P',fun g => ?_⟩
    apply (localTwistEquiv d p i).injective
    rw [localTwistEquiv_extension,quadraticTraceNegativeCocycle_val,AddEquiv.apply_symm_apply,
      map_sub,localTwistEquiv_galois,AddEquiv.apply_symm_apply]
    exact hP' g

end SelmerRank
