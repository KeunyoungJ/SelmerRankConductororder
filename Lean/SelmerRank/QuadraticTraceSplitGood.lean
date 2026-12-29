import SelmerRank.QuadraticTraceLocalGood
import SelmerRank.QuadraticConjugatePullback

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

/-- A split place has two conjugate local coboundaries. Their sum
and signed difference are the two actual trace Kummer witnesses. -/
theorem quadraticTrace_localGood_split (τ : GaloisAut K) (hτ : bit χ τ=1)
    (hs : ∀ g : GaloisAut F, bit χ (r g)=0)
    (c : TorsionCocycle (W⁄LQ) m)
    (hlocal : ∃ P : ExtensionGeometricPoints (L:=F) W, ∀ g : GaloisAut F,
      e (quadraticPullbackCocycle d h W m c ⟨r g,hs g⟩) = η g P-P)
    (hconj : ∃ Q : ExtensionGeometricPoints (L:=F) W, ∀ g : GaloisAut F,
      e (ρ τ (quadraticPullbackCocycle d h W m c (conjugateKernelElement χ τ ⟨r g,hs g⟩))) =
        η g Q-Q) :
    LocalKummerCondition W i (quadraticTracePositiveCocycle d h p m τ hτ c) ∧
      LocalKummerCondition V i (quadraticTraceNegativeCocycle d h p m τ hτ c) := by
  obtain ⟨P,hP⟩ := hlocal
  obtain ⟨Q,hQ⟩ := hconj
  let C := quadraticPullbackCocycle d h W m c
  have hplus := transfer_local_coboundary_split χ ρ r η e τ hτ hs C P Q hP
    (fun g => hQ g)
  have hPT : ∀ g : GaloisAut F, e (C ⟨r g,hs g⟩) =
      signTwist χl η g P-P := by
    intro g
    rw [signTwist_apply]
    change e (C ⟨r g,hs g⟩) = bitSign (bit χ (r g)) • η g P-P
    rw [hs,bitSign_zero,one_smul]
    exact hP g
  have hQT (g : GaloisAut F) :
      e (signTwist χ ρ τ (C (conjugateKernelElement χ τ ⟨r g,hs g⟩))) =
        signTwist χl η g (-Q)-(-Q) := by
    rw [signTwist_apply,hτ,bitSign_one,neg_one_smul,map_neg,hQ,signTwist_apply]
    change -(η g Q-Q) = bitSign (bit χ (r g)) • η g (-Q)-(-Q)
    rw [hs,bitSign_zero,one_smul,map_neg]
    abel
  have hminus := transfer_local_coboundary_split χ (signTwist χ ρ) r (signTwist χl η) e
    τ hτ hs C P (-Q) hPT (fun g => hQT g)
  constructor
  · apply (localKummerCondition_iff_coboundary W i _).mpr
    exact ⟨P+Q,fun g => by rw [quadraticTracePositiveCocycle_val]; exact hplus g⟩
  · apply (localKummerCondition_iff_coboundary V i _).mpr
    refine ⟨(localTwistEquiv d p i).symm (P-Q),fun g => ?_⟩
    apply (localTwistEquiv d p i).injective
    rw [localTwistEquiv_extension,quadraticTraceNegativeCocycle_val,AddEquiv.apply_symm_apply,
      map_sub,localTwistEquiv_galois,AddEquiv.apply_symm_apply]
    have hg := hminus g
    rw [signTwist_apply] at hg
    change e (transfer χ τ hτ (signTwist χ ρ) C (r g)) =
      bitSign (bit χl g) • extensionGaloisMap W g (P+ -Q)-(P+ -Q) at hg
    simpa only [sub_eq_add_neg] using hg

end SelmerRank
