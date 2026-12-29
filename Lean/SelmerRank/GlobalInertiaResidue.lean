import SelmerRank.QuarticRootInertia
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Valuation

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank
variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

def primeValuationRingMap (w : FinitePrime L) : 𝓞 L→+*(w.valuation L).valuationSubring :=
  (algebraMap (𝓞 L) L).codRestrict _ (fun a=>w.valuation_le_one a)

theorem primeValuationRingMap_residue_eq_zero (w : FinitePrime L) (a : 𝓞 L) :
    IsLocalRing.residue _ (primeValuationRingMap w a)=0 ↔ a∈w.asIdeal := by
  rw [IsLocalRing.residue_eq_zero_iff]
  change (primeValuationRingMap w a)∈IsLocalRing.maximalIdeal (w.valuation L).valuationSubring ↔ _
  exact (Valuation.mem_maximalIdeal_iff (v:=w.valuation L)).trans (w.valuation_lt_one_iff_mem a)

theorem globalInertia_integer_residue (w : FinitePrime L) (σ : w.asIdeal.inertia (L≃ₐ[K]L)) (a : 𝓞 L) :
    IsLocalRing.residue _ (primeValuationRingMap w (σ.val • a))=
      IsLocalRing.residue _ (primeValuationRingMap w a) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,primeValuationRingMap_residue_eq_zero]
  exact σ.property a

theorem globalInertia_integer_notMem (w : FinitePrime L) (σ : w.asIdeal.inertia (L≃ₐ[K]L))
    (a : 𝓞 L) (ha : a∉w.asIdeal) : σ.val • a∉w.asIdeal := by
  rw [← primeValuationRingMap_residue_eq_zero] at ha ⊢
  rwa [globalInertia_integer_residue w σ a]

theorem globalInertia_fraction (w : FinitePrime L) (σ : w.asIdeal.inertia (L≃ₐ[K]L))
    (x : L) (hx : w.valuation L x≤1) :
    w.valuation L (σ.val x)≤1 := by
  obtain ⟨n,d,hd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  have h := congrArg σ.val hd
  rw [map_mul] at h
  change σ.val x*algebraMap (𝓞 L) L (σ.val • (d:𝓞 L))=algebraMap (𝓞 L) L (σ.val • n) at h
  have hunit := (w.valuation_eq_one_iff_notMem (K:=L)).mpr (globalInertia_integer_notMem w σ d d.property)
  have hh := congrArg (w.valuation L) h
  rw [map_mul,hunit,mul_one] at hh
  rw [hh]
  exact w.valuation_le_one _

theorem globalInertia_fraction_residue (w : FinitePrime L) (σ : w.asIdeal.inertia (L≃ₐ[K]L))
    (x : L) (hx : w.valuation L x≤1) :
    IsLocalRing.residue (w.valuation L).valuationSubring ⟨σ.val x,globalInertia_fraction w σ x hx⟩=
      IsLocalRing.residue (w.valuation L).valuationSubring ⟨x,hx⟩ := by
  obtain ⟨n,d,hd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  let A := (w.valuation L).valuationSubring
  let φ := IsLocalRing.residue A
  let x₀ : A := ⟨x,hx⟩
  let x₁ : A := ⟨σ.val x,globalInertia_fraction w σ x hx⟩
  let a := primeValuationRingMap w
  have h0 : x₀*a d=a n := Subtype.ext hd
  have h := congrArg σ.val hd
  rw [map_mul] at h
  have h1 : x₁*a (σ.val • (d:𝓞 L))=a (σ.val • n) := Subtype.ext h
  have h0' := congrArg φ h0
  have h1' := congrArg φ h1
  rw [map_mul] at h0' h1'
  rw [globalInertia_integer_residue w σ d,globalInertia_integer_residue w σ n,← h0'] at h1'
  have hn : φ (a d)≠0 := (primeValuationRingMap_residue_eq_zero w d).not.mpr d.property
  exact mul_right_cancel₀ hn h1'

end SelmerRank
