import SelmerRank.ShaCorankFactors
import Mathlib.Algebra.Colimit.DirectLimit

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) (p : ℕ)

def selmerPowMap (i j : ℕ) (h : i ≤ j) :
    SelmerClasses W (p^i) →ₗ[ℤ] SelmerClasses W (p^j) :=
  (selmerRaise (pow_dvd_pow p h)).toIntLinearMap

instance selmerPow_directed : DirectedSystem (fun i : ℕ => SelmerClasses W (p^i)) (selmerPowMap W p · · ·) where
  map_self := by
    intro i x
    apply Subtype.ext
    change levelRaise (pow_dvd_pow p (le_refl i)) x.val = x.val
    induction x.val using Quotient.inductionOn with
    | _ a => rfl
  map_map := by
    intro k j i hij hjk x
    apply Subtype.ext
    change levelRaise (pow_dvd_pow p hjk) (levelRaise (pow_dvd_pow p hij) x.val) = levelRaise (pow_dvd_pow p (hij.trans hjk)) x.val
    induction x.val using Quotient.inductionOn with
    | _ a => rfl

/-- The direct limit of the actual finite power Selmer groups with
coefficient inclusions. The construction permits rational p-torsion
and noninjective transition maps. -/
abbrev InfiniteSelmer :=
  DirectLimit (fun i : ℕ => SelmerClasses W (p^i)) (selmerPowMap W p)

def infiniteSelmerOf (i : ℕ) : SelmerClasses W (p^i) →ₗ[ℤ] InfiniteSelmer W p :=
  DirectLimit.Module.of ℤ ℕ (fun i => SelmerClasses W (p^i)) (selmerPowMap W p) i

theorem infiniteSelmer_primary (x : InfiniteSelmer W p) : ∃ i : ℕ, p^i • x=0 := by
  induction x using DirectLimit.induction with
  | _ i x =>
    refine ⟨i,?_⟩
    change p^i • infiniteSelmerOf W p i x = 0
    rw [← map_nsmul,selmer_level_kills,map_zero]

def selmerPowToPrimarySha (i : ℕ) :
    SelmerClasses W (p^i) →ₗ[ℤ] primarySubgroup (PointSha W) p :=
  ((selmerToSha W (p^i)).codRestrict (primarySubgroup (PointSha W) p) (fun a => by
    change ∃ k : ℕ, p^k • selmerToSha W (p^i) a = 0
    exact ⟨i,selmerToSha_killed W (p^i) a⟩)).toIntLinearMap

theorem selmerPowToPrimarySha_compatible (i j : ℕ) (h : i ≤ j) (x : SelmerClasses W (p^i)) :
    selmerPowToPrimarySha W p j (selmerPowMap W p i j h x) = selmerPowToPrimarySha W p i x := by
  apply Subtype.ext
  apply Subtype.ext
  change levelRaise (dvd_zero (p^j)) (levelRaise (pow_dvd_pow p h) x.val) = levelRaise (dvd_zero (p^i)) x.val
  induction x.val using Quotient.inductionOn with
  | _ a => rfl

def infiniteSelmerToPrimarySha : InfiniteSelmer W p →ₗ[ℤ] primarySubgroup (PointSha W) p :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap W p) (selmerPowToPrimarySha W p)
    (selmerPowToPrimarySha_compatible W p)

theorem infiniteSelmerToPrimarySha_of (i : ℕ) (x : SelmerClasses W (p^i)) :
    infiniteSelmerToPrimarySha W p (infiniteSelmerOf W p i x) = selmerPowToPrimarySha W p i x := rfl

theorem infiniteSelmerToPrimarySha_surjective
    (hdiv : ∀ i : ℕ, ∀ Q : GeometricPoints W, ∃ P, p^i • P=Q) :
    Function.Surjective (infiniteSelmerToPrimarySha W p) := by
  intro a
  obtain ⟨i,hi⟩ := a.property
  let b : shaTorsion W (p^i) := ⟨a.val,hi⟩
  obtain ⟨x,hx⟩ := selmerToShaTorsion_surjective W (p^i) (hdiv i) b
  refine ⟨infiniteSelmerOf W p i x,?_⟩
  rw [infiniteSelmerToPrimarySha_of]
  apply Subtype.ext
  change selmerToSha W (p^i) x = a.val
  exact congrArg Subtype.val hx

/-- The kernel consists of classes represented by the finite-level
Kummer image. This is exactness in the actual direct limit. -/
theorem infiniteSelmer_kernel (hdiv : ∀ i : ℕ, DivisionPointInput W (p^i))
    (a : InfiniteSelmer W p) :
    infiniteSelmerToPrimarySha W p a = 0 ↔
      ∃ (i : ℕ) (x : DivisionQuotient W.toAffine.Point (p^i)),
        a = infiniteSelmerOf W p i (kummerToSelmer W (hdiv i) x) := by
  constructor
  · induction a using DirectLimit.induction with
    | _ i a =>
      change infiniteSelmerToPrimarySha W p (infiniteSelmerOf W p i a) = 0 → _
      rw [infiniteSelmerToPrimarySha_of]
      intro ha
      have hz := congrArg Subtype.val ha
      obtain ⟨x,hx⟩ := sha_zero_mem_kummer W (p^i) (hdiv i) a hz
      exact ⟨i,x,congrArg (infiniteSelmerOf W p i) hx.symm⟩
  · rintro ⟨i,x,rfl⟩
    rw [infiniteSelmerToPrimarySha_of]
    exact Subtype.ext (kummerToSelmer_sha_zero W (p^i) (hdiv i) x)

end SelmerRank
