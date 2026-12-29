import SelmerRank.GeometricTwistAction
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))

local notation "L" => QuadraticField d h
local notation "χ" => quadraticGaloisCharacter d

/-- Use the algebraic closure of the quadratic field without choosing a
second geometric root. -/
def quadraticClosureEquiv : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
  (IsAlgClosure.equivOfAlgebraic K L _ _).symm

local notation "e" => quadraticClosureEquiv d h
local notation "r" => algebraMap L (AlgebraicClosure L) (quadraticRoot d h)

theorem quadraticClosureEquiv_root :
    e (geometricSquareRoot d) = r ∨ e (geometricSquareRoot d) = -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,geometricSquareRoot_sq,(e).commutes,← map_pow,quadraticRoot_sq,← IsScalarTower.algebraMap_apply]

theorem quadraticRestriction_mem_ker (σ : GaloisAut L) :
    restriction (e).toAlgHom σ ∈ (χ).ker := by
  apply (quadraticGaloisCharacter_ker d _).mpr
  apply (e).injective
  change (e).toAlgHom (restriction (e).toAlgHom σ (geometricSquareRoot d)) = e (geometricSquareRoot d)
  rw [restriction_commutes]
  change σ (e (geometricSquareRoot d)) = e (geometricSquareRoot d)
  rcases quadraticClosureEquiv_root d h with hs|hs <;> rw [hs]
  · exact σ.commutes _
  · rw [map_neg,σ.commutes]

def quadraticRestriction : GaloisAut L →* (χ).ker :=
  (restriction (e).toAlgHom).codRestrict _ (quadraticRestriction_mem_ker d h)

theorem quadraticRestriction_injective : Function.Injective (quadraticRestriction d h) := by
  intro σ τ he
  ext x
  obtain ⟨y,rfl⟩ := (e).surjective x
  have hs : restriction (e).toAlgHom σ = restriction (e).toAlgHom τ := congrArg Subtype.val he
  change σ ((e).toAlgHom y) = τ ((e).toAlgHom y)
  rw [← restriction_commutes,← restriction_commutes,hs]

theorem quadraticRestriction_surjective : Function.Surjective (quadraticRestriction d h) := by
  intro σ
  let t : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L := ((e).symm.trans σ.val).trans e
  have ht : t (e (geometricSquareRoot d)) = e (geometricSquareRoot d) := by
    change e (σ.val ((e).symm (e (geometricSquareRoot d)))) = _
    rw [(e).symm_apply_apply,(quadraticGaloisCharacter_ker d _).mp σ.property]
  have hroot : t r = r := by
    rcases quadraticClosureEquiv_root d h with hs|hs
    · rwa [hs] at ht
    · rw [hs,map_neg,neg_inj] at ht
      exact ht
  let j : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L _
  have hc : t.toAlgHom.comp j = j := by
    apply AdjoinRoot.algHom_ext
    exact hroot
  let u : GaloisAut L := AlgEquiv.ofRingEquiv (f:=t.toRingEquiv) (fun x => DFunLike.congr_fun hc x)
  refine ⟨u,?_⟩
  apply Subtype.ext
  ext x
  apply (e).injective
  change (e).toAlgHom (restriction (e).toAlgHom u x) = e (σ.val x)
  rw [restriction_commutes]
  change e (σ.val ((e).symm (e x))) = _
  rw [(e).symm_apply_apply]

def quadraticRestrictionEquiv : GaloisAut L ≃* (χ).ker :=
  MulEquiv.ofBijective (quadraticRestriction d h)
    ⟨quadraticRestriction_injective d h,quadraticRestriction_surjective d h⟩

theorem quadraticRestriction_continuous : Continuous (quadraticRestriction d h) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := (e).toAlgHom.toAlgebra
  have hc := (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous
  exact hc.subtype_mk _

def quadraticRestrictionHomeomorph : GaloisAut L ≃ₜ (χ).ker := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let : IsGalois L (AlgebraicClosure L) := inferInstance
  let : CompactSpace (GaloisAut L) := inferInstance
  exact (quadraticRestriction_continuous d h).homeoOfEquivCompactToT2 (f:=(quadraticRestrictionEquiv d h).toEquiv)

theorem quadraticRestrictionEquiv_continuous :
    Continuous (quadraticRestrictionEquiv d h) := quadraticRestriction_continuous d h

theorem quadraticRestrictionEquiv_symm_continuous :
    Continuous (quadraticRestrictionEquiv d h).symm :=
  (quadraticRestrictionHomeomorph d h).symm.continuous

end SelmerRank
