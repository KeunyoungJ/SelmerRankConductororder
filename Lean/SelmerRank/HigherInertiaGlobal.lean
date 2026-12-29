import SelmerRank.HigherInertiaProfinite
import SelmerRank.InertiaComparison
import Mathlib.FieldTheory.Galois.Profinite

/-! Restrict absolute inertia to a finite normal subfield using
the profinite residue automorphism theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (L : IntermediateField K (AlgebraicClosure K))
local notation "G" => GaloisAut K
local notation "H" => L.fixingSubgroup
local notation "S" => 𝓞 (AlgebraicClosure K)

theorem inertia_global_invariant : Algebra.IsInvariant (𝓞 L) S (H) := by
  constructor
  intro x hx
  have h : (x:AlgebraicClosure K) ∈ IntermediateField.fixedField (H) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    exact congrArg (fun a : S => (a:AlgebraicClosure K)) (hx ⟨g,hg⟩)
  rw [InfiniteGalois.fixedField_fixingSubgroup L] at h
  let a : L := ⟨x,h⟩
  have ha : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B:=AlgebraicClosure K)).mp x.property
  exact ⟨⟨a,ha⟩,rfl⟩

omit [NumberField K] in
theorem inertia_global_continuous [TopologicalSpace (𝓞 (AlgebraicClosure K))]
    [DiscreteTopology (𝓞 (AlgebraicClosure K))] :
    ContinuousSMul (H) S := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have hs := (stabilizer_isOpen_of_isIntegral (K:=K) (x:AlgebraicClosure K)).preimage
    (continuous_subtype_val : Continuous (Subtype.val : H → G))
  convert hs using 1
  ext g
  simp only [Set.mem_preimage,SetLike.mem_coe,MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg (fun a : S => (a:AlgebraicClosure K)) h,fun h => Subtype.ext h⟩

theorem inertia_global_lift [NumberField L] [IsGalois K L] (q : Ideal S) [q.IsPrime]
    (σ : (q.under (𝓞 L)).inertia (L ≃ₐ[K] L)) :
    ∃ τ : G, τ ∈ q.inertia G ∧ τ.restrictNormal L = σ.val := by
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let : ContinuousSMul (H) S := inertia_global_continuous L
  let : CompactSpace (H) := isCompact_iff_compactSpace.mp
    (L.fixingSubgroup_isClosed.isCompact)
  let : Algebra.IsInvariant (𝓞 L) S (H) := inertia_global_invariant L
  let f : G →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective _
  have hk : H ≤ f.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext x
    change algebraMap L (AlgebraicClosure K) (g.restrictNormal L x) = x.val
    rw [AlgEquiv.restrictNormal_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x x.property
  have he (g : G) (x : 𝓞 L) : algebraMap (𝓞 L) S (f g • x) = g • algebraMap (𝓞 L) S x := by
    apply Subtype.ext
    exact AlgEquiv.restrictNormal_commutes g L (x:L)
  exact inertia_lift_profinite f (H) (q.under (𝓞 L)) q hf hk he σ.property

end SelmerRank.HigherRecord
