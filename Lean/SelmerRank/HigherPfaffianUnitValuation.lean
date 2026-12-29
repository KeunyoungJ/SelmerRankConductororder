import SelmerRank.HigherInertiaSpectral
import SelmerRank.HigherInertiaGlobal
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.RamificationGroup

/-! The whole absolute Galois group of the completion preserves the
extended valuation ring, and its invariants are the original integers. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField IsLocalRing
open scoped Classical NumberField Pointwise
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "E" => AlgebraicClosure (LocalField v)
local notation "O" => LocalIntegers v
attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra
local notation "w" => NormedField.valuation (K:=E)
local notation "A" => Valuation.valuationSubring (NormedField.valuation (K:=E))
local notation "H" => ValuationSubring.decompositionSubgroup F A

theorem unit_extension : Valuation.HasExtension (Valued.v (R:=F)) w :=
  ⟨(Valuation.isEquiv_iff_valuationSubring _ _).mpr (inertia_above_completion v).symm⟩

attribute [local instance] unit_extension

local instance unitAlgebra : Algebra O A :=
  Valuation.HasExtension.instAlgebra_valuationSubring (Valued.v (R:=F)) w

theorem unit_decomposition (σ : GaloisAut F) : σ ∈ H :=
  inertia_decomposition v σ (fun x => (spectralNorm_eq_of_equiv σ x).symm)

theorem unit_decomposition_top : H = ⊤ := by
  ext σ
  exact iff_of_true (unit_decomposition v σ) trivial

theorem unit_fixed (x : E) (h : ∀ σ : GaloisAut F, σ x = x) :
    ∃ y : F, algebraMap F E y = x := by
  have hx : x ∈ IntermediateField.fixedField (⊥ : IntermediateField F E).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    exact fun σ _ => h σ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hx
  exact IntermediateField.mem_bot.mp hx

theorem unit_invariant : Algebra.IsInvariant O A H := by
  constructor
  intro x hx
  obtain ⟨y,hy⟩ := unit_fixed v (x:E) (fun σ =>
    congrArg (fun z : A => (z:E)) (hx ⟨σ,unit_decomposition v σ⟩))
  have h : y ∈ O := by
    change y ∈ (Valued.v (R:=F)).valuationSubring
    rw [←inertia_above_completion]
    change algebraMap F E y ∈ A
    rw [hy]
    exact x.property
  exact ⟨⟨y,h⟩,Subtype.ext hy⟩

theorem unit_continuous [TopologicalSpace A] [DiscreteTopology A] : ContinuousSMul H A := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have hs := (stabilizer_isOpen_of_isIntegral (K:=F) (x:E)).preimage
    (continuous_subtype_val : Continuous (Subtype.val : H → GaloisAut F))
  convert hs using 1
  ext g
  simp only [Set.mem_preimage,SetLike.mem_coe,MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg (fun a : A => (a:E)) h,fun h => Subtype.ext h⟩


theorem unit_commuting : SMulCommClass H O A := by
  constructor
  intro g y x
  rw [Algebra.smul_def,Algebra.smul_def,smul_mul']
  congr 1
  apply Subtype.ext
  change g.val (algebraMap F E y.val) = algebraMap F E y.val
  exact g.val.commutes _

theorem unit_compact : CompactSpace H := by
  apply isCompact_iff_compactSpace.mp
  rw [unit_decomposition_top]
  exact isCompact_univ

theorem unit_integral : Algebra.IsIntegral O A := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul H A := unit_continuous v
  let : CompactSpace H := unit_compact v
  let : SMulCommClass H O A := unit_commuting v
  let : Algebra.IsInvariant O A H := unit_invariant v
  exact Algebra.IsInvariant.isIntegral_of_profinite (G:=H)


theorem unit_residue_closed {L : Type} [Field L] [IsAlgClosed L] (B : ValuationSubring L) :
    IsAlgClosed (ResidueField B) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  obtain ⟨q,hq,hdeg,hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f:=residue B) residue_surjective p) hm
  have hi : Function.Injective (algebraMap B L) := fun _ _ => Subtype.ext
  have hd : 0 < (q.map (algebraMap B L)).degree := by
    rw [Polynomial.degree_map_eq_of_injective hi,hdeg]
    exact Polynomial.degree_pos_of_irreducible hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ (ne_of_gt hd)
  have hint : IsIntegral B x := ⟨q,hmon,by rw [← Polynomial.eval_map]; exact hx⟩
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨residue B z,?_⟩
  rw [←hq,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  rw [Polynomial.IsRoot,←hz,Polynomial.eval_map,Polynomial.eval₂_at_apply] at hx
  rw [hi (hx.trans (map_zero _).symm),map_zero]

local instance unitResidueAlgebra : Algebra (ResidueField O) (ResidueField A) :=
  inferInstanceAs (Algebra (ResidueField (Valued.v (R:=F)).valuationSubring) (ResidueField A))

theorem unit_residue_closure : IsAlgClosure (ResidueField O) (ResidueField A) := by
  let : Algebra.IsIntegral O A := unit_integral v
  let : Algebra.IsIntegral O (ResidueField A) :=
    inferInstanceAs (Algebra.IsIntegral O (A ⧸ maximalIdeal A))
  let : IsScalarTower O (ResidueField O) (ResidueField A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral (ResidueField O) (ResidueField A) := Algebra.IsIntegral.tower_top O
  exact ⟨unit_residue_closed A, inferInstance⟩


local instance unitLiesOver : Ideal.LiesOver (maximalIdeal A) (maximalIdeal O) :=
  inferInstanceAs (Ideal.LiesOver (maximalIdeal A) (maximalIdeal (Valued.v (R:=F)).valuationSubring))

theorem unit_lift_residue_automorphism (σ : ResidueField A ≃ₐ[ResidueField O] ResidueField A) :
    ∃ τ : A ≃ₐ[O] A, ∀ x : A, residue A (τ x) = σ (residue A x) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul H A := unit_continuous v
  let : CompactSpace H := unit_compact v
  let : SMulCommClass H O A := unit_commuting v
  let : Algebra.IsInvariant O A H := unit_invariant v
  obtain ⟨t,ht⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G:=H)
    (maximalIdeal O) (maximalIdeal A) σ
  refine ⟨MulSemiringAction.toAlgEquiv O A t.val,fun x => ?_⟩
  exact congrArg (fun g => g (residue A x)) ht

theorem unit_frobenius_lift [Fintype (ResidueField O)] :
    ∃ τ : A ≃ₐ[O] A, ∀ x : A, residue A (τ x) = residue A x ^ Fintype.card (ResidueField O) := by
  let : IsAlgClosure (ResidueField O) (ResidueField A) := unit_residue_closure v
  exact unit_lift_residue_automorphism v
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField O) (ResidueField A))

end SelmerRank.HigherRecord
