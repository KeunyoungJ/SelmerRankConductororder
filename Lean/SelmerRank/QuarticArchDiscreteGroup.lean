import SelmerRank.QuarticArchAdjointEntry

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticBetaArchGroup_countable (q : QuarticAdelicClass K) : Countable (quarticBetaArchGroup q) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (Matrix (Fin 2) (Fin 2) K) := by
    change Countable (Fin 2→Fin 2→K)
    infer_instance
  let : Countable (GL (Fin 2) K) := Units.val_injective.countable
  let : Countable (PGL(Fin 2,K)) := ProjGenLinGroup.mk_surjective.countable
  let : Countable ((PGL(Fin 2,K))ᵐᵒᵖ) := MulOpposite.unop_injective.countable
  let f : quarticBetaGroup q→quarticBetaArchGroup q := fun g=>
    ⟨quarticRationalArchMap g.val,⟨g.val,g.property,rfl⟩⟩
  apply Function.Surjective.countable (f:=f)
  rintro ⟨g,hg⟩
  obtain ⟨u,hu,he⟩ := hg
  exact ⟨⟨u,hu⟩,Subtype.ext he⟩

def quarticBetaArchLatticeEntry (q : QuarticAdelicClass K)
    (g : quarticBetaArchGroup q) (i j r s : Fin 2) :
    idealLattice K (quarticCoefficientIdeal q 0) :=
  ⟨quarticArchAdjointMixedEntry g.val i j r s,by
    obtain ⟨u,hu,he⟩ := g.property
    rw [←he,quarticArchAdjointMixedEntry_rational,mem_idealLattice]
    exact ⟨_,quarticBeta_adjoint_mem q ⟨u,hu⟩ i j r s,rfl⟩⟩

theorem quarticBetaArchLatticeEntry_continuous (q : QuarticAdelicClass K) (i j r s : Fin 2) :
    Continuous (fun g : quarticBetaArchGroup q=>quarticBetaArchLatticeEntry q g i j r s) := by
  apply Continuous.subtype_mk
  exact (quarticArchAdjointMixedEntry_continuous i j r s).comp continuous_subtype_val

theorem quarticBetaArchLatticeEntry_one (q : QuarticAdelicClass K) (g : quarticBetaArchGroup q)
    (h : ∀ i j r s,quarticBetaArchLatticeEntry q g i j r s=quarticBetaArchLatticeEntry q 1 i j r s) :
    g=1 := by
  obtain ⟨u,hu,he⟩ := g.property
  have hu₁ : u.unop=1 := by
    apply projectiveAdjoint_eq_one_of_units
    intro i j
    apply Matrix.ext
    intro r s
    have h' := congrArg Subtype.val (h i j r s)
    change quarticArchAdjointMixedEntry g.val i j r s=quarticArchAdjointMixedEntry 1 i j r s at h'
    rw [←he,←quarticRationalArchMap.map_one,quarticArchAdjointMixedEntry_rational,
      quarticArchAdjointMixedEntry_rational] at h'
    exact mixedEmbedding_injective K (by simpa only [unop_one,projectiveAdjoint_one] using h')
  apply Subtype.ext
  rw [←he,show u=1 from unop_injective hu₁,map_one]
  rfl

/-- The arithmetic subgroup attached to each actual normalized
finite-adelic class is discrete in the infinite projective group. -/
theorem quarticBetaArchGroup_discrete (q : QuarticAdelicClass K) : DiscreteTopology (quarticBetaArchGroup q) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have hO (i j r s : Fin 2) : IsOpen {g : quarticBetaArchGroup q |
      quarticBetaArchLatticeEntry q g i j r s=quarticBetaArchLatticeEntry q 1 i j r s} :=
    (isOpen_discrete ({quarticBetaArchLatticeEntry q 1 i j r s} : Set (idealLattice K (quarticCoefficientIdeal q 0)))).preimage
      (quarticBetaArchLatticeEntry_continuous q i j r s)
  have he : ({1} : Set (quarticBetaArchGroup q))=
      {g | ∀ i j r s,quarticBetaArchLatticeEntry q g i j r s=quarticBetaArchLatticeEntry q 1 i j r s} := by
    ext g
    change g=1 ↔ _
    constructor
    · rintro rfl i j r s
      rfl
    · exact quarticBetaArchLatticeEntry_one q g
  rw [he]
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
    isOpen_iInter_of_finite fun r=>isOpen_iInter_of_finite fun s=>hO i j r s

end SelmerRank
