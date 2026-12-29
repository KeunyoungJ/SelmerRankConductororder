import SelmerRank.HigherLayerRegion
import SelmerRank.HigherShellTests

/-! The archimedean shell and both cuts are uniform in the height,
conductor parameter, content, and joint finite label. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant QuarticPoint QuarticArchChart HigherSiegel
variable {K : Type} [Field K] [NumberField K] {T : Type}
    (a : T → IntegralContent K) (X Z : T → ℝ)

theorem shell_region :
    UniformRegion (fun t => {x | quarticShellSlice (a t) (Z t) x}) := by
  let E := ((ℝ × ℝ) × ArchPair K) × ℝ
  let p : E →ₗ[ℝ] ArchPair K :=
    (LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)
  let lo : E →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ _ _).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _))
  let hi : E →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ _ _).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _))
  have hh := archHeight_definable.comp p
  refine UniformRegion.of_graph _ ((archDomain_definable.comp p).and
    ((RealExpRegion.le (.linear lo) hh).and (RealExpRegion.lt hh (.linear hi)))) (fun t => ?_)
  refine ⟨((excessNorm (a t))^12*Z t,(excessNorm (a t))^12*(2*Z t)),?_⟩
  ext x
  exact ⟨fun hx => ⟨0,hx⟩,fun ⟨_,hx⟩ => hx⟩

theorem shell_cut_region (F : (ℝ × ArchPair K) × ℝ → Prop) (hF : RealExpRegion _ F)
    (p : T → ℝ) :
    UniformRegion (fun t => shellBase F (a t) (Z t) (p t)) := by
  have h : UniformRegion (fun t => {x | ∃ v, F ((p t,x),v)}) :=
    UniformRegion.of_graph F hF (fun t => ⟨p t,rfl⟩)
  exact (shell_region a Z).inter h

variable {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hC : LocalConductorInput K)
    (c : ℕ) (l : T → Labels K (n+1) c)

def unitSet (t : T) :=
  shellBase quarticConductorCutGraph (a t) (Z t) (conductorParameter I b (a t) hC c (X t) (l t))

theorem unit_region : UniformRegion (unitSet a X Z I b hC c l) :=
  shell_cut_region a Z _ quarticConductorCutGraph_definable _

theorem unit_set_iff (t : T) (p : ArchPair K) :
    p ∈ unitSet a X Z I b hC c l t ↔
      quarticShellSlice (a t) (Z t) p ∧ conductorTest I b (a t) hC c (X t) (l t) p = 1 := by
  simp [unitSet,shellBase,conductorTest]

variable (R : LocalRootNumberInput hC) (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def cellSet (t : T) :=
  if cellLabelsAccept I b R H Γ i (a t) c (l t) then
    shellBase (quarticCellCutGraph H Γ i) (a t) (Z t) (quarticCellParameter H Γ i (a t) (X t))
  else ∅

theorem cell_region : UniformRegion (cellSet a X Z I b hC c l R H Γ i) :=
  (shell_cut_region a Z _ (quarticCellCutGraph_definable H Γ i) (fun t => quarticCellParameter H Γ i (a t) (X t))).guard _

theorem cell_set_iff (t : T) (p : ArchPair K) :
    p ∈ cellSet a X Z I b hC c l R H Γ i t ↔
      quarticShellSlice (a t) (Z t) p ∧ cellTest I b R H Γ i (a t) c (X t) (l t) p = 1 := by
  by_cases h : cellLabelsAccept I b R H Γ i (a t) c (l t)
  · simp [cellSet,h,shellBase,cellTest,cellWeight,ind,quarticCellCutGraph]
  · simp [cellSet,h,cellTest,cellWeight,ind]

theorem cell_set_volume (t : T) (hZ : 0 < Z t) :
    volume (cellSet a X Z I b hC c l R H Γ i t) =
      cellVolume I b (a t) hC c (X t) (Z t) R H Γ i (l t) := by
  by_cases h : cellLabelsAccept I b R H Γ i (a t) c (l t)
  · rw [cellSet,ite_eq_left h,cellVolume,cellWeight,ind,ite_eq_left h,one_mul,Measure.real_def,
      ENNReal.ofReal_toReal (shellBase_volume_ne_top (quarticCellCutGraph_definable H Γ i) (a t) _ hZ _)]
  · simp [cellSet,h,cellVolume,cellWeight,ind]

end SelmerRank.HigherRecord
