import SelmerRank.HigherWeilVector
import SelmerRank.HigherWeilExact


/-! Recover the total mass of the determinant window from the
pushforward of its nonzero marked vectors. The measure on the parameter
space is the sum of the restricted archimedean measures at each label. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilUnfold
open CubicWeilUnfold (Arch Regular window regular_measurable window_measurable)
open HigherWeilClasses (Q D D_measurable D_regular)

variable {n : ℕ} {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

open HigherWeilLattice (RationalVectors)

private abbrev Label (n : ℕ) (K : Type) [Field K] [NumberField K] := Q (n+1) K
private abbrev Base (n : ℕ) (K : Type) [Field K] [NumberField K] := Label n K × Arch (n+1) K

local instance labelSpace : MeasurableSpace (Label n K) := ⊤
local instance vectorSpace : MeasurableSpace (RationalVectors (n+1) K) := ⊤

local instance labelSingleton : MeasurableSingletonClass (Label n K) := ⟨fun _ => trivial⟩
local instance vectorSingleton : MeasurableSingletonClass (RationalVectors (n+1) K) := ⟨fun _ => trivial⟩

local instance labelCountable : Countable (Label n K) := by
  unfold Label
  infer_instance

local instance vectorCountable : Countable (RationalVectors (n+1) K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  unfold RationalVectors
  infer_instance

private def labelIdeals (p : Label n K) := HigherWeilClasses.A p

private def ideals (x : Base n K) := labelIdeals x.1

private def identityMatrix (n : ℕ) (K : Type) [Field K] : HigherWeilLattice.RegularMatrix (n+1) K :=
  ⟨fun _ => 1,fun _ => by rw [Matrix.det_one]; exact one_ne_zero⟩

private def total (G : Arch (n+1) K) : HigherWeilLattice.RegularMatrix (n+1) K :=
  if h : Regular G then ⟨fun v => Matrix.of (G v),h⟩ else identityMatrix n K

private def matrices (x : Base n K) := total x.2

private def V (p : Base n K × RationalVectors (n+1) K) : Coordinates (n+1) K :=
  HigherWeilLattice.vector (ideals p.1) (matrices p.1) p.2.val

private theorem V_measurable : Measurable (V (n:=n) (K:=K)) := by
  apply measurable_from_prod_countable_left
  intro z
  apply measurable_from_prod_countable_right
  intro p
  let d := HigherWeilLattice.vector (labelIdeals p) (identityMatrix n K) z.val
  have he : (fun G : Arch (n+1) K => V ((p,G),z)) =
      fun G => if Regular G then position (labelIdeals p) z.val G else d := by
    funext G
    by_cases hG : Regular G
    · rw [ite_eq_left hG,position_eq _ _ hG]
      simp only [V,matrices,ideals,total,dite_eq_left hG]
    · simp only [V,matrices,ideals,total,dite_eq_right hG,ite_eq_right hG,d]
  rw [he]
  exact Measurable.ite regular_measurable (position_measurable _ _) measurable_const

private theorem marked_measurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Countable X] [MeasurableSingletonClass X] [Countable Z]
    [MeasurableSingletonClass Z] (P : X → Z → Prop) :
    MeasurableSet {p : (X × Y) × Z | P p.1.1 p.2} := by
  have h : Measurable (fun p : (X × Y) × Z => (p.1.1,p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  exact (Set.to_countable {q : X × Z | P q.1 q.2}).measurableSet.preimage h

private theorem admitted_measurable :
    MeasurableSet (HigherWeilLattice.admitted (ideals (n:=n) (K:=K))) :=
  marked_measurable (X:=Label n K) (Y:=Arch (n+1) K) (Z:=RationalVectors (n+1) K)
    (fun p z => ∀ i, z.val i ∈ (labelIdeals p i).val)

private def band (p : Label n K) :=
  D p ∩ window (labelIdeals p) 1

private def parameterMeasure : Measure (Base n K) :=
  Measure.sum fun p : Label n K => Measure.map (Prod.mk p) ((archGauge K (n+1)).restrict (band p))

local instance gauge_sigma (v : InfinitePlace K) :
    SigmaFinite (CubicWeilArch.gauge (n+1) v.mult (mixedPlaceVolume v)) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

local instance gaugeSigma : SigmaFinite (archGauge K (n+1)) := by
  unfold archGauge
  infer_instance

local instance parameterSFinite : SFinite (parameterMeasure (n:=n) (K:=K)) := by
  unfold parameterMeasure
  infer_instance


private theorem parameter_univ :
    parameterMeasure (n:=n) (K:=K) univ =
      ∑' p : Q (n+1) K, archGauge K (n+1) (D p ∩ window (HigherWeilClasses.A p) 1) := by
  rw [parameterMeasure,Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro p
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ]
  rfl

private def event (B : Set (Coordinates (n+1) K)) :=
  V ⁻¹' B ∩ HigherWeilLattice.admitted (ideals (n:=n) (K:=K))

private theorem event_measurable {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B) :
    MeasurableSet (event B) :=
  (hB.preimage V_measurable).inter admitted_measurable

private theorem label_event  {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B)
    (p : Label n K) (z : RationalVectors (n+1) K) :
    (Measure.map (Prod.mk p) ((archGauge K (n+1)).restrict (band p)))
        ((fun x => (x,z)) ⁻¹' event B) =
      ∫⁻ G in src (p,z), test B (source (p,z)) z.val G ∂archGauge K (n+1) := by
  have he := (event_measurable hB).preimage (measurable_prodMk_right (y:=z))
  have hm := (window_measurable (source (p,z)) 1).inter
    (hB.preimage (position_measurable (source (p,z)) z.val))
  have hb : MeasurableSet (band p) := (D_measurable p).inter (window_measurable _ _)
  rw [Measure.map_apply measurable_prodMk_left he,Measure.restrict_apply' hb]
  unfold test
  rw [setLIntegral_indicator hm,setLIntegral_const,one_mul]
  apply congrArg (archGauge K (n+1))
  ext G
  change (V ((p,G),z) ∈ B ∧ VecMem (labelIdeals p) z.val) ∧
    G ∈ D p ∧ G ∈ window (labelIdeals p) 1 ↔
    (G ∈ window (labelIdeals p) 1 ∧ position (labelIdeals p) z.val G ∈ B) ∧
      VecMem (labelIdeals p) z.val ∧ G ∈ D p
  by_cases h : G ∈ D p
  · have hx : V ((p,G),z) = position (labelIdeals p) z.val G := by
      rw [position_eq _ _ (D_regular p h)]
      simp only [V,matrices,ideals,total,dite_eq_left (D_regular p h)]
    rw [hx]
    tauto
  · tauto

private theorem marked_map  {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B) :
    (Measure.map V (((parameterMeasure (n:=n) (K:=K)).prod Measure.count).restrict
      (HigherWeilLattice.admitted ideals))) B =
      ∑' a : Src n K, ∫⁻ G in src a, test B (source a) a.2.val G ∂archGauge K (n+1) := by
  rw [Measure.map_apply V_measurable hB,Measure.restrict_apply (hB.preimage V_measurable),
    Measure.prod_apply_symm ((hB.preimage V_measurable).inter admitted_measurable),lintegral_count,
    ENNReal.tsum_prod',ENNReal.tsum_comm]
  apply tsum_congr
  intro z
  rw [parameterMeasure,Measure.sum_apply_of_countable]
  exact tsum_congr fun p => label_event hB p z

theorem source_mass
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (he : ∀ B : Set (Coordinates (n+1) K), MeasurableSet B →
      (∑' a : Src n K, ∫⁻ G in src a, test B (source a) a.2.val G ∂archGauge K (n+1)) = C * volume B) :
    (∑' p : Q (n+1) K, archGauge K (n+1)
      (D p ∩ window (HigherWeilClasses.A p) 1)) = C := by
  rw [← parameter_univ]
  apply HigherWeilLattice.vector_pushforward (parameterMeasure (n:=n) (K:=K)) ideals matrices
    admitted_measurable V_measurable C hC
  ext B hB
  rw [Measure.smul_apply,smul_eq_mul,← he B hB]
  exact marked_map hB

end SelmerRank.HigherWeilUnfold
