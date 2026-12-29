import SelmerRank.CubicWeilVector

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

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

open CubicWeilValue

private abbrev Label (K : Type) [Field K] [NumberField K] := CubicAdelicClass K × Cl K
private abbrev Base (K : Type) [Field K] [NumberField K] := Label K × Arch 3 K

local instance labelSpace : MeasurableSpace (Label K) := ⊤
local instance vectorSpace : MeasurableSpace (RationalVectors K) := ⊤

local instance labelSingleton : MeasurableSingletonClass (Label K) := ⟨fun _ => trivial⟩
local instance vectorSingleton : MeasurableSingletonClass (RationalVectors K) := ⟨fun _ => trivial⟩

local instance labelCountable : Countable (Label K) := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  unfold Label
  infer_instance

local instance vectorCountable : Countable (RationalVectors K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  unfold RationalVectors
  infer_instance

private def labelIdeals (p : Label K) := tuple₃ p.1 p.2

private def ideals (x : Base K) := labelIdeals x.1

private def identityMatrix (K : Type) [Field K] : CubicWeilLattice.RegularMatrix K :=
  ⟨fun _ => 1,fun _ => by rw [Matrix.det_one]; exact one_ne_zero⟩

private def total (G : Arch 3 K) : CubicWeilLattice.RegularMatrix K :=
  if h : Regular G then ⟨fun v => Matrix.of (G v),h⟩ else identityMatrix K

private def A (x : Base K) := total x.2

private def V (p : Base K × RationalVectors K) : Coordinates K :=
  CubicWeilLattice.vector (ideals p.1) (A p.1) p.2.val

private theorem V_measurable : Measurable (V (K:=K)) := by
  apply measurable_from_prod_countable_left
  intro z
  apply measurable_from_prod_countable_right
  intro p
  let d := CubicWeilLattice.vector (labelIdeals p) (identityMatrix K) z.val
  have he : (fun G : Arch 3 K => V ((p,G),z)) =
      fun G => if Regular G then position (labelIdeals p) z.val G else d := by
    funext G
    by_cases hG : Regular G
    · rw [ite_eq_left hG,position_eq _ _ hG]
      simp only [V,A,ideals,total,dite_eq_left hG]
    · simp only [V,A,ideals,total,dite_eq_right hG,ite_eq_right hG,d]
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
    MeasurableSet (CubicWeilLattice.admitted (ideals (K:=K))) :=
  marked_measurable (X:=Label K) (Y:=Arch 3 K) (Z:=RationalVectors K)
    (fun p z => ∀ i, z.val i ∈ (labelIdeals p i).val)

private def band (F : Family₃ K) (p : Label K) :=
  D₃ F p.1 ∩ window (labelIdeals p) 1

private def parameterMeasure (F : Family₃ K) : Measure (Base K) :=
  Measure.sum fun p : Label K => Measure.map (Prod.mk p) ((archGauge K 3).restrict (band F p))

local instance gauge_sigma (v : InfinitePlace K) :
    SigmaFinite (CubicWeilArch.gauge 3 v.mult (mixedPlaceVolume v)) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

local instance gaugeSigma : SigmaFinite (archGauge K 3) := by
  unfold archGauge
  infer_instance

local instance parameterSFinite (F : Family₃ K) : SFinite (parameterMeasure F) := by
  unfold parameterMeasure
  infer_instance


private theorem parameter_univ (F : Family₃ K) :
    parameterMeasure F univ =
      ∑' p : CubicAdelicClass K × Cl K, archGauge K 3 (D₃ F p.1 ∩ window (tuple₃ p.1 p.2) 1) := by
  rw [parameterMeasure,Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro p
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ]
  rfl

private def event (B : Set (Coordinates K)) :=
  V ⁻¹' B ∩ CubicWeilLattice.admitted (ideals (K:=K))

private theorem event_measurable {B : Set (Coordinates K)} (hB : MeasurableSet B) :
    MeasurableSet (event B) :=
  (hB.preimage V_measurable).inter admitted_measurable

private theorem label_event (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) {B : Set (Coordinates K)} (hB : MeasurableSet B)
    (p : Label K) (z : RationalVectors K) :
    (Measure.map (Prod.mk p) ((archGauge K 3).restrict (band F p)))
        ((fun x => (x,z)) ⁻¹' event B) =
      ∫⁻ G in src F (p,z), test B (source (p,z)) z.val G ∂archGauge K 3 := by
  have he := (event_measurable hB).preimage (measurable_prodMk_right (y:=z))
  have hm := (window_measurable (source (p,z)) 1).inter
    (hB.preimage (position_measurable (source (p,z)) z.val))
  have hb : MeasurableSet (band F p) := (D₃_measurable F hF p.1).inter (window_measurable _ _)
  rw [Measure.map_apply measurable_prodMk_left he,Measure.restrict_apply' hb]
  unfold test
  rw [setLIntegral_indicator hm,setLIntegral_const,one_mul]
  apply congrArg (archGauge K 3)
  ext G
  change (V ((p,G),z) ∈ B ∧ VecMem (labelIdeals p) z.val) ∧
    G ∈ D₃ F p.1 ∧ G ∈ window (labelIdeals p) 1 ↔
    (G ∈ window (labelIdeals p) 1 ∧ position (labelIdeals p) z.val G ∈ B) ∧
      VecMem (labelIdeals p) z.val ∧ G ∈ D₃ F p.1
  by_cases h : G ∈ D₃ F p.1
  · have hx : V ((p,G),z) = position (labelIdeals p) z.val G := by
      rw [position_eq _ _ h.1]
      simp only [V,A,ideals,total,dite_eq_left h.1]
    rw [hx]
    tauto
  · tauto

private theorem marked_map (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) {B : Set (Coordinates K)} (hB : MeasurableSet B) :
    (Measure.map V (((parameterMeasure F).prod Measure.count).restrict
      (CubicWeilLattice.admitted ideals))) B =
      ∑' a : Src K, ∫⁻ G in src F a, test B (source a) a.2.val G ∂archGauge K 3 := by
  rw [Measure.map_apply V_measurable hB,Measure.restrict_apply (hB.preimage V_measurable),
    Measure.prod_apply_symm ((hB.preimage V_measurable).inter admitted_measurable),lintegral_count,
    ENNReal.tsum_prod',ENNReal.tsum_comm]
  apply tsum_congr
  intro z
  rw [parameterMeasure,Measure.sum_apply_of_countable]
  exact tsum_congr fun p => label_event F hF hB p z

theorem source_mass (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (he : ∀ B : Set (Coordinates K), MeasurableSet B →
      (∑' a : Src K, ∫⁻ G in src F a, test B (source a) a.2.val G ∂archGauge K 3) = C * volume B) :
    (∑' p : CubicAdelicClass K × Cl K, archGauge K 3
      (D₃ F p.1 ∩ window (tuple₃ p.1 p.2) 1)) = C := by
  rw [← parameter_univ]
  apply CubicWeilLattice.vector_pushforward (parameterMeasure F) ideals A
    admitted_measurable V_measurable C hC
  ext B hB
  rw [Measure.smul_apply,smul_eq_mul,← he B hB]
  exact marked_map F hF hB

end SelmerRank.CubicWeilUnfold
