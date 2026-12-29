import SelmerRank.HigherArchCoordinates
import SelmerRank.HigherArchTorusDerivative

/-! Reindexing the entries of an archimedean matrix preserves additive
volume with the fixed normalization at complex places. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch HigherWeilDerivative
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {m n d : ℕ}

def mixedRows (m : ℕ) (x : (Fin m × Fin m) → mixedSpace K) :
    CubicWeilUnfold.Arch m K := fun v i j => mixedTuple (x (i,j)) v

def rowVolume (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  Measure.pi (fun v : InfinitePlace K => rowsMeasure m (mixedPlaceVolume v))

theorem mixedRows_preserving (m : ℕ) :
    MeasurePreserving (mixedRows (K:=K) m) volume (rowVolume K m) := by
  let flat := fun x : CubicWeilUnfold.Arch m K =>
    fun t : InfinitePlace K × (Fin m × Fin m) => x t.1 t.2.1 t.2.2
  let unflat := fun x : ∀ t : InfinitePlace K × (Fin m × Fin m), t.1.Completion =>
    fun v i j => x (v,i,j)
  have hf : Measurable flat := Measurable.of_eval fun t =>
    (measurable_pi_apply t.2.2).comp ((measurable_pi_apply t.2.1).comp (measurable_pi_apply t.1))
  have hu : Measurable unflat := Measurable.of_eval fun v => Measurable.of_eval fun i =>
    Measurable.of_eval fun j => measurable_pi_apply (v,i,j)
  have hm : Measurable (mixedRows (K:=K) m) := Measurable.of_eval fun v =>
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply v).comp (mixedTuple_measurable.comp (measurable_pi_apply (i,j)))
  refine ⟨hm,?_⟩
  let ν := Measure.pi (fun t : InfinitePlace K × (Fin m × Fin m) => mixedPlaceVolume t.1)
  have h₁ : Measure.map (flat ∘ mixedRows m) volume = ν := by
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply (hf.comp hm) (MeasurableSet.univ_pi hS)]
    have he : (flat ∘ mixedRows m) ⁻¹' Set.pi Set.univ S =
        Set.pi Set.univ (fun i => mixedTuple ⁻¹' Set.pi Set.univ (fun v => S (v,i))) := by
      ext x
      exact ⟨fun h i _ v _ => h (v,i) trivial,fun h t _ => h t.2 trivial t.1 trivial⟩
    rw [he,volume_pi_pi]
    conv_rhs => rw [Fintype.prod_prod_type_right]
    exact Finset.prod_congr rfl fun i _ => mixedTuple_volume_rect _ (fun v => hS (v,i))
  have h₂ : Measure.map flat (rowVolume K m) = ν := by
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hf (MeasurableSet.univ_pi hS)]
    have he : flat ⁻¹' Set.pi Set.univ S =
        Set.pi Set.univ (fun v => Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => S (v,i,j)))) := by
      ext x
      exact ⟨fun h v _ i _ j _ => h (v,i,j) trivial,fun h t _ => h t.1 trivial t.2.1 trivial t.2.2 trivial⟩
    rw [he,rowVolume,Measure.pi_pi,Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [rowsMeasure,Measure.pi_pi,Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _
  rw [←Measure.map_map hf hm] at h₁
  have h := congrArg (Measure.map unflat) (h₁.trans h₂.symm)
  rwa [Measure.map_map hu hf,Measure.map_map hu hf,show unflat ∘ flat = id from rfl,
    Measure.map_id,Measure.map_id] at h


def blockRows (e : Axis d ≃ Block m n) (x : Axis d → mixedSpace K) :
    CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K :=
  (mixedRows m (fun i => x (e.symm (.inl i))),mixedRows n (fun i => x (e.symm (.inr i))))

theorem blockRows_preserving (e : Axis d ≃ Block m n) :
    MeasurePreserving (blockRows (K:=K) e) volume ((rowVolume K m).prod (rowVolume K n)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : SigmaFinite (rowVolume K n) := by unfold rowVolume rowsMeasure vecMeasure; infer_instance
  have h := measurePreserving_piCongrLeft (fun _ => (volume : Measure (mixedSpace K))) e
  have h' := measurePreserving_sumPiEquivProdPi (fun _ : Block m n => (volume : Measure (mixedSpace K)))
  convert ((mixedRows_preserving (K:=K) m).prod (mixedRows_preserving n)).comp (h'.comp h) using 1
  funext x
  have he (i : Block m n) : MeasurableEquiv.piCongrLeft (fun _ => mixedSpace K) e x i =
      x (e.symm i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply,e.symm_apply_apply]
  apply Prod.ext
  · exact congrArg (mixedRows m) (funext fun i => (he (.inl i)).symm)
  · exact congrArg (mixedRows n) (funext fun i => (he (.inr i)).symm)

omit [NumberField K] in
theorem blockRows_pack (e : Axis d ≃ Block m n) (A : Matrix (Fin m) (Fin m) (mixedSpace K))
    (B : Matrix (Fin n) (Fin n) (mixedSpace K)) :
    blockRows e (packBlock e A B) =
      (fun v i j => mixedTuple (A i j) v,fun v i j => mixedTuple (B i j) v) := by
  simp [blockRows,packBlock]
  exact ⟨rfl,rfl⟩

end SelmerRank.HigherSiegel
