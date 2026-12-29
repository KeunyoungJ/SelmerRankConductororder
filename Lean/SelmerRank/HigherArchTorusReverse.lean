import SelmerRank.HigherArchTorusImage

/-! The smooth lifts lie on the same central fibers as the Borel
representatives at both levels. The translation is chosen pointwise. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem center_translate {T H G : Type} [Group T] [Group H] [Group G]
    (z : T →* H) (p : H →* G) (hp : p.ker = z.range) (x y : H) (e : p x = p y) :
    ∃ t, ∀ b, x * z (t*b) = y * z b := by
  have h : x⁻¹*y ∈ p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  rw [hp] at h
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun b => by rw [map_mul,ht,←mul_assoc,mul_inv_cancel_left]⟩

theorem unit_reverse_four (a : TorusArch K) (t : Space 18 K) (ht : t ∈ pointDomain torusFour K) :
    ∃ c : TorusArch K, ∀ b, borelRowsFour (a,pointFour t,c*b) = unitRows torusFour (a,t,b) := by
  have h (v : InfinitePlace K) :
      ∃ c, ∀ b, (QuadricWeilSection.section_all (F:=v.Completion)).choose (pointFour t v) *
        QuadricWeilGroup.central (c*b) =
        (show QuadricWeilGroup.Kernel v.Completion from QuadricIntegralGroup.correct
          (QuadricIntegralChart.pair (archEval v ∘ t) (ht v))) *
          QuadricWeilGroup.central b := by
    apply center_translate _ _ QuadricWeilGroup.project_ker
    rw [(QuadricWeilSection.section_all (F:=v.Completion)).choose_spec.2]
    exact congrFun (pointMap_eq torusFour (fun _ u ha hb => QuadricIntegralChart.point u ⟨ha,hb⟩) t ht) v
  choose c hc using h
  refine ⟨c,fun b => ?_⟩
  apply Prod.ext <;> funext v
  · have h₁ := (input_rows torusFour (torusValue a) t (torusValue b) v).1
    rw [torus_value_eval,torus_value_eval] at h₁
    have h₂ := (lift_entries_four (a v) (b v) (archEval v ∘ t) (ht v)).1
    exact (congrArg (fun g : QuadricWeilGroup.Kernel v.Completion => (QuadricWeilGroup.split (a v) * g.val).1.val) (hc v (b v))).trans (h₂.trans h₁.symm)
  · have h₁ := (input_rows torusFour (torusValue a) t (torusValue b) v).2
    rw [torus_value_eval] at h₁
    have h₂ := (lift_entries_four (a v) (b v) (archEval v ∘ t) (ht v)).2
    exact (congrArg (fun g : QuadricWeilGroup.Kernel v.Completion => (QuadricWeilGroup.split (a v) * g.val).2.val) (hc v (b v))).trans (h₂.trans h₁.symm)

theorem unit_reverse_five (a : TorusArch K) (t : Space 48 K) (ht : t ∈ pointDomain torusFive K) :
    ∃ c : TorusArch K, ∀ b, borelRowsFive (a,pointFive t,c*b) = unitRows torusFive (a,t,b) := by
  have h (v : InfinitePlace K) :
      ∃ c, ∀ b, (PfaffianWeilSection.section_all (F:=v.Completion)).choose (pointFive t v) *
        PfaffianWeilGroup.central (c*b) =
        (show PfaffianWeilGroup.Kernel v.Completion from PfaffianIntegralGroup.correct
          (PfaffianIntegralChart.pair (archEval v ∘ t) (ht v))) *
          PfaffianWeilGroup.central b := by
    apply center_translate _ _ PfaffianWeilGroup.project_ker
    rw [(PfaffianWeilSection.section_all (F:=v.Completion)).choose_spec.2]
    exact congrFun (pointMap_eq torusFive (fun _ u ha hb => PfaffianIntegralChart.point u ⟨ha,hb⟩) t ht) v
  choose c hc using h
  refine ⟨c,fun b => ?_⟩
  apply Prod.ext <;> funext v
  · have h₁ := (input_rows torusFive (torusValue a) t (torusValue b) v).1
    rw [torus_value_eval,torus_value_eval] at h₁
    have h₂ := (lift_entries_five (a v) (b v) (archEval v ∘ t) (ht v)).1
    exact (congrArg (fun g : PfaffianWeilGroup.Kernel v.Completion => (PfaffianWeilGroup.split (a v) * g.val).2.val) (hc v (b v))).trans (h₂.trans h₁.symm)
  · have h₁ := (input_rows torusFive (torusValue a) t (torusValue b) v).2
    rw [torus_value_eval] at h₁
    have h₂ := (lift_entries_five (a v) (b v) (archEval v ∘ t) (ht v)).2
    exact (congrArg (fun g : PfaffianWeilGroup.Kernel v.Completion => (PfaffianWeilGroup.split (a v) * g.val).1.val) (hc v (b v))).trans (h₂.trans h₁.symm)
end SelmerRank.HigherSiegel
