import SelmerRank.WeightedMeasureCover

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Set
open scoped Classical Topology ENNReal

namespace SelmerRank
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] [Finite I]

/-- Disjointness and coverage of a compact fiber persist on an open
base neighborhood when the pieces are clopen. -/
theorem compactFiber_disjoint_cover (π : X→Y) (hπ : Continuous π)
    (p : Y) (A : I→Set X) (hA : ∀ i,IsClopen (A i)) (Z : Set X) (hZ : IsOpen Z)
    (hc : ∀ x,π x=p→x∈Z ∨ ∃ i,x∈A i)
    (hd : ∀ i j,i≠j→∀ x,π x=p→x∈A i→x∈A j→False) :
    ∃ V : Set Y,IsOpen V ∧ p∈V ∧
      (∀ x,π x∈V→x∈Z ∨ ∃ i,x∈A i) ∧
      Pairwise (Function.onFun Disjoint (fun i=>A i∩π ⁻¹' V)) := by
  let B : Set X := ⋃ a : {ij : I×I // ij.1≠ij.2},A a.val.1∩A a.val.2
  have hB : IsClosed B := isClosed_iUnion_of_finite fun a=>(hA a.val.1).isClosed.inter (hA a.val.2).isClosed
  let U := (Z∪⋃ i,A i)\B
  have hU : IsOpen U := (hZ.union (isOpen_iUnion fun i=>(hA i).isOpen)).sdiff hB
  have hu : π ⁻¹' {p}⊆U := by
    intro x hx
    have hx' : π x=p := hx
    refine ⟨(hc x hx').imp_right (fun h=>Set.mem_iUnion.mpr h),?_⟩
    intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact hd i.val.1 i.val.2 i.property x hx' hi.1 hi.2
  obtain ⟨V,hVo,hVp,hV⟩ := compactFiber_open_cover π hπ p U hU hu
  refine ⟨V,hVo,hVp,?_,?_⟩
  · intro x hx
    exact (hV hx).1.imp_right Set.mem_iUnion.mp
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hi,hx⟩ ⟨hj,_⟩
    exact (hV hx).2 (Set.mem_iUnion.mpr ⟨⟨(i,j),hij⟩,hi,hj⟩)

variable {Z : Type} [MeasurableSpace Z]

theorem withDensity_restrict_eq_of_zero_outside (μ : Measure Z) (w : Z→ℝ≥0∞)
    {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A⊆B)
    (hz : ∀ x∈B,x∉A→w x=0) :
    (μ.restrict A).withDensity w=(μ.restrict B).withDensity w := by
  rw [←withDensity_indicator hA,←withDensity_indicator hB]
  congr 1
  funext x
  by_cases ha : x∈A
  · rw [Set.indicator_of_mem ha,Set.indicator_of_mem (hAB ha)]
  · rw [Set.indicator_of_notMem ha]
    by_cases hb : x∈B
    · rw [Set.indicator_of_mem hb,hz x hb ha]
    · rw [Set.indicator_of_notMem hb]

end SelmerRank
