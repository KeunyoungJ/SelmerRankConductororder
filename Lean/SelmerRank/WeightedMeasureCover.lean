import SelmerRank.FiniteCoverMultiplicity
import SelmerRank.CompactFiberPersistence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators Topology

namespace SelmerRank

section LocalConstancy
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y] [Finite I]

theorem finiteClopenCover_card_locallyConstant (A : I→Set X) (hA : ∀ i,IsClopen (A i)) :
    IsLocallyConstant (fun x=>Nat.card {i : I // x∈A i}) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h : ∀ᶠ y in 𝓝 x,∀ i,y∈A i↔x∈A i := by
    apply eventually_all.mpr
    intro i
    by_cases hx : x∈A i
    · exact ((hA i).isOpen.eventually_mem hx).mono (fun _ hy=>iff_of_true hy hx)
    · exact ((hA i).isClosed.isOpen_compl.eventually_mem hx).mono (fun _ hy=>iff_of_false hy hx)
  exact h.mono (fun _ hy=>Nat.card_congr (Equiv.subtypeEquivRight hy))

theorem finiteClopenCover_section_persist (A : I→Set X) (hA : ∀ i,IsClopen (A i))
    (s : Y→X) (p : Y) (hs : ContinuousAt s p) (D : Set Y) (hD : D∈𝓝 p)
    (m : Y→ℕ) (hm : ∀ y∈D,Nat.card {i : I // s y∈A i}=m y) :
    ∀ᶠ y in 𝓝 p,y∈D ∧ m y=m p := by
  have he := (finiteClopenCover_card_locallyConstant A hA).eventually_eq (s p)
  filter_upwards [hD,hs.eventually he] with y hy he'
  exact ⟨hy,(hm y hy).symm.trans (he'.trans (hm p (mem_of_mem_nhds hD)))⟩

theorem finiteClopenCover_fiber_persist (A : I→Set X) (hA : ∀ i,IsClopen (A i))
    (B : Set X) (π : X→Y) (s : Y→X) (p : Y) (hs : ContinuousAt s p)
    (D : Set Y) (hD : D∈𝓝 p) (hsec : ∀ y∈D,s y∈B ∧ π (s y)=y)
    (m : Y→ℕ) (hm : ∀ x∈B,Nat.card {i : I // x∈A i}=m (π x)) :
    ∃ V : Set Y,IsOpen V ∧ p∈V ∧ V⊆D ∧ (∀ y∈V,m y=m p) ∧
      ∀ x∈B,π x∈V → Nat.card {i : I // x∈A i}=m p := by
  have hc : ∀ y∈D,Nat.card {i : I // s y∈A i}=m y := by
    intro y hy
    rw [hm _ (hsec y hy).1,(hsec y hy).2]
  obtain ⟨V,hVsub,hVo,hVp⟩ := mem_nhds_iff.mp (finiteClopenCover_section_persist A hA s p hs D hD m hc)
  exact ⟨V,hVo,hVp,fun _ hy=>(hVsub hy).1,fun _ hy=>(hVsub hy).2,
    fun x hx hy=>(hm x hx).trans (hVsub hy).2⟩

end LocalConstancy

section Measure
variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

theorem map_restrict_withDensity_apply (μ : Measure X) (π : X→Y) (hπ : Measurable π)
    (w : X→ℝ≥0∞) {B : Set X} (hB : MeasurableSet B) {E : Set Y} (hE : MeasurableSet E) :
    Measure.map π ((μ.restrict B).withDensity w) E=(μ.withDensity w) (B ∩ π ⁻¹' E) := by
  rw [←restrict_withDensity hB,Measure.map_apply hπ hE,Measure.restrict_apply (hE.preimage hπ),
    Set.inter_comm]

theorem map_restrict_withDensity_cut (μ : Measure X) (π : X→Y) (hπ : Measurable π)
    (w : X→ℝ≥0∞) (B : Set X) {D : Set Y} (hD : MeasurableSet D) :
    (Measure.map π ((μ.restrict B).withDensity w)).restrict D=
      Measure.map π ((μ.restrict (B ∩ π ⁻¹' D)).withDensity w) := by
  rw [Measure.restrict_map hπ hD,restrict_withDensity (hD.preimage hπ),
    Measure.restrict_restrict (hD.preimage hπ),Set.inter_comm]

theorem finiteCoverMultiplicity_map_withDensity_cut (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞)
    (A : I→Set X) (B : Set X) (T : Set Y) (D : Set Y)
    (hA : ∀ i,MeasurableSet (A i)) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hsub : ∀ i,A i⊆B) (m : ℕ)
    (hm : ∀ x∈B,π x∈D→Nat.card {i : I // x∈A i}=m)
    (c : I→ℝ≥0∞)
    (hpush : ∀ i,Measure.map π ((μ.restrict (A i)).withDensity w)=c i • ν.restrict T) :
    (m:ℝ≥0∞) • Measure.map π ((μ.restrict (B ∩ π ⁻¹' D)).withDensity w)=
      (∑ i,c i) • ν.restrict (T ∩ D) := by
  ext E hE
  let L := π ⁻¹' (E ∩ D)
  have hL : MeasurableSet L := (hE.inter hD).preimage hπ
  have hcard (x : X) (hx : x∈B ∩ L) : Nat.card {i : I // x∈A i ∩ L}=m := by
    have he (i : I) : x∈A i ∩ L ↔ x∈A i := and_iff_left hx.2
    exact (Nat.card_congr (Equiv.subtypeEquivRight he)).trans (hm x hx.1 hx.2.2)
  have hc := finiteCoverMultiplicity (μ.withDensity w) (fun i=>A i ∩ L) (B ∩ L)
    (fun i=>(hA i).inter hL) (hB.inter hL) (fun i=>fun _ hx=>⟨hsub i hx.1,hx.2⟩) m hcard
  have hterm (i : I) : μ.withDensity w (A i ∩ L)=c i * ν (E ∩ (T ∩ D)) := by
    rw [←map_restrict_withDensity_apply μ π hπ w (hA i) (hE.inter hD),hpush i,Measure.smul_apply,
      smul_eq_mul,Measure.restrict_apply (hE.inter hD),Set.inter_assoc,Set.inter_comm D T]
  rw [Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul,
    ←map_restrict_withDensity_cut μ π hπ w B hD,Measure.restrict_apply hE,
    map_restrict_withDensity_apply μ π hπ w hB (hE.inter hD),Measure.restrict_apply hE,
    ←hc,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>hterm i)

theorem finiteCover_map_withDensity_cut (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞)
    (A : I→Set X) (B : Set X) (T : Set Y) (D : Set Y)
    (hA : ∀ i,MeasurableSet (A i)) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hsub : ∀ i,A i⊆B) (m : ℕ) (hpos : m≠0)
    (hm : ∀ x∈B,π x∈D→Nat.card {i : I // x∈A i}=m)
    (c : I→ℝ≥0∞)
    (hpush : ∀ i,Measure.map π ((μ.restrict (A i)).withDensity w)=c i • ν.restrict T) :
    Measure.map π ((μ.restrict (B ∩ π ⁻¹' D)).withDensity w)=
      ((m:ℝ≥0∞)⁻¹ * ∑ i,c i) • ν.restrict (T ∩ D) := by
  have h := finiteCoverMultiplicity_map_withDensity_cut μ ν π hπ w A B T D hA hB hD hsub m hm c hpush
  rw [mul_smul,←h,←mul_smul,ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos)
    (ENNReal.natCast_ne_top m),one_smul]

theorem finiteCover_map_withDensity (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞)
    (A : I→Set X) (B : Set X) (T : Set Y)
    (hA : ∀ i,MeasurableSet (A i)) (hB : MeasurableSet B)
    (hsub : ∀ i,A i⊆B) (m : ℕ) (hpos : m≠0)
    (hm : ∀ x∈B,Nat.card {i : I // x∈A i}=m)
    (c : I→ℝ≥0∞)
    (hpush : ∀ i,Measure.map π ((μ.restrict (A i)).withDensity w)=c i • ν.restrict T) :
    Measure.map π ((μ.restrict B).withDensity w)=
      ((m:ℝ≥0∞)⁻¹ * ∑ i,c i) • ν.restrict T := by
  simpa only [Set.preimage_univ,Set.inter_univ] using finiteCover_map_withDensity_cut
    μ ν π hπ w A B T Set.univ hA hB MeasurableSet.univ hsub m hpos (fun x hx _=>hm x hx) c hpush

theorem finiteDisjointCover_map_withDensity (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞)
    (A : I→Set X) (T : Set Y)
    (hA : ∀ i,MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (c : I→ℝ≥0∞)
    (hpush : ∀ i,Measure.map π ((μ.restrict (A i)).withDensity w)=c i • ν.restrict T) :
    Measure.map π ((μ.restrict (⋃ i,A i)).withDensity w)=(∑ i,c i) • ν.restrict T := by
  have hm : ∀ x∈⋃ i,A i,Nat.card {i : I // x∈A i}=1 := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b=>Subtype.ext ?_⟩,⟨⟨i,hi⟩⟩⟩
    exact by_contra fun h=>Set.disjoint_left.mp (hd h) a.property b.property
  simpa only [Nat.cast_one,inv_one,one_mul] using finiteCover_map_withDensity
    μ ν π hπ w A _ T hA (MeasurableSet.iUnion hA) (Set.subset_iUnion A) 1 one_ne_zero hm c hpush

variable [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]

theorem finiteClopenCover_section_local_map (μ : Measure X) (ν : Measure Y)
    (π : X→Y) (hπ : Measurable π) (w : X→ℝ≥0∞)
    (A : I→Set X) (B : Set X) (T : Set Y)
    (hA : ∀ i,IsClopen (A i)) (hB : MeasurableSet B) (hsub : ∀ i,A i⊆B)
    (s : Y→X) (p : Y) (hs : ContinuousAt s p) (hT : T∈𝓝 p)
    (hsec : ∀ y∈T,s y∈B ∧ π (s y)=y)
    (m : Y→ℕ) (hpos : m p≠0) (hm : ∀ x∈B,Nat.card {i : I // x∈A i}=m (π x))
    (c : I→ℝ≥0∞)
    (hpush : ∀ i,Measure.map π ((μ.restrict (A i)).withDensity w)=c i • ν.restrict T) :
    ∃ V : Set Y,IsOpen V ∧ p∈V ∧ V⊆T ∧ (∀ y∈V,m y=m p) ∧
      ∀ D⊆V,MeasurableSet D →
      Measure.map π ((μ.restrict (B ∩ π ⁻¹' D)).withDensity w)=
        ((m p:ℝ≥0∞)⁻¹ * ∑ i,c i) • ν.restrict D := by
  obtain ⟨V,hVo,hVp,hVT,hVm,hV⟩ :=
    finiteClopenCover_fiber_persist A hA B π s p hs T hT hsec m hm
  refine ⟨V,hVo,hVp,hVT,hVm,?_⟩
  intro D hDV hD
  rw [finiteCover_map_withDensity_cut μ ν π hπ w A B T D
    (fun i=>(hA i).isOpen.measurableSet) hB hD hsub (m p) hpos
    (fun x hx hy=>hV x hx (hDV hy)) c hpush,Set.inter_eq_self_of_subset_right (hDV.trans hVT)]

end Measure
end SelmerRank


