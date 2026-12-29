import SelmerRank.QuarticLocalCosetPersistence
import Mathlib.Topology.MetricSpace.Ultra.Pi

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix SelmerRank.QuarticChartFamily Set
open scoped Classical MatrixGroups NumberField Topology Valued

namespace SelmerRank
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def quarticSectionModel (m : QuarticChartFamily F) (G : Matrix (Fin 2) (Fin 2) F)
    (s : Fin 2→F) : BinaryQuartic F := (m.model (center s)).transform G

theorem quarticSectionModel_coeffs_continuous (m : QuarticChartFamily F)
    (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det≠0) :
    Continuous (fun s : Fin 2→F=>(quarticSectionModel m G s).coeffs) := by
  have hc : Continuous (m.chart G 1 ∘ center) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h := (m.analytic (center s) G 1 hG (by simp)
      ((center_den s).trans_ne one_ne_zero)).1.continuousAt
    have hcenter : Continuous (center (F:=F)) := by
      apply continuous_pi
      intro i
      cases i with
      | inl i => exact continuous_const
      | inr i => exact continuous_apply i
    exact h.comp hcenter.continuousAt
  have he : (fun s : Fin 2→F=>(quarticSectionModel m G s).coeffs)=
    fun s=>(m.chart G 1 (center s)) ∘ quarticChartAugmentIndex.symm := by
    funext s i
    rw [m.chart_center]
    simp [quarticSectionModel]
  rw [he]
  exact continuous_pi (fun i=>(continuous_apply (quarticChartAugmentIndex.symm i)).comp hc)

theorem quarticSectionModel_invariants (m : QuarticChartFamily F)
    (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det≠0) (s : Fin 2→F) :
    quarticNormalizedInvariantPair (quarticSectionModel m G s)=m.parameters s := by
  have h := m.invariants (center s) G 1 hG (by simp) ((center_den s).trans_ne one_ne_zero)
  rw [m.chart_center,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,BinaryQuartic.ofCoeffs_coeffs] at h
  exact h

theorem quarticSectionModel_soluble (m : QuarticChartFamily F)
    (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det≠0) (s : Fin 2→F) :
    quarticLocalSoluble (quarticSectionModel m G s) := by
  let g := GeneralLinearGroup.mkOfDetNeZero G hG
  apply (quarticLocalSoluble_transform_iff (m.model (center s)) g).mpr
  cases m with
  | trivial => exact ⟨1,0,0,Or.inl one_ne_zero,by simp [model,quarticTrivialChartSection,trivialQuartic,BinaryQuartic.eval]⟩
  | pointY r => exact ⟨1,0,1,Or.inl one_ne_zero,by simp [model,quarticPointYChartSection,pointQuartic,BinaryQuartic.eval]⟩
  | pointX => exact ⟨1,0,1,Or.inl one_ne_zero,by simp [model,quarticPointXChartSection,pointQuartic,BinaryQuartic.eval]⟩

theorem quarticSectionModel_nonsingular_open (m : QuarticChartFamily F)
    (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det≠0) :
    IsOpen {s : Fin 2→F | (quarticSectionModel m G s).nonsingular} := by
  have hc := quarticSectionModel_coeffs_continuous m G hG
  have h (i : Fin 5) : Continuous (fun s : Fin 2→F=>(quarticSectionModel m G s).coeffs i) :=
    (continuous_apply i).comp hc
  have he : (fun s : Fin 2→F=>4*(quarticSectionModel m G s).I^3-(quarticSectionModel m G s).J^2)
      =fun s=>4*(BinaryQuartic.ofCoeffs ((quarticSectionModel m G s).coeffs)).I^3-
        (BinaryQuartic.ofCoeffs ((quarticSectionModel m G s).coeffs)).J^2 := by
    funext s
    rw [BinaryQuartic.ofCoeffs_coeffs]
  apply isOpen_ne_fun _ continuous_const
  rw [he]
  simp only [BinaryQuartic.I,BinaryQuartic.J,BinaryQuartic.ofCoeffs]
  fun_prop

omit [CharZero F] in
theorem quarticSectionJac_continuous (m : QuarticChartFamily F) :
    Continuous m.jac := by cases m <;> simp only [jac] <;> fun_prop

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

/-- A compact open neighborhood in the actual finite-completion coordinates. -/
theorem localFieldVector_compactOpen_nhds (n : ℕ) (x : Fin n→LocalField v)
    (U : Set (Fin n→LocalField v)) (hU : IsOpen U) (hx : x∈U) :
    ∃ T : Set (Fin n→LocalField v),IsOpen T ∧ IsCompact T ∧ x∈T ∧ T⊆U := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let T := Metric.closedBall x (r/2)
  refine ⟨T,IsUltrametricDist.isOpen_closedBall _ (by positivity),
    isCompact_closedBall _ _,Metric.mem_closedBall_self (by positivity),?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hball

/-- A local section in one of the actual soluble quartic families, with
the same projective coset representatives throughout its parameter box. -/
structure QuarticLocalSection (f : BinaryQuartic (LocalField v)) where
  family : QuarticChartFamily (LocalField v)
  G : Matrix (Fin 2) (Fin 2) (LocalField v)
  det_ne_zero : G.det≠0
  s₀ : Fin 2→LocalField v
  center_eq : quarticSectionModel family G s₀=f
  param : OpenPartialHomeomorph (Fin 2→LocalField v) (Fin 2→LocalField v)
  param_eq : (param : (Fin 2→LocalField v)→Fin 2→LocalField v)=family.parameters
  domain : Set (Fin 2→LocalField v)
  domain_open : IsOpen domain
  domain_compact : IsCompact domain
  center_mem : s₀∈domain
  domain_subset : domain⊆param.source
  jac_ne_zero : ∀ s∈domain,family.jac s≠0
  nonsingular : ∀ s∈domain,(quarticSectionModel family G s).nonsingular
  integral : ∀ s∈domain,(quarticSectionModel family G s).IsLocalIntegral v
  same_arrivals : ∀ s∈domain,∀ g : LocalQuarticPGL v,
    (g • f).IsLocalIntegral v↔(g • quarticSectionModel family G s).IsLocalIntegral v

theorem quarticLocalSection_exists (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hn : f.nonsingular) (hs : quarticLocalSoluble f) :
    Nonempty (QuarticLocalSection v f) := by
  obtain ⟨m,s,G,hG,hjac,he⟩ := exists_center f hn hs
  have he' : quarticSectionModel m G s=f := he
  obtain ⟨⟨_,_,_⟩,⟨e,hes,heq⟩⟩ := m.open_charts (center s) G 1 hG (by simp)
    ((center_den s).trans_ne one_ne_zero) hjac
  let q := fun t : Fin 2→LocalField v=>(quarticSectionModel m G t).coeffs
  have hc := quarticSectionModel_coeffs_continuous m G hG
  have hf' : (BinaryQuartic.ofCoeffs (q s)).IsLocalIntegral v := by
    rw [show BinaryQuartic.ofCoeffs (q s)=f from (BinaryQuartic.ofCoeffs_coeffs _).trans he']
    exact hf
  have hn' : (BinaryQuartic.ofCoeffs (q s)).nonsingular := by
    rw [show BinaryQuartic.ofCoeffs (q s)=f from (BinaryQuartic.ofCoeffs_coeffs _).trans he']
    exact hn
  obtain ⟨V,hV,hsV,h⟩ := quarticLocalAdmissible_persist v q hc s hf' hn'
  let U := (V∩e.source)∩{t | m.jac t≠0}
  have hU : IsOpen U := (hV.inter e.open_source).inter
    (isOpen_ne_fun (quarticSectionJac_continuous m) continuous_const)
  have hsU : s∈U := ⟨⟨hsV,hes⟩,hjac⟩
  obtain ⟨T,hTo,hTc,hsT,hTU⟩ := localFieldVector_compactOpen_nhds v 2 s U hU hsU
  refine ⟨⟨m,G,hG,s,he',e,heq,T,hTo,hTc,hsT,
    fun t ht=>(hTU ht).1.2,fun t ht=>(hTU ht).2,?_,?_,?_⟩⟩
  · intro t ht
    have h' := (h t (hTU ht).1.1).2.1
    simpa [q,BinaryQuartic.ofCoeffs_coeffs] using h'
  · intro t ht
    have h' := (h t (hTU ht).1.1).1
    simpa [q,BinaryQuartic.ofCoeffs_coeffs] using h'
  · intro t ht g
    have h' := (h t (hTU ht).1.1).2.2 g
    simpa [q,BinaryQuartic.ofCoeffs_coeffs,he'] using h'

end SelmerRank
