import SelmerRank.QuarticChartAnalytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Classical BigOperators
namespace SelmerRank
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

inductive QuarticChartFamily (F : Type) where
  | trivial
  | pointY (r : F)
  | pointX

namespace QuarticChartFamily

def model : QuarticChartFamily F → (QuarticChartAxis → F) → BinaryQuartic F
  | .trivial => quarticTrivialChartSection
  | .pointY r => quarticPointYChartSection r
  | .pointX => quarticPointXChartSection

def parameters : QuarticChartFamily F → (Fin 2 → F) → Fin 2 → F
  | .trivial => quarticTrivialParameterMap
  | .pointY r => quarticPointYParameterMap r
  | .pointX => quarticPointXParameterMap

def jac : QuarticChartFamily F → (Fin 2 → F) → F
  | .trivial => fun _ => 1
  | .pointY _ => fun s => 2*s 1
  | .pointX => fun s => -(3*(s 1)^2+s 0)

def chart (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F) :
    (QuarticChartAxis → F) → QuarticChartAxis → F :=
  quarticFullChartApply (fun y => (m.model y).transform G) H

theorem invariants (m : QuarticChartFamily F) (x : QuarticChartAxis → F)
    (G H : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (hd : quarticChartDen x ≠ 0) :
    quarticNormalizedInvariantPair (BinaryQuartic.ofCoeffs ((m.chart G H x) ∘ quarticChartAugmentIndex.symm)) =
      m.parameters (x ∘ Sum.inr) := by
  have hM : (quarticChartGroupPart x * H).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (by simpa [quarticChartGroupPart,quarticProjectiveChartMatrix,
      Matrix.det_fin_two_of,quarticChartDen] using hd) hH
  rw [chart,quarticFullChartApply,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    BinaryQuartic.ofCoeffs_coeffs,quarticNormalizedInvariantPair_transform _ _ hM,
    quarticNormalizedInvariantPair_transform _ _ hG]
  cases m with
  | trivial => exact quarticTrivialChartSection_parameters x
  | pointY r => exact quarticPointYChartSection_parameters r x
  | pointX => exact quarticPointXChartSection_parameters x

omit [CharZero F] in
theorem analytic (m : QuarticChartFamily F) (x : QuarticChartAxis → F)
    (G H : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (hd : quarticChartDen x ≠ 0) :
    AnalyticAt F (m.chart G H) x ∧ AnalyticAt F m.parameters (x ∘ Sum.inr) := by
  constructor
  · refine quarticFullChart_analyticAt ?_ hd G H hG hH
    cases m with
    | trivial => exact quarticTrivialChartSection_analyticAt x
    | pointY r => exact quarticPointYChartSection_analyticAt r x
    | pointX => exact quarticPointXChartSection_analyticAt x
  · cases m with
    | trivial => exact quarticTrivialParameterMap_analyticAt _
    | pointY r => exact quarticPointYParameterMap_analyticAt r _
    | pointX => exact quarticPointXParameterMap_analyticAt _

omit [CharZero F] in
theorem parameter_derivative (m : QuarticChartFamily F) (s : Fin 2 → F) :
    ∃ L : (Fin 2 → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt m.parameters L s ∧ L.det=m.jac s := by
  cases m with
  | trivial => exact quarticTrivialParameterMap_hasStrictFDerivAt s
  | pointY r => exact quarticPointYParameterMap_hasStrictFDerivAt r s
  | pointX => exact quarticPointXParameterMap_hasStrictFDerivAt s

theorem chart_derivative (m : QuarticChartFamily F) (x : QuarticChartAxis → F)
    (G H : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (hd : quarticChartDen x ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (m.chart G H) L x ∧
      L.det=3072*(quarticChartDen x)⁻¹^2*m.jac (x ∘ Sum.inr) := by
  apply quarticFullChart_hasStrictFDerivAt _ H hH
  cases m with
  | trivial =>
    rw [jac,mul_one]
    exact quarticTrivialChart_hasStrictFDerivAt x hd G hG
  | pointY r => exact quarticPointYChart_hasStrictFDerivAt r x hd G hG
  | pointX => exact quarticPointXChart_hasStrictFDerivAt x hd G hG

omit [CharZero F] in
theorem open_chart_of_det [CompleteSpace F] {ι : Type} [Fintype ι] {x : ι → F}
    {φ : (ι → F) → ι → F} {δ : F}
    (h : ∃ L : (ι → F) →L[F] (ι → F), HasStrictFDerivAt φ L x ∧ L.det=δ) (hn : δ≠0) :
    ∃ e : OpenPartialHomeomorph (ι → F) (ι → F), x ∈ e.source ∧ (e : (ι → F) → ι → F)=φ := by
  obtain ⟨L,hL,he⟩ := h
  have hd : IsUnit (LinearMap.det L.toLinearMap) := isUnit_iff_ne_zero.mpr (he.trans_ne hn)
  let A := (LinearMap.equivOfIsUnitDet hd).toContinuousLinearEquiv
  have ha : (A : (ι → F) →L[F] (ι → F)) = L :=
    ContinuousLinearMap.ext (fun u => LinearMap.equivOfIsUnitDet_apply hd u)
  have hA : HasStrictFDerivAt φ (A : (ι → F) →L[F] (ι → F)) x := ha.symm ▸ hL
  exact ⟨hA.toOpenPartialHomeomorph φ,hA.mem_toOpenPartialHomeomorph_source,rfl⟩

theorem open_charts [CompleteSpace F] (m : QuarticChartFamily F) (x : QuarticChartAxis → F)
    (G H : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (hd : quarticChartDen x ≠ 0) (hp : m.jac (x ∘ Sum.inr) ≠ 0) :
    (∃ e : OpenPartialHomeomorph (QuarticChartAxis → F) (QuarticChartAxis → F),
      x ∈ e.source ∧ (e : (QuarticChartAxis → F) → QuarticChartAxis → F)=m.chart G H) ∧
    (∃ e : OpenPartialHomeomorph (Fin 2 → F) (Fin 2 → F),
      x ∘ Sum.inr ∈ e.source ∧ (e : (Fin 2 → F) → Fin 2 → F)=m.parameters) :=
  ⟨open_chart_of_det (m.chart_derivative x G H hG hH hd)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero hd))) hp),
   open_chart_of_det (m.parameter_derivative _) hp⟩


def center (s : Fin 2 → F) : QuarticChartAxis → F := Sum.elim ![1,0,0] s

omit [CharZero F] in
theorem center_matrix (s : Fin 2 → F) :
    quarticChartGroupPart (center s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [center,quarticChartGroupPart,quarticProjectiveChartMatrix]

omit [CharZero F] in
theorem center_den (s : Fin 2 → F) : quarticChartDen (center s) = 1 := by
  simp [quarticChartDen,center]

omit [CharZero F] in
theorem model_center (m : QuarticChartFamily F) (x : QuarticChartAxis → F) :
    m.model (center (x ∘ Sum.inr))=m.model x := by cases m <;> rfl

theorem exists_center (q : BinaryQuartic F) (hn : q.nonsingular) (hs : quarticLocalSoluble q) :
    ∃ (m : QuarticChartFamily F) (s : Fin 2 → F) (G : Matrix (Fin 2) (Fin 2) F),
      G.det ≠ 0 ∧ m.jac s ≠ 0 ∧ (m.model (center s)).transform G = q := by
  obtain ⟨g,hg,he⟩ := quarticLocalSoluble_normalForm q hn hs
  have hg' : (g⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hg
  have hi : (q.transform g).transform g⁻¹=q := by
    rw [BinaryQuartic.transform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      BinaryQuartic.transform_one]
  rcases he with ht | ⟨x,y,hy,ht⟩
  · rw [ht] at hi
    exact ⟨.trivial,![q.normalizedA,q.normalizedB],g⁻¹,hg',one_ne_zero,hi⟩
  · rw [ht] at hi
    by_cases h : y=0
    · subst y
      have ha : (trivialQuartic q.normalizedA q.normalizedB).nonsingular := by
        rw [BinaryQuartic.nonsingular,(trivialQuartic_invariants _ _).1,(trivialQuartic_invariants _ _).2]
        convert hn using 2
        simp [BinaryQuartic.normalizedA,BinaryQuartic.normalizedB]
        ring
      have hx := cubicRoot_derivative_ne_zero _ _ x ha (by simpa using hy.symm)
      exact ⟨.pointX,![q.normalizedA,x],g⁻¹,hg',neg_ne_zero.mpr hx,hi⟩
    · exact ⟨.pointY x,![q.normalizedA,y],g⁻¹,hg',mul_ne_zero (by norm_num) h,hi⟩

theorem chart_center (m : QuarticChartFamily F) (s : Fin 2 → F) (G : Matrix (Fin 2) (Fin 2) F) :
    m.chart G 1 (center s) = ((m.model (center s)).transform G).coeffs ∘ quarticChartAugmentIndex := by
  rw [chart,quarticFullChartApply,center_matrix,Matrix.one_mul,BinaryQuartic.transform_one]

theorem local_orbit_open [CompleteSpace F] (q : BinaryQuartic F) (hn : q.nonsingular)
    (hs : quarticLocalSoluble q) :
    ∃ W : Set (QuarticChartAxis → F), IsOpen W ∧ (q.coeffs ∘ quarticChartAugmentIndex) ∈ W ∧
      ∀ p : BinaryQuartic F, (p.coeffs ∘ quarticChartAugmentIndex) ∈ W →
        quarticNormalizedInvariantPair p=quarticNormalizedInvariantPair q →
        ∃ g : Matrix (Fin 2) (Fin 2) F, g.det≠0 ∧ p=q.transform g := by
  obtain ⟨m,s,G,hG,hj,hq⟩ := exists_center q hn hs
  have hd : quarticChartDen (center s) ≠ 0 := (center_den _).trans_ne one_ne_zero
  have h1 : (1 : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp
  obtain ⟨⟨e,he,he'⟩,⟨i,hi,hi'⟩⟩ := m.open_charts (center s) G 1 hG h1 hd hj
  let U := (e.source ∩ (fun y : QuarticChartAxis → F => y ∘ Sum.inr) ⁻¹' i.source) ∩
    {y | quarticChartDen y ≠ 0}
  have hU : IsOpen U := by
    apply IsOpen.inter (e.open_source.inter (i.open_source.preimage (by fun_prop)))
    apply isOpen_ne_fun _ continuous_const
    unfold quarticChartDen
    fun_prop
  have hc : m.chart G 1 (center s) = q.coeffs ∘ quarticChartAugmentIndex := by
    rw [m.chart_center,hq]
  refine ⟨e '' U,e.isOpen_image_of_subset_source hU (fun _ h=>h.1.1),
    ⟨center s,⟨⟨he,hi⟩,hd⟩,by rw [he',hc]⟩,?_⟩
  rintro p ⟨y,hy,hp⟩ hinv
  rw [he'] at hp
  have hpy := m.invariants y G 1 hG h1 hy.2
  have hcs := m.invariants (center s) G 1 hG h1 hd
  rw [hp,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,BinaryQuartic.ofCoeffs_coeffs] at hpy
  rw [hc,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,BinaryQuartic.ofCoeffs_coeffs] at hcs
  have hy' : y ∘ Sum.inr=s := by
    apply i.injOn hy.1.2 hi
    rw [hi',←hpy,hinv,hcs]
  have hmq : (m.model y).transform G=q := by rw [←m.model_center y,hy',hq]
  have hdet : (quarticChartGroupPart y).det ≠ 0 := by
    simpa [quarticChartGroupPart,quarticProjectiveChartMatrix,Matrix.det_fin_two_of,quarticChartDen] using hy.2
  refine ⟨quarticChartGroupPart y,hdet,?_⟩
  have hh := congrArg (fun z : QuarticChartAxis → F =>
    BinaryQuartic.ofCoeffs (z ∘ quarticChartAugmentIndex.symm)) hp
  simpa only [chart,quarticFullChartApply,hmq,Matrix.mul_one,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id,BinaryQuartic.ofCoeffs_coeffs] using hh.symm
end QuarticChartFamily
end SelmerRank
