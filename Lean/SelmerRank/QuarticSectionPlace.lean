import SelmerRank.QuarticSectionFamily
import SelmerRank.QuarticSectionWindow

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Matrix NumberField NumberField.InfinitePlace
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.QuarticPoint

variable {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)
local instance archUniformCharZero : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

def archLabelAllowed (σ b : Bool) : Prop :=
  if v.IsReal then b = true → σ = true else b = false

variable (W : WeierstrassCurve v.Completion) [W.IsShortNF] [W.IsElliptic]

def archCurveLabel : Bool :=
  archSignLabel v (Completion.extensionEmbedding v W.a₄) (Completion.extensionEmbedding v W.a₆)

def archCurveGraph (s : ℝ) (b : Bool) (f : BinaryQuartic v.Completion) : Prop :=
  archPlaceGraph v b (Completion.extensionEmbedding v W.a₄) (Completion.extensionEmbedding v W.a₆)
    s (f.map (Completion.extensionEmbedding v)).coeffs

omit [NumberField K] [W.IsShortNF] [W.IsElliptic] in
theorem archCurveGraph_real (hv : v.IsReal) (s : ℝ) (b : Bool) (f : BinaryQuartic v.Completion) :
    archCurveGraph v W s b f ↔
      archRealGraph (Completion.extensionEmbeddingOfIsReal hv W.a₄)
        (Completion.extensionEmbeddingOfIsReal hv W.a₆) s b
        (f.map (Completion.extensionEmbeddingOfIsReal hv)) := by
  have hi (i : Fin 5) : ((f.map (Completion.extensionEmbedding v)).coeffs i).im = 0 :=
    (archWindow_extensionEmbedding_range v _).mp
      ⟨f.coeffs i,by fin_cases i <;> rfl⟩ hv
  have he : BinaryQuartic.ofCoeffs
      (fun i => ((f.map (Completion.extensionEmbedding v)).coeffs i).re) =
        f.map (Completion.extensionEmbeddingOfIsReal hv) := by
    have hr (x : v.Completion) : (Completion.extensionEmbedding v x).re =
        Completion.extensionEmbeddingOfIsReal hv x := by
      rw [←Completion.extensionEmbeddingOfIsReal_apply hv,Complex.ofReal_re]
    apply BinaryQuartic.eq_of_coeff_eq <;> exact hr _
  unfold archCurveGraph archPlaceGraph
  rw [ite_eq_left hv,he,←Completion.extensionEmbeddingOfIsReal_apply hv,
    ←Completion.extensionEmbeddingOfIsReal_apply hv]
  exact ⟨fun h => h.2.2.2,fun h => ⟨rfl,rfl,hi,h⟩⟩

omit [NumberField K] [W.IsShortNF] [W.IsElliptic] in
theorem archCurveGraph_complex (hv : ¬v.IsReal) (s : ℝ) (b : Bool) (f : BinaryQuartic v.Completion) :
    archCurveGraph v W s b f ↔ b = false ∧
      archComplexGraph (Completion.extensionEmbedding v W.a₄) (Completion.extensionEmbedding v W.a₆)
        s (f.map (Completion.extensionEmbedding v)) := by
  rw [archCurveGraph,archPlaceGraph,ite_eq_right hv,BinaryQuartic.ofCoeffs_coeffs]

theorem archSectionFamily_place (s : ℝ) (hs : 0 < s) :
    IsArchSectionFamily W s (archCurveGraph v W s) (archLabelAllowed v (archCurveLabel v W)) := by
  by_cases hr : v.IsReal
  · let e := Completion.ringEquivRealOfIsReal hr
    let : Algebra v.Completion ℝ := e.toRingHom.toAlgebra
    have he : Isometry e := (Completion.isometryEquivRealOfIsReal hr).isometry_toFun
    have ha : archLabelAllowed v (archCurveLabel v W) = archRealAllowed (W⁄ℝ).a₄ (W⁄ℝ).a₆ := by
      funext b
      simp only [archLabelAllowed,archCurveLabel,archSignLabel,ite_eq_left hr,
        ←Completion.extensionEmbeddingOfIsReal_apply hr,Complex.ofReal_re,decide_eq_true_eq]
      rfl
    rw [ha]
    exact archSectionFamily_of_isometry W e he s _ (archRealGraph (W⁄ℝ).a₄ (W⁄ℝ).a₆ s)
      _ (archCurveGraph_real v W hr s) (archSectionFamily_real (W⁄ℝ) s hs)
  · have hc := not_isReal_iff_isComplex.mp hr
    let e := Completion.ringEquivComplexOfIsComplex hc
    let : Algebra v.Completion ℂ := e.toRingHom.toAlgebra
    have he : Isometry e := (Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun
    have ha : archLabelAllowed v (archCurveLabel v W) = fun b => b = false := by
      funext b
      rw [archLabelAllowed,ite_eq_right hr]
    rw [ha]
    exact archSectionFamily_of_isometry W e he s _
      (fun b f => b = false ∧ archComplexGraph (W⁄ℂ).a₄ (W⁄ℂ).a₆ s f)
      _ (archCurveGraph_complex v W hr s) (archSectionFamily_complex (W⁄ℂ) s hs)

theorem archCurveLabel_stabilizer (f : SolubleFiber W) :
    Nat.card (MulAction.stabilizer (PGL(Fin 2,v.Completion))ᵐᵒᵖ f.val.val) =
      if archCurveLabel v W then 4 else 2 := by
  rw [solubleStabilizer_card W,archCurveLabel,archSignLabel]
  by_cases hr : v.IsReal
  · let e := Completion.ringEquivRealOfIsReal hr
    let : Algebra v.Completion ℝ := e.toRingHom.toAlgebra
    rw [torsion_card_baseChange W (M:=ℝ) e.surjective,ite_eq_left hr,
      ←Completion.extensionEmbeddingOfIsReal_apply hr,←Completion.extensionEmbeddingOfIsReal_apply hr,
      Complex.ofReal_re,Complex.ofReal_re]
    simp only [decide_eq_true_eq]
    change Nat.card (Torsion (W⁄ℝ)) = archRealStabSize (W⁄ℝ).a₄ (W⁄ℝ).a₆
    rw [←archRealStabSize_eq (W⁄ℝ) (pointFiber (W⁄ℝ) 0),solubleStabilizer_card]
  · let e := Completion.ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hr)
    let : Algebra v.Completion ℂ := e.toRingHom.toAlgebra
    rw [torsion_card_baseChange W (M:=ℂ) e.surjective,ite_eq_right hr,ite_eq_left rfl,
      algebraicallyClosed_torsion_card]

omit [NumberField K] [W.IsShortNF] [W.IsElliptic] in
theorem archCurveGraph_unique {s : ℝ} {b : Bool} (f f' : BinaryQuartic v.Completion)
    (h : archCurveGraph v W s b f) (h' : archCurveGraph v W s b f') : f = f' := by
  have he := archPlaceGraph_unique v b _ _ s _ _ h h'
  apply BinaryQuartic.map_injective (Completion.extensionEmbedding v)
  simpa only [BinaryQuartic.ofCoeffs_coeffs] using congrArg BinaryQuartic.ofCoeffs he

/-- For each allowed label there is exactly one actual soluble representative. -/
theorem archCurveGraph_existsUnique (s : ℝ) (hs : 0 < s)
    (b : Bool) (hb : archLabelAllowed v (archCurveLabel v W) b) :
    ∃! f : SolubleFiber W, archCurveGraph v W s b f.val.val := by
  obtain ⟨f,hf⟩ := ((archSectionFamily_place v W s hs).range b).mp hb
  exact ⟨f,hf,fun g hg => Subtype.ext (Subtype.ext (archCurveGraph_unique v W _ _ hg hf))⟩

end SelmerRank.QuarticPoint
