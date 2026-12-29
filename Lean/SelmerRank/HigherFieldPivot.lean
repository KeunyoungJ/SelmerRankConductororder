import SelmerRank.HigherBlowupRing
import SelmerRank.HigherDiagonalBaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The affine pivot chart on the graph after base change to K. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField HomogeneousLocalization
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.algebraMvPolynomial MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (p : Pivot n)

def pivotMap (p : Pivot n) : Spec (CommRingCat.of (BaseRing n)) ⟶ scheme n :=
  p.affineParametrization.affineChartIso.inv ≫ p.affineParametrization.openChart.ι

theorem pivot_map_over : pivotMap p ≫ toSpec n =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n))) := by
  rw [pivotMap,Category.assoc,← p.affineParametrization.affineChart_over,
    Iso.inv_hom_id_assoc]

theorem pivot_map_ambient : pivotMap p ≫ embedding n =
    Spec.map (CommRingCat.ofHom (chartEval p.affineParametrization.coordinates p.affineParametrization.pivot p.affineParametrization.pivot_value)) ≫
      (ambientChartIso p.pivot).inv ≫ (ambientPivotOpen p.pivot).1.ι := by
  rw [pivotMap,Category.assoc]
  have h := pivotChartIso_ambient p.pivot _ p.affineParametrization.chart_support
    p.affineParametrization.eval_surjective
  erw [← h,Iso.inv_hom_id_assoc]
  rfl

theorem pivot_ambient_eval (t : Fin n → K) :
    (aeval t).toRingHom.comp (chartEval p.affineParametrization.coordinates p.affineParametrization.pivot p.affineParametrization.pivot_value) =
      fractionEval p.pivot (aeval (p.chart t)).toRingHom (by simp) := by
  ext z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Index n) ℚ)
    (pivot_mem p.pivot) z
  have hhom : f.IsHomogeneous d := by
    have h := (mem_homogeneousSubmodule _ _).mp hf
    simpa only [Nat.nsmul_eq_mul,mul_one] using h
  erw [RingHom.comp_apply,chartEval_mk _ _ _ _ _ hhom,fractionEval_mk _ _ _ _ _ hhom]
  change aeval t (bind₁ p.coordinates f) = aeval (p.chart t) f
  rw [aeval_bind₁]
  apply congrArg (fun v : Index n → K => aeval v f)
  funext l
  simp [Pivot.coordinates,Pivot.chart,segre,Directions.tensor,lines,sections,
    Pivot.down,Pivot.w,Pivot.u,Pivot.e,apply_ite (aeval t)]


theorem pivot_point (t : Fin n → K) (h : p.scale t ≠ 0) (hx : affine (p.down t) ≠ 0) :
    Spec.map (CommRingCat.ofHom (aeval t).toRingHom) ≫ pivotMap p =
      fieldGraphMorphism (p.down t) hx := by
  let : IsClosedImmersion (embedding n) := closedImmersion n
  have hk : affine (p.down t) p.pivot ≠ 0 := by
    rw [Pivot.affine_down,Pi.smul_apply,smul_eq_mul,Pivot.chart_pivot,mul_one]
    exact h
  apply (cancel_mono (embedding n)).mp
  rw [Category.assoc,pivot_map_ambient,fieldGraphMorphism_ambient_at _ _ _ hk,fieldAmbientMap,
    ←Category.assoc,←Spec.map_comp]
  erw [←CommRingCat.ofHom_comp,pivot_ambient_eval]
  have he : (affine (p.down t) p.pivot)⁻¹ • affine (p.down t) = p.chart t := by
    rw [Pivot.affine_down,Pi.smul_apply,smul_eq_mul,Pivot.chart_pivot,mul_one,inv_smul_smul₀ h]
  have hm : fractionEval p.pivot (aeval (p.chart t)).toRingHom (by simp) =
      fractionEval p.pivot (aeval ((affine (p.down t) p.pivot)⁻¹ • affine (p.down t))).toRingHom
        (by simp [hk]) := by
    congr 2
    rw [he]
  erw [hm]
  rfl


abbrev fieldAffine (K : Type) [Field K] (n : ℕ) :=
  Spec (CommRingCat.of (MvPolynomial (Fin n) K))

def pivotProjection (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fieldAffine K n ⟶ Spec (CommRingCat.of (BaseRing n)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (BaseRing n) (MvPolynomial (Fin n) K)))

def pivotBase (K : Type) [Field K] (n : ℕ) : fieldAffine K n ⟶ fieldBase K :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))

theorem pivot_field_pullback (K : Type) [Field K] [NumberField K] (n : ℕ) :
    IsPullback (pivotProjection K n) (pivotBase K n)
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (BaseRing n)))) (fieldProjection K) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout ℚ K (BaseRing n) (MvPolynomial (Fin n) K)).flip

def fieldPivotMap (K : Type) [Field K] [NumberField K] (p : Pivot n) :
    fieldAffine K n ⟶ fieldGraph K n :=
  pullback.lift (pivotProjection K n ≫ pivotMap p) (pivotBase K n) (by
    rw [Category.assoc,pivot_map_over]
    exact (pivot_field_pullback K n).w)

theorem field_pivot_pullback (K : Type) [Field K] [NumberField K] :
    IsPullback (fieldPivotMap K p) (pivotProjection K n) (pullback.fst _ _) (pivotMap p) := by
  have h := (pivot_field_pullback K n).flip
  rw [←pivot_map_over p,← show fieldPivotMap K p ≫ pullback.snd _ _ =
    pivotBase K n from pullback.lift_snd _ _ _] at h
  exact h.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip


def fieldEvaluation (t : Fin n → K) : fieldBase K ⟶ fieldAffine K n :=
  Spec.map (CommRingCat.ofHom (eval t))

omit [NumberField K] in
theorem field_evaluation_over (t : Fin n → K) :
    fieldEvaluation t ≫ pivotBase K n = 𝟙 _ := by
  rw [fieldEvaluation,pivotBase,← Spec.map_comp,←Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => by simp [algebraMap_eq])

theorem field_evaluation_projection (t : Fin n → K) :
    fieldEvaluation t ≫ pivotProjection K n = Spec.map (CommRingCat.ofHom (aeval t).toRingHom) := by
  rw [fieldEvaluation,pivotProjection,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    change eval t (MvPolynomial.map (algebraMap ℚ K) (C x)) = aeval t (C x)
    simp
  · intro a
    change eval t (MvPolynomial.map (algebraMap ℚ K) (X a)) = aeval t (X a)
    simp

theorem field_pivot_point (t : Fin n → K) (h : p.scale t ≠ 0) (hx : affine (p.down t) ≠ 0) :
    fieldEvaluation t ≫ fieldPivotMap K p = fieldGraphLift (p.down t) hx := by
  apply pullback.hom_ext
  · rw [Category.assoc,fieldPivotMap,pullback.lift_fst,←Category.assoc,field_evaluation_projection,
      pivot_point p t h hx,field_graph_lift]
  · rw [Category.assoc,fieldPivotMap,pullback.lift_snd,field_evaluation_over,fieldGraphLift,
      pullback.lift_snd]


theorem field_pivot_dense (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n) :
    DenseRange (fieldPivotMap K p) := by
  let : NeZero n := ⟨by omega⟩
  let : IsIntegral (scheme n) := integral hn
  let : IsOpenImmersion (pivotMap p) := by unfold pivotMap; infer_instance
  have h : Dense (Set.range (pivotMap p)) :=
    (pivotMap p).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  let q := pullback.fst (toSpec n) (fieldProjection K)
  have hz := h.preimage q.isOpenMap
  have hp := field_pivot_pullback p K
  have he : Set.range (fieldPivotMap K p) = q ⁻¹' Set.range (pivotMap p) := by
    rw [← hp.isoPullback_hom_fst]
    change Set.range ((pullback.fst q (pivotMap p)) ∘ hp.isoPullback.hom) = _
    have hs : Function.Surjective hp.isoPullback.hom := by
      intro y
      refine ⟨hp.isoPullback.inv y,?_⟩
      exact congrArg (fun f : pullback q (pivotMap p) ⟶ pullback q (pivotMap p) => f y)
        hp.isoPullback.inv_hom_id
    rw [Set.range_comp,Set.range_eq_univ.mpr hs,
      Set.image_univ,Scheme.Pullback.range_fst]
  rw [← he] at hz
  exact hz


include p in
theorem field_pivot_exceptional (hn : 2 ≤ n) (Z : Set (fieldGraph K n))
    (hZ : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧ ∀ (x : Fin n → K) (hx : affine x ≠ 0),
      eval x f ≠ 0 → fieldGraphLift x hx (IsLocalRing.closedPoint K) ∉ Z := by
  let V := (fieldPivotMap K p) ⁻¹' Zᶜ
  have hv : IsOpen V := hZ.isOpen_compl.preimage (fieldPivotMap K p).continuous
  obtain ⟨y,hy⟩ := (field_pivot_dense p K hn).exists_mem_open hZ.isOpen_compl
    (Set.nonempty_compl.mpr hp)
  obtain ⟨_,⟨g,rfl⟩,hg,hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    hv y hy
  have hgn : g ≠ 0 := fun he => (PrimeSpectrum.mem_basicOpen _ _).mp hg
    (he ▸ y.asIdeal.zero_mem)
  obtain ⟨f,hf,hf'⟩ := pivot_exceptional p g hgn
  refine ⟨f,hf,fun x hx h => ?_⟩
  obtain ⟨hd,he⟩ := hf' x h
  rw [eval_pivot_denominator] at hd
  have hi := (mul_ne_zero_iff.mp hd).1
  have hk := p.down_inverse x (left_ne_zero_of_mul hi) (sub_ne_zero.mp (right_ne_zero_of_mul hi))
    (sub_ne_zero.mp (right_ne_zero_of_mul hd))
  have ht : p.scale (p.inverse x) ≠ 0 := by
    rw [←pivot_denominator_down,hk,eval_pivot_denominator]
    exact hd
  have hm := field_pivot_point p _ ht (show affine (p.down (p.inverse x)) ≠ 0 from hk.symm ▸ hx)
  simp only [hk] at hm
  rw [←hm]
  change fieldEvaluation (p.inverse x) (IsLocalRing.closedPoint K) ∈ V
  apply hs
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  change eval (p.inverse x) g ∉ IsLocalRing.maximalIdeal K
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]
  exact he

end SelmerRank.HigherRecord
