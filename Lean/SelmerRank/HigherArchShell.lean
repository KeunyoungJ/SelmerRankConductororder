import SelmerRank.HigherArchTransfer
import SelmerRank.HigherArchUnfold

/-! A whole family of distinct rational orbits, possibly with different
archimedean representatives, is bounded by one lattice count. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 4000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set MulAction Matrix
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

theorem weight_measurable_all {A X : Type} [Group A] [MulAction A X]
    [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]
    (r : X) [Finite (stabilizer A r)] (x : X) (W : Set A) (hW : MeasurableSet W) :
    Measurable (fun g => weightOf r x g W) := by
  by_cases h : ∃ u : A, u • r = x
  · obtain ⟨u,rfl⟩ := h
    exact weightOf_measurable r u W hW
  · have hz (g : A) : weightOf r x g W = 0 := by
      by_contra hw
      obtain ⟨w,_,he⟩ := weightOf_support _ _ _ _ hw
      exact h ⟨g*w,by rw [mul_smul,←he]⟩
    simp only [hz]
    exact measurable_const

variable {I : Type} {N X : Type} [Group N] [MulAction N X]

theorem shell_injective (x : I → X) (P : X → Prop)
    (hdis : ∀ i j, x i ∈ MulAction.orbit N (x j) → i = j) :
    Function.Injective (fun z : Σ i, IntegralOrbitPoint (G:=N) (x i) P => z.2.val) := by
  rintro ⟨i,y⟩ ⟨j,z⟩ he
  change y.val = z.val at he
  obtain ⟨a,ha⟩ := y.property.1
  obtain ⟨b,hb⟩ := z.property.1
  change a • x i = y.val at ha
  change b • x j = z.val at hb
  have hij : i = j := by
    apply hdis
    refine ⟨a⁻¹*b,?_⟩
    change (a⁻¹*b) • x j = x i
    rw [mul_smul,hb,←he,←ha,inv_smul_smul]
  subst j
  have h : y = z := Subtype.ext he
  cases h
  rfl

variable {K : Type} [Field K] [NumberField K] {d : ℕ}
  {G : InfinitePlace K → Type} [∀ v, Group (G v)] [MulAction (Arch G) (Vectors K d)]
  {R : Type} [Group R] [MulAction R (Fin d → K)]

theorem shell_bound (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f) (P Q : (Fin d → K) → Prop)
    (W : Set (Arch G)) (H t : ℝ) (x : I → Fin d → K) (r : I → Vectors K d) (w : I → ℝ≥0∞)
    (hx : ∀ i, P (x i)) (hp : ∀ a : R, ∀ y, P y → P (a • y))
    (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    [∀ i, Finite (stabilizer (Arch G) (r i))] (hw : ∀ i, w i ≤ 1) (g : Arch G) :
    (∑' i, w i * ∑' y : IntegralOrbitPoint (G:=R) (x i) Q,
      weightOf (r i) (embed y.val) g W) ≤ tally L (fun y => P y ∧ Q y) W H t g := by
  let f := fun z : Σ i, IntegralOrbitPoint (G:=R) (x i) Q =>
    w z.1 * weightOf (r z.1) (embed z.2.val) g W
  have he : (∑' i, w i * ∑' y : IntegralOrbitPoint (G:=R) (x i) Q,
      weightOf (r i) (embed y.val) g W) = ∑' z, f z := by
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun i => ENNReal.tsum_mul_left.symm
  rw [he]
  refine ENNReal.summable.tsum_le_tsum_of_inj _ (shell_injective x Q hdis)
    (fun _ _ => zero_le) (fun z => ?_) ENNReal.summable
  obtain ⟨i,y⟩ := z
  change w i * weightOf (r i) (embed y.val) g W ≤ _
  by_cases h : weightOf (r i) (embed y.val) g W = 0
  · rw [h,mul_zero]
    exact zero_le
  obtain ⟨a,ha⟩ := y.property.1
  change a • x i = y.val at ha
  have hy : P y.val := ha ▸ hp a (x i) (hx i)
  obtain ⟨b,hb,he⟩ := weightOf_support _ _ _ _ h
  have ht : Translate L W H t g y.val := ⟨b,hb,r i,hr i,by rw [he,hact,hact]⟩
  rw [ite_eq_left (show (P y.val ∧ Q y.val) ∧ Translate L W H t g y.val from ⟨⟨hy,y.property.2⟩,ht⟩)]
  exact (mul_le_mul' (hw i) (weightOf_le_one _ _ _ _)).trans_eq (one_mul _)

variable [Fintype I] [MeasurableSpace (Arch G)] [MeasurableMul₂ (Arch G)] [MeasurableInv (Arch G)]

theorem shell_integral (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f) (P Q : (Fin d → K) → Prop)
    (W : Set (Arch G)) (hW : MeasurableSet W) (H t : ℝ) (x : I → Fin d → K)
    (r : I → Vectors K d) (w : I → ℝ≥0∞) (hx : ∀ i, P (x i))
    (hp : ∀ a : R, ∀ y, P y → P (a • y))
    (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    [∀ i, Finite (stabilizer (Arch G) (r i))] (hw : ∀ i, w i ≤ 1)
    (μ : Measure (Arch G)) (F : Set (Arch G)) :
    (∑ i, w i * ∫⁻ g in F, ∑' y : IntegralOrbitPoint (G:=R) (x i) Q,
      weightOf (r i) (embed y.val) g W ∂μ) ≤
      ∫⁻ g in F, tally L (fun y => P y ∧ Q y) W H t g ∂μ := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let f := fun i (g : Arch G) => ∑' y : IntegralOrbitPoint (G:=R) (x i) Q,
    weightOf (r i) (embed y.val) g W
  have hm (i : I) : Measurable (f i) :=
    Measurable.tsum (fun y => weight_measurable_all (r i) (embed y.val) W hW)
  have h := lintegral_mono (μ:=μ.restrict F) (shell_bound L hact P Q W H t x r w hx hp hr hdis hw)
  change (∫⁻ g in F, ∑' i, w i * f i g ∂μ) ≤ _ at h
  rw [lintegral_tsum (f:=fun i g => w i * f i g) (fun i => (measurable_const.mul (hm i)).aemeasurable),tsum_fintype] at h
  simp_rw [lintegral_const_mul _ (hm _)] at h
  exact h

section Four
open QuadricWeilGroup QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

theorem shell_tailFour (q : QuadricWeilBeta.Class K) (W : Set (QuadricWeilBeta.Arch K))
    (hW : MeasurableSet W) (H t : ℝ) (x : I → Fin 20 → K) (r : I → Vectors K 20) (w : I → ℝ≥0∞)
    (hx : ∀ i, exactFour (x i)) (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j)
    [∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))]
    (hw : ∀ i, w i ≤ 1) (F : Set (QuadricWeilBeta.Arch K)) :
    (∑ i, w i * ∫⁻ g in F, ∑' y : IntegralOrbitPoint (G:=GroupFour K) (x i) (integralFour q),
      weightOf (r i) (embed y.val) g W ∂gauge K) ≤
      ∫⁻ g in F, tally actFour (pointsFour q exactFour) W H t g ∂gauge K :=
  shell_integral actFour archActionFour_smul exactFour (integralFour q) W hW H t x r w hx
    (fun a y => (exactFour_smul a y).mpr) hr hdis hw (gauge K) F

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

theorem shell_tailFive (q : PfaffianWeilBeta.Class K) (W : Set (PfaffianWeilBeta.Arch K))
    (hW : MeasurableSet W) (H t : ℝ) (x : I → Fin 50 → K) (r : I → Vectors K 50) (w : I → ℝ≥0∞)
    (hx : ∀ i, exactFive (x i)) (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j)
    [∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))]
    (hw : ∀ i, w i ≤ 1) (F : Set (PfaffianWeilBeta.Arch K)) :
    (∑ i, w i * ∫⁻ g in F, ∑' y : IntegralOrbitPoint (G:=GroupFive K) (x i) (integralFive q),
      weightOf (r i) (embed y.val) g W ∂gauge K) ≤
      ∫⁻ g in F, tally actFive (pointsFive q exactFive) W H t g ∂gauge K :=
  shell_integral actFive archActionFive_smul exactFive (integralFive q) W hW H t x r w hx
    (fun a y => (exactFive_smul a y).mpr) hr hdis hw (gauge K) F

end Five

end SelmerRank.HigherSiegel
